/-!
# The Tapestry — Quran 098, part 1 of 1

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


/-- 98:1 (Pym 75, 4893). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Mim, .Nun, .Fa, .Kaf, .Ya, .Nun],
    [.Hha, .Ta, .Ya],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Ha]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 75 ∧ verseTotal .Arabic v0_0 = 4893 := ⟨rfl, rfl⟩

/-- 98:2 (Pym 23, 1336). -/
def v0_1 : VerseOf .Arabic := [
    [.Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ta, .Lam, .Waw],
    [.Sad, .Hha, .Fa, .Alif],
    [.Mim, .Tta, .Ha, .Ra, .Ha]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 23 ∧ verseTotal .Arabic v0_1 = 1336 := ⟨rfl, rfl⟩

/-- 98:3 (Pym 11, 673). -/
def v0_2 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha, .Alif],
    [.Kaf, .Ta, .Ba],
    [.Qaf, .Ya, .Mim, .Ha]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 11 ∧ verseTotal .Arabic v0_2 = 673 := ⟨rfl, rfl⟩

/-- 98:4 (Pym 45, 3273). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Fa, .Ra, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Ha]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 45 ∧ verseTotal .Arabic v0_3 = 3273 := ⟨rfl, rfl⟩

/-- 98:5 (Pym 78, 3435). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Mim, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ya, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Ya, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Hha, .Nun, .Fa, .Alif, .Alif],
    [.Waw, .Ya, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Ya, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Dal, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Ya, .Mim, .Ha]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 78 ∧ verseTotal .Arabic v0_4 = 3435 := ⟨rfl, rfl⟩

/-- 98:6 (Pym 66, 4476). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Fa, .Ya],
    [.Nun, .Alif, .Ra],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Shin, .Ra],
    [.Alif, .Lam, .Ba, .Ra, .Ya, .Ha]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 66 ∧ verseTotal .Arabic v0_5 = 4476 := ⟨rfl, rfl⟩

/-- 98:7 (Pym 42, 2824). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Ba, .Ra, .Ya, .Ha]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 42 ∧ verseTotal .Arabic v0_6 = 2824 := ⟨rfl, rfl⟩

/-- 98:8 (Pym 83, 7981). -/
def v0_7 : VerseOf .Arabic := [
    [.Jim, .Zay, .Alif, .Waw, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Ra, .Dad, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Kha, .Shin, .Ya],
    [.Ra, .Ba, .Ha]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 83 ∧ verseTotal .Arabic v0_7 = 7981 := ⟨rfl, rfl⟩
