/-!
# The Tapestry — Quran 003, part 1 of 1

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


/-- 3:1 (Pym 22, 857). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 22 ∧ verseTotal .Arabic v0_0 = 857 := ⟨rfl, rfl⟩

/-- 3:2 (Pym 24, 412). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Ya],
    [.Alif, .Lam, .Qaf, .Ya, .Waw, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 24 ∧ verseTotal .Arabic v0_1 = 412 := ⟨rfl, rfl⟩

/-- 3:3 (Pym 53, 2077). -/
def v0_2 : VerseOf .Arabic := [
    [.Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 53 ∧ verseTotal .Arabic v0_2 = 2077 := ⟨rfl, rfl⟩

/-- 3:4 (Pym 74, 5227). -/
def v0_3 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Ha, .Dal, .Ya],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Fa, .Ra, .Qaf, .Alif, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Dhal, .Waw],
    [.Alif, .Nun, .Ta, .Qaf, .Alif, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 74 ∧ verseTotal .Arabic v0_3 = 5227 := ⟨rfl, rfl⟩

/-- 3:5 (Pym 37, 2656). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Kha, .Fa, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Shin, .Ya, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 37 ∧ verseTotal .Arabic v0_4 = 2656 := ⟨rfl, rfl⟩

/-- 3:6 (Pym 50, 2255). -/
def v0_5 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Sad, .Waw, .Ra, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Hha, .Alif, .Mim],
    [.Kaf, .Ya, .Fa],
    [.Ya, .Shin, .Alif, .Alif],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 50 ∧ verseTotal .Arabic v0_5 = 2255 := ⟨rfl, rfl⟩

/-- 3:7 (Pym 197, 16344). -/
def v0_6 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun, .Ha],
    [.Alif, .Ya, .Alif, .Ta],
    [.Mim, .Hha, .Kaf, .Mim, .Alif, .Ta],
    [.Ha, .Nun],
    [.Alif, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Kha, .Ra],
    [.Mim, .Ta, .Shin, .Alif, .Ba, .Ha, .Alif, .Ta],
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Zay, .Ya, .Ghain],
    [.Fa, .Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ta, .Shin, .Alif, .Ba, .Ha],
    [.Mim, .Nun, .Ha],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Alif, .Lam, .Fa, .Ta, .Nun, .Ha],
    [.Waw, .Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Ta, .Alif, .Waw, .Ya, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Ta, .Alif, .Waw, .Ya, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Alif, .Seen, .Kha, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Kaf, .Lam],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 197 ∧ verseTotal .Arabic v0_6 = 16344 := ⟨rfl, rfl⟩

/-- 3:8 (Pym 54, 4235). -/
def v0_7 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ta, .Zay, .Ghain],
    [.Qaf, .Lam, .Waw, .Ba, .Nun, .Alif],
    [.Ba, .Ain, .Dal],
    [.Alif, .Dhal],
    [.Ha, .Dal, .Ya, .Ta, .Nun, .Alif],
    [.Waw, .Ha, .Ba],
    [.Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Kaf],
    [.Ra, .Hha, .Mim, .Ha],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Waw, .Ha, .Alif, .Ba]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 54 ∧ verseTotal .Arabic v0_7 = 4235 := ⟨rfl, rfl⟩

/-- 3:9 (Pym 47, 2028). -/
def v0_8 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Jim, .Alif, .Mim, .Ain],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Kha, .Lam, .Fa],
    [.Alif, .Lam, .Mim, .Ya, .Ain, .Alif, .Dal]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 47 ∧ verseTotal .Arabic v0_8 = 2028 := ⟨rfl, rfl⟩

/-- 3:10 (Pym 66, 4094). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Nun],
    [.Ta, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Waw, .Qaf, .Waw, .Dal],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 66 ∧ verseTotal .Arabic v0_9 = 4094 := ⟨rfl, rfl⟩

/-- 3:11 (Pym 68, 5613). -/
def v0_10 : VerseOf .Arabic := [
    [.Kaf, .Dal, .Alif, .Ba],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 68 ∧ verseTotal .Arabic v0_10 = 5613 := ⟨rfl, rfl⟩

/-- 3:12 (Pym 43, 4073). -/
def v0_11 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Seen, .Ta, .Ghain, .Lam, .Ba, .Waw, .Nun],
    [.Waw, .Ta, .Hha, .Shin, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Ha, .Alif, .Dal]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 43 ∧ verseTotal .Arabic v0_11 = 4073 := ⟨rfl, rfl⟩

/-- 3:13 (Pym 116, 8019). -/
def v0_12 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ya, .Ha],
    [.Fa, .Ya],
    [.Fa, .Ya, .Ta, .Ya, .Nun],
    [.Alif, .Lam, .Ta, .Qaf, .Ta, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ta, .Qaf, .Alif, .Ta, .Lam],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Kha, .Ra, .Ya],
    [.Kaf, .Alif, .Fa, .Ra, .Ha],
    [.Ya, .Ra, .Waw, .Nun, .Ha, .Mim],
    [.Mim, .Tha, .Lam, .Ya, .Ha, .Mim],
    [.Ra, .Alif, .Ya],
    [.Alif, .Lam, .Ain, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Ya, .Dal],
    [.Ba, .Nun, .Sad, .Ra, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Ain, .Ba, .Ra, .Ha],
    [.Lam, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 116 ∧ verseTotal .Arabic v0_12 = 8019 := ⟨rfl, rfl⟩

/-- 3:14 (Pym 125, 7573). -/
def v0_13 : VerseOf .Arabic := [
    [.Zay, .Ya, .Nun],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Hha, .Ba],
    [.Alif, .Lam, .Shin, .Ha, .Waw, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Ba, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Qaf, .Nun, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Mim, .Qaf, .Nun, .Tta, .Ra, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ha, .Ba],
    [.Waw, .Alif, .Lam, .Fa, .Dad, .Ha],
    [.Waw, .Alif, .Lam, .Kha, .Ya, .Lam],
    [.Alif, .Lam, .Mim, .Seen, .Waw, .Mim, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Waw, .Alif, .Lam, .Hha, .Ra, .Tha],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Dal, .Ha],
    [.Hha, .Seen, .Nun],
    [.Alif, .Lam, .Mim, .Alif, .Ba]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 125 ∧ verseTotal .Arabic v0_13 = 7573 := ⟨rfl, rfl⟩

/-- 3:15 (Pym 107, 8686). -/
def v0_14 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Waw, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Kha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Alif, .Zay, .Waw, .Alif, .Jim],
    [.Mim, .Tta, .Ha, .Ra, .Ha],
    [.Waw, .Ra, .Dad, .Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Sad, .Ya, .Ra],
    [.Ba, .Alif, .Lam, .Ain, .Ba, .Alif, .Dal]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 107 ∧ verseTotal .Arabic v0_14 = 8686 := ⟨rfl, rfl⟩

/-- 3:16 (Pym 50, 4903). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Nun, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Fa, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Dhal, .Nun, .Waw, .Ba, .Nun, .Alif],
    [.Waw, .Qaf, .Nun, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 50 ∧ verseTotal .Arabic v0_15 = 4903 := ⟨rfl, rfl⟩

/-- 3:17 (Pym 54, 3871). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Qaf, .Alif, .Nun, .Ta, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Fa, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Ta, .Ghain, .Fa, .Ra, .Ya, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Seen, .Hha, .Alif, .Ra]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 54 ∧ verseTotal .Arabic v0_16 = 3871 := ⟨rfl, rfl⟩

/-- 3:18 (Pym 72, 1602). -/
def v0_17 : VerseOf .Arabic := [
    [.Shin, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Qaf, .Alif, .Ya, .Mim, .Alif],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 72 ∧ verseTotal .Arabic v0_17 = 1602 := ⟨rfl, rfl⟩

/-- 3:19 (Pym 107, 6421). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Seen, .Lam, .Alif, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Kha, .Ta, .Lam, .Fa],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Ba, .Ghain, .Ya, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 107 ∧ verseTotal .Arabic v0_18 = 6421 := ⟨rfl, rfl⟩

/-- 3:20 (Pym 122, 7382). -/
def v0_19 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Hha, .Alif, .Jim, .Waw, .Kaf],
    [.Fa, .Qaf, .Lam],
    [.Alif, .Seen, .Lam, .Mim, .Ta],
    [.Waw, .Jim, .Ha, .Ya],
    [.Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Nun],
    [.Waw, .Qaf, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Alif, .Mim, .Ya, .Ya, .Nun],
    [.Alif, .Alif, .Seen, .Lam, .Mim, .Ta, .Mim],
    [.Fa, .Alif, .Nun],
    [.Alif, .Seen, .Lam, .Mim, .Waw, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Ha, .Ta, .Dal, .Waw, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Sad, .Ya, .Ra],
    [.Ba, .Alif, .Lam, .Ain, .Ba, .Alif, .Dal]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 122 ∧ verseTotal .Arabic v0_19 = 7382 := ⟨rfl, rfl⟩

/-- 3:21 (Pym 88, 7380). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Qaf, .Ta, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Qaf],
    [.Waw, .Ya, .Qaf, .Ta, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Ba, .Shin, .Ra, .Ha, .Mim],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 88 ∧ verseTotal .Arabic v0_20 = 7380 := ⟨rfl, rfl⟩

/-- 3:22 (Pym 50, 3106). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Hha, .Ba, .Tta, .Ta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Alif, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 50 ∧ verseTotal .Arabic v0_21 = 3106 := ⟨rfl, rfl⟩

/-- 3:23 (Pym 81, 6237). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Nun, .Sad, .Ya, .Ba, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Tha, .Mim],
    [.Ya, .Ta, .Waw, .Lam, .Ya],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 81 ∧ verseTotal .Arabic v0_22 = 6237 := ⟨rfl, rfl⟩

/-- 3:24 (Pym 65, 4824). -/
def v0_23 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Nun],
    [.Ta, .Mim, .Seen, .Nun, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ya, .Alif, .Mim, .Alif],
    [.Mim, .Ain, .Dal, .Waw, .Dal, .Alif, .Ta],
    [.Waw, .Ghain, .Ra, .Ha, .Mim],
    [.Fa, .Ya],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 65 ∧ verseTotal .Arabic v0_23 = 4824 := ⟨rfl, rfl⟩

/-- 3:25 (Pym 53, 3908). -/
def v0_24 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Ya, .Fa],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Mim, .Ain, .Nun, .Alif, .Ha, .Mim],
    [.Lam, .Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Waw, .Waw, .Fa, .Ya, .Ta],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 53 ∧ verseTotal .Arabic v0_24 = 3908 := ⟨rfl, rfl⟩

/-- 3:26 (Pym 92, 8599). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha, .Mim],
    [.Mim, .Alif, .Lam, .Kaf],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Ta, .Waw, .Ta, .Ya],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ta, .Shin, .Alif, .Alif],
    [.Waw, .Ta, .Nun, .Zay, .Ain],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Mim, .Mim, .Nun],
    [.Ta, .Shin, .Alif, .Alif],
    [.Waw, .Ta, .Ain, .Zay],
    [.Mim, .Nun],
    [.Ta, .Shin, .Alif, .Alif],
    [.Waw, .Ta, .Dhal, .Lam],
    [.Mim, .Nun],
    [.Ta, .Shin, .Alif, .Alif],
    [.Ba, .Ya, .Dal, .Kaf],
    [.Alif, .Lam, .Kha, .Ya, .Ra],
    [.Alif, .Nun, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 92 ∧ verseTotal .Arabic v0_25 = 8599 := ⟨rfl, rfl⟩

/-- 3:27 (Pym 86, 8286). -/
def v0_26 : VerseOf .Arabic := [
    [.Ta, .Waw, .Lam, .Jim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Ta, .Waw, .Lam, .Jim],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Ta, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Hha, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ya, .Ta],
    [.Waw, .Ta, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Mim, .Ya, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Ya],
    [.Waw, .Ta, .Ra, .Zay, .Qaf],
    [.Mim, .Nun],
    [.Ta, .Shin, .Alif, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 86 ∧ verseTotal .Arabic v0_26 = 8286 := ⟨rfl, rfl⟩

/-- 3:28 (Pym 113, 7915). -/
def v0_27 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Mim, .Nun],
    [.Ya, .Fa, .Ain, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Lam, .Ya, .Seen],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Shin, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ta, .Qaf, .Alif, .Ha],
    [.Waw, .Ya, .Hha, .Dhal, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 113 ∧ verseTotal .Arabic v0_27 = 7915 := ⟨rfl, rfl⟩

/-- 3:29 (Pym 79, 5256). -/
def v0_28 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Ta, .Kha, .Fa, .Waw, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Ta, .Ba, .Dal, .Waw, .Ha],
    [.Ya, .Ain, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 79 ∧ verseTotal .Arabic v0_28 = 5256 := ⟨rfl, rfl⟩

/-- 3:30 (Pym 96, 6462). -/
def v0_29 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Jim, .Dal],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Ain, .Mim, .Lam, .Ta],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Mim, .Hha, .Dad, .Ra, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Ta],
    [.Mim, .Nun],
    [.Seen, .Waw, .Alif],
    [.Ta, .Waw, .Dal],
    [.Lam, .Waw],
    [.Alif, .Nun],
    [.Ba, .Ya, .Nun, .Ha, .Alif],
    [.Waw, .Ba, .Ya, .Nun, .Ha],
    [.Alif, .Mim, .Dal, .Alif],
    [.Ba, .Ain, .Ya, .Dal, .Alif],
    [.Waw, .Ya, .Hha, .Dhal, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ra, .Alif, .Waw, .Fa],
    [.Ba, .Alif, .Lam, .Ain, .Ba, .Alif, .Dal]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 96 ∧ verseTotal .Arabic v0_29 = 6462 := ⟨rfl, rfl⟩

/-- 3:31 (Pym 62, 5810). -/
def v0_30 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Waw, .Nun, .Ya],
    [.Ya, .Hha, .Ba, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Dhal, .Nun, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 62 ∧ verseTotal .Arabic v0_30 = 5810 := ⟨rfl, rfl⟩

/-- 3:32 (Pym 47, 1840). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 47 ∧ verseTotal .Arabic v0_31 = 1840 := ⟨rfl, rfl⟩

/-- 3:33 (Pym 48, 1459). -/
def v0_32 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Sad, .Tta, .Fa, .Ya],
    [.Alif, .Dal, .Mim],
    [.Waw, .Nun, .Waw, .Hha, .Alif],
    [.Waw, .Alif, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Lam],
    [.Ain, .Mim, .Ra, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 48 ∧ verseTotal .Arabic v0_32 = 1459 := ⟨rfl, rfl⟩

/-- 3:34 (Pym 27, 3157). -/
def v0_33 : VerseOf .Arabic := [
    [.Dhal, .Ra, .Ya, .Ha],
    [.Ba, .Ain, .Dad, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dad],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 27 ∧ verseTotal .Arabic v0_33 = 3157 := ⟨rfl, rfl⟩

/-- 3:35 (Pym 66, 6175). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Mim, .Ra, .Alif, .Ta],
    [.Ain, .Mim, .Ra, .Alif, .Nun],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Nun, .Dhal, .Ra, .Ta],
    [.Lam, .Kaf],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Ba, .Tta, .Nun, .Ya],
    [.Mim, .Hha, .Ra, .Ra, .Alif],
    [.Fa, .Ta, .Qaf, .Ba, .Lam],
    [.Mim, .Nun, .Ya],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 66 ∧ verseTotal .Arabic v0_34 = 6175 := ⟨rfl, rfl⟩

/-- 3:36 (Pym 109, 11117). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Waw, .Dad, .Ain, .Ta, .Ha, .Alif],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Waw, .Dad, .Ain, .Ta, .Ha, .Alif],
    [.Alif, .Nun, .Tha, .Ya],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Waw, .Dad, .Ain, .Ta],
    [.Waw, .Lam, .Ya, .Seen],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Kaf, .Alif, .Lam, .Alif, .Nun, .Tha, .Ya],
    [.Waw, .Alif, .Nun, .Ya],
    [.Seen, .Mim, .Ya, .Ta, .Ha, .Alif],
    [.Mim, .Ra, .Ya, .Mim],
    [.Waw, .Alif, .Nun, .Ya],
    [.Alif, .Ain, .Ya, .Dhal, .Ha, .Alif],
    [.Ba, .Kaf],
    [.Waw, .Dhal, .Ra, .Ya, .Ta, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Ra, .Jim, .Ya, .Mim]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 109 ∧ verseTotal .Arabic v0_35 = 11117 := ⟨rfl, rfl⟩

/-- 3:37 (Pym 138, 8504). -/
def v0_36 : VerseOf .Arabic := [
    [.Fa, .Ta, .Qaf, .Ba, .Lam, .Ha, .Alif],
    [.Ra, .Ba, .Ha, .Alif],
    [.Ba, .Qaf, .Ba, .Waw, .Lam],
    [.Hha, .Seen, .Nun],
    [.Waw, .Alif, .Nun, .Ba, .Ta, .Ha, .Alif],
    [.Nun, .Ba, .Alif, .Ta, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Waw, .Kaf, .Fa, .Lam, .Ha, .Alif],
    [.Zay, .Kaf, .Ra, .Ya, .Alif],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Dal, .Kha, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Zay, .Kaf, .Ra, .Ya, .Alif],
    [.Alif, .Lam, .Mim, .Hha, .Ra, .Alif, .Ba],
    [.Waw, .Jim, .Dal],
    [.Ain, .Nun, .Dal, .Ha, .Alif],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Mim, .Ra, .Ya, .Mim],
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf],
    [.Ha, .Dhal, .Alif],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ha, .Waw],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Zay, .Qaf],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 138 ∧ verseTotal .Arabic v0_36 = 8504 := ⟨rfl, rfl⟩

/-- 3:38 (Pym 52, 2499). -/
def v0_37 : VerseOf .Arabic := [
    [.Ha, .Nun, .Alif, .Lam, .Kaf],
    [.Dal, .Ain, .Alif],
    [.Zay, .Kaf, .Ra, .Ya, .Alif],
    [.Ra, .Ba, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Ha, .Ba],
    [.Lam, .Ya],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Kaf],
    [.Dhal, .Ra, .Ya, .Ha],
    [.Tta, .Ya, .Ba, .Ha],
    [.Alif, .Nun, .Kaf],
    [.Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Dal, .Ain, .Alif, .Alif]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 52 ∧ verseTotal .Arabic v0_37 = 2499 := ⟨rfl, rfl⟩

/-- 3:39 (Pym 92, 3305). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Nun, .Alif, .Dal, .Ta, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Ha, .Waw],
    [.Qaf, .Alif, .Ya, .Mim],
    [.Ya, .Sad, .Lam, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Ra, .Alif, .Ba],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Shin, .Ra, .Kaf],
    [.Ba, .Ya, .Hha, .Ya, .Ya],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Ba, .Kaf, .Lam, .Mim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Seen, .Ya, .Dal, .Alif],
    [.Waw, .Hha, .Sad, .Waw, .Ra, .Alif],
    [.Waw, .Nun, .Ba, .Ya, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 92 ∧ verseTotal .Arabic v0_38 = 3305 := ⟨rfl, rfl⟩

/-- 3:40 (Pym 63, 5585). -/
def v0_39 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ya],
    [.Ghain, .Lam, .Alif, .Mim],
    [.Waw, .Qaf, .Dal],
    [.Ba, .Lam, .Ghain, .Nun, .Ya],
    [.Alif, .Lam, .Kaf, .Ba, .Ra],
    [.Waw, .Alif, .Mim, .Ra, .Alif, .Ta, .Ya],
    [.Ain, .Alif, .Qaf, .Ra],
    [.Qaf, .Alif, .Lam],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Fa, .Ain, .Lam],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 63 ∧ verseTotal .Arabic v0_39 = 5585 := ⟨rfl, rfl⟩

/-- 3:41 (Pym 80, 5717). -/
def v0_40 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Jim, .Ain, .Lam],
    [.Lam, .Ya],
    [.Alif, .Ya, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ya, .Ta, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ta, .Kaf, .Lam, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Tha, .Lam, .Alif, .Tha, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ra, .Mim, .Zay, .Alif],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Ra, .Ba, .Kaf],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Seen, .Ba, .Hha],
    [.Ba, .Alif, .Lam, .Ain, .Shin, .Ya],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Kaf, .Alif, .Ra]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 80 ∧ verseTotal .Arabic v0_40 = 5717 := ⟨rfl, rfl⟩

/-- 3:42 (Pym 60, 2895). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ya, .Alif],
    [.Mim, .Ra, .Ya, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Sad, .Tta, .Fa, .Alif, .Kaf],
    [.Waw, .Tta, .Ha, .Ra, .Kaf],
    [.Waw, .Alif, .Sad, .Tta, .Fa, .Alif, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Nun, .Seen, .Alif, .Alif],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 60 ∧ verseTotal .Arabic v0_41 = 2895 := ⟨rfl, rfl⟩

/-- 3:43 (Pym 37, 1997). -/
def v0_42 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Mim, .Ra, .Ya, .Mim],
    [.Alif, .Qaf, .Nun, .Ta, .Ya],
    [.Lam, .Ra, .Ba, .Kaf],
    [.Waw, .Alif, .Seen, .Jim, .Dal, .Ya],
    [.Waw, .Alif, .Ra, .Kaf, .Ain, .Ya],
    [.Mim, .Ain],
    [.Alif, .Lam, .Ra, .Alif, .Kaf, .Ain, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 37 ∧ verseTotal .Arabic v0_42 = 1997 := ⟨rfl, rfl⟩

/-- 3:44 (Pym 81, 6787). -/
def v0_43 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Nun, .Ba, .Alif, .Alif],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Nun, .Waw, .Hha, .Ya, .Ha],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Lam, .Dal, .Ya, .Ha, .Mim],
    [.Alif, .Dhal],
    [.Ya, .Lam, .Qaf, .Waw, .Nun],
    [.Alif, .Qaf, .Lam, .Alif, .Mim, .Ha, .Mim],
    [.Alif, .Ya, .Ha, .Mim],
    [.Ya, .Kaf, .Fa, .Lam],
    [.Mim, .Ra, .Ya, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Lam, .Dal, .Ya, .Ha, .Mim],
    [.Alif, .Dhal],
    [.Ya, .Kha, .Ta, .Sad, .Mim, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 81 ∧ verseTotal .Arabic v0_43 = 6787 := ⟨rfl, rfl⟩

/-- 3:45 (Pym 91, 4842). -/
def v0_44 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ya, .Alif],
    [.Mim, .Ra, .Ya, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Shin, .Ra, .Kaf],
    [.Ba, .Kaf, .Lam, .Mim, .Ha],
    [.Mim, .Nun, .Ha],
    [.Alif, .Seen, .Mim, .Ha],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Waw, .Jim, .Ya, .Ha, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Qaf, .Ra, .Ba, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 91 ∧ verseTotal .Arabic v0_44 = 4842 := ⟨rfl, rfl⟩

/-- 3:46 (Pym 33, 796). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Ya, .Kaf, .Lam, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Ha, .Dal],
    [.Waw, .Kaf, .Ha, .Lam, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 33 ∧ verseTotal .Arabic v0_45 = 796 := ⟨rfl, rfl⟩

/-- 3:47 (Pym 79, 6271). -/
def v0_46 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ya],
    [.Waw, .Lam, .Dal],
    [.Waw, .Lam, .Mim],
    [.Ya, .Mim, .Seen, .Seen, .Nun, .Ya],
    [.Ba, .Shin, .Ra],
    [.Qaf, .Alif, .Lam],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Qaf, .Dad, .Ya],
    [.Alif, .Mim, .Ra, .Alif],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Lam, .Ha],
    [.Kaf, .Nun],
    [.Fa, .Ya, .Kaf, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 79 ∧ verseTotal .Arabic v0_46 = 6271 := ⟨rfl, rfl⟩

/-- 3:48 (Pym 35, 1505). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ain, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 35 ∧ verseTotal .Arabic v0_47 = 1505 := ⟨rfl, rfl⟩

/-- 3:49 (Pym 187, 11534). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Nun, .Ya],
    [.Qaf, .Dal],
    [.Jim, .Ya, .Ta, .Kaf, .Mim],
    [.Ba, .Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Lam, .Qaf],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Nun],
    [.Kaf, .Ha, .Ya, .Ya, .Ha],
    [.Alif, .Lam, .Tta, .Ya, .Ra],
    [.Fa, .Alif, .Nun, .Fa, .Kha],
    [.Fa, .Ya, .Ha],
    [.Fa, .Ya, .Kaf, .Waw, .Nun],
    [.Tta, .Ya, .Ra, .Alif],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ba, .Ra, .Ya],
    [.Alif, .Lam, .Alif, .Kaf, .Mim, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Ra, .Sad],
    [.Waw, .Alif, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Dal, .Kha, .Ra, .Waw, .Nun],
    [.Fa, .Ya],
    [.Ba, .Ya, .Waw, .Ta, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 187 ∧ verseTotal .Arabic v0_48 = 11534 := ⟨rfl, rfl⟩

/-- 3:50 (Pym 80, 4982). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Lam, .Alif, .Hha, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Hha, .Ra, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Jim, .Ya, .Ta, .Kaf, .Mim],
    [.Ba, .Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 80 ∧ verseTotal .Arabic v0_49 = 4982 := ⟨rfl, rfl⟩

/-- 3:51 (Pym 34, 2421). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Ya],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Waw, .Ha],
    [.Ha, .Dhal, .Alif],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 34 ∧ verseTotal .Arabic v0_50 = 2421 := ⟨rfl, rfl⟩

/-- 3:52 (Pym 86, 3231). -/
def v0_51 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Hha, .Seen],
    [.Ain, .Ya, .Seen, .Ya],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Nun],
    [.Alif, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Hha, .Waw, .Alif, .Ra, .Ya, .Waw, .Nun],
    [.Nun, .Hha, .Nun],
    [.Alif, .Nun, .Sad, .Alif, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Shin, .Ha, .Dal],
    [.Ba, .Alif, .Nun, .Alif],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 86 ∧ verseTotal .Arabic v0_51 = 3231 := ⟨rfl, rfl⟩

/-- 3:53 (Pym 46, 2798). -/
def v0_52 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Ta],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Nun, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Kaf, .Ta, .Ba, .Nun, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Shin, .Alif, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 46 ∧ verseTotal .Arabic v0_52 = 2798 := ⟨rfl, rfl⟩

/-- 3:54 (Pym 30, 1839). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Mim, .Kaf, .Ra, .Waw, .Alif],
    [.Waw, .Mim, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Mim, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 30 ∧ verseTotal .Arabic v0_53 = 1839 := ⟨rfl, rfl⟩

/-- 3:55 (Pym 132, 10057). -/
def v0_54 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Nun, .Ya],
    [.Mim, .Ta, .Waw, .Fa, .Ya, .Kaf],
    [.Waw, .Ra, .Alif, .Fa, .Ain, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Waw, .Mim, .Tta, .Ha, .Ra, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Jim, .Alif, .Ain, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Kaf],
    [.Fa, .Waw, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim],
    [.Fa, .Alif, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Fa, .Ya, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Ya, .Ha],
    [.Ta, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 132 ∧ verseTotal .Arabic v0_54 = 10057 := ⟨rfl, rfl⟩

/-- 3:56 (Pym 60, 4853). -/
def v0_55 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Alif, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 60 ∧ verseTotal .Arabic v0_55 = 4853 := ⟨rfl, rfl⟩

/-- 3:57 (Pym 59, 3322). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Fa, .Ya, .Waw, .Fa, .Ya, .Ha, .Mim],
    [.Alif, .Jim, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 59 ∧ verseTotal .Arabic v0_56 = 3322 := ⟨rfl, rfl⟩

/-- 3:58 (Pym 32, 2970). -/
def v0_57 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Nun, .Ta, .Lam, .Waw, .Ha],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 32 ∧ verseTotal .Arabic v0_57 = 2970 := ⟨rfl, rfl⟩

/-- 3:59 (Pym 47, 3966). -/
def v0_58 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Mim, .Tha, .Lam],
    [.Ain, .Ya, .Seen, .Ya],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Alif, .Dal, .Mim],
    [.Kha, .Lam, .Qaf, .Ha],
    [.Mim, .Nun],
    [.Ta, .Ra, .Alif, .Ba],
    [.Tha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha],
    [.Kaf, .Nun],
    [.Fa, .Ya, .Kaf, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 47 ∧ verseTotal .Arabic v0_58 = 3966 := ⟨rfl, rfl⟩

/-- 3:60 (Pym 25, 1893). -/
def v0_59 : VerseOf .Arabic := [
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Mim, .Ta, .Ra, .Ya, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 25 ∧ verseTotal .Arabic v0_59 = 1893 := ⟨rfl, rfl⟩

/-- 3:61 (Pym 114, 5511). -/
def v0_60 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Hha, .Alif, .Jim, .Kaf],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Fa, .Qaf, .Lam],
    [.Ta, .Ain, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Dal, .Ain],
    [.Alif, .Ba, .Nun, .Alif, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Ba, .Nun, .Alif, .Alif, .Kaf, .Mim],
    [.Waw, .Nun, .Seen, .Alif, .Alif, .Nun, .Alif],
    [.Waw, .Nun, .Seen, .Alif, .Alif, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Nun, .Ba, .Ta, .Ha, .Lam],
    [.Fa, .Nun, .Jim, .Ain, .Lam],
    [.Lam, .Ain, .Nun, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 114 ∧ verseTotal .Arabic v0_60 = 5511 := ⟨rfl, rfl⟩

/-- 3:62 (Pym 54, 1917). -/
def v0_61 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Qaf, .Sad, .Sad],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 54 ∧ verseTotal .Arabic v0_61 = 1917 := ⟨rfl, rfl⟩

/-- 3:63 (Pym 28, 1198). -/
def v0_62 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 28 ∧ verseTotal .Arabic v0_62 = 1198 := ⟨rfl, rfl⟩

/-- 3:64 (Pym 129, 8135). -/
def v0_63 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ta, .Ain, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Seen, .Waw, .Alif, .Alif],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Nun, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Nun, .Shin, .Ra, .Kaf],
    [.Ba, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Ba, .Ain, .Dad, .Nun, .Alif],
    [.Ba, .Ain, .Dad, .Alif],
    [.Alif, .Ra, .Ba, .Alif, .Ba, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Ba, .Alif, .Nun, .Alif],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 129 ∧ verseTotal .Arabic v0_63 = 8135 := ⟨rfl, rfl⟩

/-- 3:65 (Pym 70, 3668). -/
def v0_64 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Mim],
    [.Ta, .Hha, .Alif, .Jim, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Ta],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 70 ∧ verseTotal .Arabic v0_64 = 3668 := ⟨rfl, rfl⟩

/-- 3:66 (Pym 75, 3795). -/
def v0_65 : VerseOf .Arabic := [
    [.Ha, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Hha, .Alif, .Jim, .Jim, .Ta, .Mim],
    [.Fa, .Ya, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Fa, .Lam, .Mim],
    [.Ta, .Hha, .Alif, .Jim, .Waw, .Nun],
    [.Fa, .Ya, .Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 75 ∧ verseTotal .Arabic v0_65 = 3795 := ⟨rfl, rfl⟩

/-- 3:67 (Pym 61, 2202). -/
def v0_66 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ya, .Ha, .Waw, .Dal, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ra, .Alif, .Nun, .Ya, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Mim, .Seen, .Lam, .Mim, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 61 ∧ verseTotal .Arabic v0_66 = 2202 := ⟨rfl, rfl⟩

/-- 3:68 (Pym 66, 3850). -/
def v0_67 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Ha],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 66 ∧ verseTotal .Arabic v0_67 = 3850 := ⟨rfl, rfl⟩

/-- 3:69 (Pym 54, 3981). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Dal, .Ta],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Waw],
    [.Ya, .Dad, .Lam, .Waw, .Nun, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Dad, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 54 ∧ verseTotal .Arabic v0_68 = 3981 := ⟨rfl, rfl⟩

/-- 3:70 (Pym 39, 3069). -/
def v0_69 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Shin, .Ha, .Dal, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 39 ∧ verseTotal .Arabic v0_69 = 3069 := ⟨rfl, rfl⟩

/-- 3:71 (Pym 52, 3487). -/
def v0_70 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Mim],
    [.Ta, .Lam, .Ba, .Seen, .Waw, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Ta, .Kaf, .Ta, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 52 ∧ verseTotal .Arabic v0_70 = 3487 := ⟨rfl, rfl⟩

/-- 3:72 (Pym 79, 5085). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Jim, .Ha],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Alif, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Kha, .Ra, .Ha],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 79 ∧ verseTotal .Arabic v0_71 = 5085 := ⟨rfl, rfl⟩

/-- 3:73 (Pym 115, 6439). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Lam, .Mim, .Nun],
    [.Ta, .Ba, .Ain],
    [.Dal, .Ya, .Nun, .Kaf, .Mim],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Ha, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Waw, .Ta, .Ya],
    [.Alif, .Hha, .Dal],
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya, .Ta, .Mim],
    [.Alif, .Waw],
    [.Ya, .Hha, .Alif, .Jim, .Waw, .Kaf, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Ba, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Ta, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 115 ∧ verseTotal .Arabic v0_72 = 6439 := ⟨rfl, rfl⟩

/-- 3:74 (Pym 34, 4927). -/
def v0_73 : VerseOf .Arabic := [
    [.Ya, .Kha, .Ta, .Sad],
    [.Ba, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 34 ∧ verseTotal .Arabic v0_73 = 4927 := ⟨rfl, rfl⟩

/-- 3:75 (Pym 144, 6592). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Alif, .Nun],
    [.Ta, .Alif, .Mim, .Nun, .Ha],
    [.Ba, .Qaf, .Nun, .Tta, .Alif, .Ra],
    [.Ya, .Waw, .Dal, .Ha],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Nun],
    [.Ta, .Alif, .Mim, .Nun, .Ha],
    [.Ba, .Dal, .Ya, .Nun, .Alif, .Ra],
    [.Lam, .Alif],
    [.Ya, .Waw, .Dal, .Ha],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Dal, .Mim, .Ta],
    [.Ain, .Lam, .Ya, .Ha],
    [.Qaf, .Alif, .Ya, .Mim, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ya, .Ya, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Waw, .Ha, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 144 ∧ verseTotal .Arabic v0_74 = 6592 := ⟨rfl, rfl⟩

/-- 3:76 (Pym 36, 1680). -/
def v0_75 : VerseOf .Arabic := [
    [.Ba, .Lam, .Ya],
    [.Mim, .Nun],
    [.Alif, .Waw, .Fa, .Ya],
    [.Ba, .Ain, .Ha, .Dal, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Ya],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 36 ∧ verseTotal .Arabic v0_75 = 1680 := ⟨rfl, rfl⟩

/-- 3:77 (Pym 116, 7539). -/
def v0_76 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Shin, .Ta, .Ra, .Waw, .Nun],
    [.Ba, .Ain, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Tha, .Mim, .Nun, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Alif],
    [.Kha, .Lam, .Alif, .Qaf],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kaf, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Zah, .Ra],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Kaf, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 116 ∧ verseTotal .Arabic v0_76 = 7539 := ⟨rfl, rfl⟩

/-- 3:78 (Pym 120, 5645). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun, .Ha, .Mim],
    [.Lam, .Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Ya, .Lam, .Waw, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Nun, .Ta, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Ta, .Hha, .Seen, .Ba, .Waw, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Mim, .Alif],
    [.Ha, .Waw],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ha, .Waw],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ha, .Waw],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Waw, .Ha, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 120 ∧ verseTotal .Arabic v0_77 = 5645 := ⟨rfl, rfl⟩

/-- 3:79 (Pym 120, 6519). -/
def v0_78 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ba, .Shin, .Ra],
    [.Alif, .Nun],
    [.Ya, .Waw, .Ta, .Ya, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Nun, .Ba, .Waw, .Ha],
    [.Tha, .Mim],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ain, .Ba, .Alif, .Dal, .Alif],
    [.Lam, .Ya],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ra, .Ba, .Alif, .Nun, .Ya, .Ya, .Nun],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Dal, .Ra, .Seen, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 120 ∧ verseTotal .Arabic v0_78 = 6519 := ⟨rfl, rfl⟩

/-- 3:80 (Pym 67, 5148). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Alif, .Ra, .Ba, .Alif, .Ba, .Alif],
    [.Alif, .Ya, .Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Ba, .Ain, .Dal],
    [.Alif, .Dhal],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 67 ∧ verseTotal .Arabic v0_79 = 5148 := ⟨rfl, rfl⟩

/-- 3:81 (Pym 146, 13160). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ya, .Tha, .Alif, .Qaf],
    [.Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Lam, .Mim, .Alif],
    [.Alif, .Ta, .Ya, .Ta, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Hha, .Kaf, .Mim, .Ha],
    [.Tha, .Mim],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Mim, .Sad, .Dal, .Qaf],
    [.Lam, .Mim, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Lam, .Ta, .Waw, .Mim, .Nun, .Nun],
    [.Ba, .Ha],
    [.Waw, .Lam, .Ta, .Nun, .Sad, .Ra, .Nun, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Alif, .Qaf, .Ra, .Ra, .Ta, .Mim],
    [.Waw, .Alif, .Kha, .Dhal, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Sad, .Ra, .Ya],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Qaf, .Ra, .Ra, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Waw, .Alif, .Nun, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Alif, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 146 ∧ verseTotal .Arabic v0_80 = 13160 := ⟨rfl, rfl⟩

/-- 3:82 (Pym 29, 1962). -/
def v0_81 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Ta, .Waw, .Lam, .Ya],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 29 ∧ verseTotal .Arabic v0_81 = 1962 := ⟨rfl, rfl⟩

/-- 3:83 (Pym 62, 5127). -/
def v0_82 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ghain, .Ya, .Ra],
    [.Dal, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Ghain, .Waw, .Nun],
    [.Waw, .Lam, .Ha],
    [.Alif, .Seen, .Lam, .Mim],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Tta, .Waw, .Ain, .Alif],
    [.Waw, .Kaf, .Ra, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 62 ∧ verseTotal .Arabic v0_82 = 5127 := ⟨rfl, rfl⟩

/-- 3:84 (Pym 126, 4062). -/
def v0_83 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Waw, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Waw, .Alif, .Lam, .Alif, .Seen, .Ba, .Alif, .Tta],
    [.Waw, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ain, .Ya, .Seen, .Ya],
    [.Waw, .Alif, .Lam, .Nun, .Ba, .Ya, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Alif],
    [.Nun, .Fa, .Ra, .Qaf],
    [.Ba, .Ya, .Nun],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Nun, .Hha, .Nun],
    [.Lam, .Ha],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 126 ∧ verseTotal .Arabic v0_83 = 4062 := ⟨rfl, rfl⟩

/-- 3:85 (Pym 52, 5329). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ba, .Ta, .Ghain],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Seen, .Lam, .Alif, .Mim],
    [.Dal, .Ya, .Nun, .Alif],
    [.Fa, .Lam, .Nun],
    [.Ya, .Qaf, .Ba, .Lam],
    [.Mim, .Nun, .Ha],
    [.Waw, .Ha, .Waw],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 52 ∧ verseTotal .Arabic v0_84 = 5329 := ⟨rfl, rfl⟩

/-- 3:86 (Pym 83, 3611). -/
def v0_85 : VerseOf .Arabic := [
    [.Kaf, .Ya, .Fa],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ain, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Hha, .Qaf],
    [.Waw, .Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 83 ∧ verseTotal .Arabic v0_85 = 3611 := ⟨rfl, rfl⟩

/-- 3:87 (Pym 47, 1021). -/
def v0_86 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Jim, .Zay, .Alif, .Waw, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Ain, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 47 ∧ verseTotal .Arabic v0_86 = 1021 := ⟨rfl, rfl⟩

/-- 3:88 (Pym 37, 3859). -/
def v0_87 : VerseOf .Arabic := [
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Alif],
    [.Ya, .Kha, .Fa, .Fa],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 37 ∧ verseTotal .Arabic v0_87 = 3859 := ⟨rfl, rfl⟩

/-- 3:89 (Pym 43, 4032). -/
def v0_88 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Alif, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 43 ∧ verseTotal .Arabic v0_88 = 4032 := ⟨rfl, rfl⟩

/-- 3:90 (Pym 62, 4738). -/
def v0_89 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ain, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Tha, .Mim],
    [.Alif, .Zay, .Dal, .Alif, .Dal, .Waw, .Alif],
    [.Kaf, .Fa, .Ra, .Alif],
    [.Lam, .Nun],
    [.Ta, .Qaf, .Ba, .Lam],
    [.Ta, .Waw, .Ba, .Ta, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Dad, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 62 ∧ verseTotal .Arabic v0_89 = 4738 := ⟨rfl, rfl⟩

/-- 3:91 (Pym 91, 6369). -/
def v0_90 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Mim, .Alif, .Ta, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Fa, .Alif, .Ra],
    [.Fa, .Lam, .Nun],
    [.Ya, .Qaf, .Ba, .Lam],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal, .Ha, .Mim],
    [.Mim, .Lam, .Alif],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Dhal, .Ha, .Ba, .Alif],
    [.Waw, .Lam, .Waw],
    [.Alif, .Fa, .Ta, .Dal, .Ya],
    [.Ba, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Alif, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 91 ∧ verseTotal .Arabic v0_90 = 6369 := ⟨rfl, rfl⟩

/-- 3:92 (Pym 56, 3842). -/
def v0_91 : VerseOf .Arabic := [
    [.Lam, .Nun],
    [.Ta, .Nun, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ba, .Ra],
    [.Hha, .Ta, .Ya],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Hha, .Ba, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 56 ∧ verseTotal .Arabic v0_91 = 3842 := ⟨rfl, rfl⟩

/-- 3:93 (Pym 99, 5658). -/
def v0_92 : VerseOf .Arabic := [
    [.Kaf, .Lam],
    [.Alif, .Lam, .Tta, .Ain, .Alif, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Hha, .Lam, .Alif],
    [.Lam, .Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Hha, .Ra, .Mim],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Ain, .Lam, .Ya],
    [.Nun, .Fa, .Seen, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ta, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Qaf, .Lam],
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Fa, .Alif, .Ta, .Lam, .Waw, .Ha, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 99 ∧ verseTotal .Arabic v0_92 = 5658 := ⟨rfl, rfl⟩

/-- 3:94 (Pym 44, 3956). -/
def v0_93 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 44 ∧ verseTotal .Arabic v0_93 = 3956 := ⟨rfl, rfl⟩

/-- 3:95 (Pym 47, 2292). -/
def v0_94 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Sad, .Dal, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Mim, .Lam, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 47 ∧ verseTotal .Arabic v0_94 = 2292 := ⟨rfl, rfl⟩

/-- 3:96 (Pym 42, 2896). -/
def v0_95 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Waw, .Lam],
    [.Ba, .Ya, .Ta],
    [.Waw, .Dad, .Ain],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Lam, .Dhal, .Ya],
    [.Ba, .Ba, .Kaf, .Ha],
    [.Mim, .Ba, .Alif, .Ra, .Kaf, .Alif],
    [.Waw, .Ha, .Dal, .Ya],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 42 ∧ verseTotal .Arabic v0_95 = 2896 := ⟨rfl, rfl⟩

/-- 3:97 (Pym 99, 5870). -/
def v0_96 : VerseOf .Arabic := [
    [.Fa, .Ya, .Ha],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Mim, .Qaf, .Alif, .Mim],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Mim, .Nun],
    [.Dal, .Kha, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Hha, .Jim],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ta, .Tta, .Alif, .Ain],
    [.Alif, .Lam, .Ya, .Ha],
    [.Seen, .Ba, .Ya, .Lam, .Alif],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Fa, .Ra],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Nun, .Ya],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 99 ∧ verseTotal .Arabic v0_96 = 5870 := ⟨rfl, rfl⟩

/-- 3:98 (Pym 50, 3075). -/
def v0_97 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ha, .Ya, .Dal],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 50 ∧ verseTotal .Arabic v0_97 = 3075 := ⟨rfl, rfl⟩

/-- 3:99 (Pym 77, 6005). -/
def v0_98 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Mim],
    [.Ta, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Ta, .Ba, .Ghain, .Waw, .Nun, .Ha, .Alif],
    [.Ain, .Waw, .Jim, .Alif],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Alif, .Fa, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 77 ∧ verseTotal .Arabic v0_98 = 6005 := ⟨rfl, rfl⟩

/-- 3:100 (Pym 69, 4483). -/
def v0_99 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Ra, .Dal, .Waw, .Kaf, .Mim],
    [.Ba, .Ain, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 69 ∧ verseTotal .Arabic v0_99 = 4483 := ⟨rfl, rfl⟩

/-- 3:101 (Pym 74, 5282). -/
def v0_100 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Ya, .Fa],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Fa, .Ya, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Ta, .Sad, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 74 ∧ verseTotal .Arabic v0_100 = 5282 := ⟨rfl, rfl⟩

/-- 3:102 (Pym 54, 4193). -/
def v0_101 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Ta, .Qaf, .Alif, .Ta, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Mim, .Waw, .Ta, .Nun],
    [.Alif, .Lam, .Alif],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 54 ∧ verseTotal .Arabic v0_101 = 4193 := ⟨rfl, rfl⟩

/-- 3:103 (Pym 157, 12215). -/
def v0_102 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Ta, .Sad, .Mim, .Waw, .Alif],
    [.Ba, .Hha, .Ba, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Fa, .Ra, .Qaf, .Waw, .Alif],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Dhal],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Ain, .Dal, .Alif, .Alif],
    [.Fa, .Alif, .Lam, .Fa],
    [.Ba, .Ya, .Nun],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Ta, .Mim],
    [.Ba, .Nun, .Ain, .Mim, .Ta, .Ha],
    [.Alif, .Kha, .Waw, .Alif, .Nun, .Alif],
    [.Waw, .Kaf, .Nun, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Shin, .Fa, .Alif],
    [.Hha, .Fa, .Ra, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Fa, .Alif, .Nun, .Qaf, .Dhal, .Kaf, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 157 ∧ verseTotal .Arabic v0_102 = 12215 := ⟨rfl, rfl⟩

/-- 3:104 (Pym 70, 3417). -/
def v0_103 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ta, .Kaf, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Mim, .Ha],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Kha, .Ya, .Ra],
    [.Waw, .Ya, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Ya, .Nun, .Ha, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 70 ∧ verseTotal .Arabic v0_103 = 3417 := ⟨rfl, rfl⟩

/-- 3:105 (Pym 65, 5934). -/
def v0_104 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Fa, .Ra, .Qaf, .Waw, .Alif],
    [.Waw, .Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 65 ∧ verseTotal .Arabic v0_104 = 5934 := ⟨rfl, rfl⟩

/-- 3:106 (Pym 81, 7218). -/
def v0_105 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Ba, .Ya, .Dad],
    [.Waw, .Jim, .Waw, .Ha],
    [.Waw, .Ta, .Seen, .Waw, .Dal],
    [.Waw, .Jim, .Waw, .Ha],
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Waw, .Dal, .Ta],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Alif, .Kaf, .Fa, .Ra, .Ta, .Mim],
    [.Ba, .Ain, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 81 ∧ verseTotal .Arabic v0_105 = 7218 := ⟨rfl, rfl⟩

/-- 3:107 (Pym 43, 3438). -/
def v0_106 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ba, .Ya, .Dad, .Ta],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Fa, .Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 43 ∧ verseTotal .Arabic v0_106 = 3438 := ⟨rfl, rfl⟩

/-- 3:108 (Pym 49, 3260). -/
def v0_107 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Ta, .Lam, .Waw, .Ha, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Ya, .Dal],
    [.Zah, .Lam, .Mim, .Alif],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 49 ∧ verseTotal .Arabic v0_107 = 3260 := ⟨rfl, rfl⟩

/-- 3:109 (Pym 44, 2974). -/
def v0_108 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 44 ∧ verseTotal .Arabic v0_108 = 2974 := ⟨rfl, rfl⟩

/-- 3:110 (Pym 113, 8539). -/
def v0_109 : VerseOf .Arabic := [
    [.Kaf, .Nun, .Ta, .Mim],
    [.Kha, .Ya, .Ra],
    [.Alif, .Mim, .Ha],
    [.Alif, .Kha, .Ra, .Jim, .Ta],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ta, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Ta, .Nun, .Ha, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Ta, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Waw],
    [.Alif, .Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Kaf, .Alif, .Nun],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Waw, .Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 113 ∧ verseTotal .Arabic v0_109 = 8539 := ⟨rfl, rfl⟩

/-- 3:111 (Pym 48, 3891). -/
def v0_110 : VerseOf .Arabic := [
    [.Lam, .Nun],
    [.Ya, .Dad, .Ra, .Waw, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Dhal, .Ya],
    [.Waw, .Alif, .Nun],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Kaf, .Mim],
    [.Ya, .Waw, .Lam, .Waw, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Dal, .Ba, .Alif, .Ra],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 48 ∧ verseTotal .Arabic v0_110 = 3891 := ⟨rfl, rfl⟩

/-- 3:112 (Pym 152, 12740). -/
def v0_111 : VerseOf .Arabic := [
    [.Dad, .Ra, .Ba, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Lam, .Ha],
    [.Alif, .Ya, .Nun],
    [.Mim, .Alif],
    [.Tha, .Qaf, .Fa, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Hha, .Ba, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Hha, .Ba, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ba, .Alif, .Alif, .Waw, .Alif],
    [.Ba, .Ghain, .Dad, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Dad, .Ra, .Ba, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Seen, .Kaf, .Nun, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Qaf, .Ta, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Ba, .Ya, .Alif, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Qaf],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Ain, .Sad, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 152 ∧ verseTotal .Arabic v0_111 = 12740 := ⟨rfl, rfl⟩

/-- 3:113 (Pym 59, 2269). -/
def v0_112 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen, .Waw, .Alif],
    [.Seen, .Waw, .Alif, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Mim, .Ha],
    [.Qaf, .Alif, .Ya, .Mim, .Ha],
    [.Ya, .Ta, .Lam, .Waw, .Nun],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Ha, .Mim],
    [.Ya, .Seen, .Jim, .Dal, .Waw, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 59 ∧ verseTotal .Arabic v0_112 = 2269 := ⟨rfl, rfl⟩

/-- 3:114 (Pym 84, 4603). -/
def v0_113 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Ya, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Ya, .Nun, .Ha, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Ya, .Seen, .Alif, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Ya, .Ra, .Alif, .Ta],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 84 ∧ verseTotal .Arabic v0_113 = 4603 := ⟨rfl, rfl⟩

/-- 3:115 (Pym 40, 2480). -/
def v0_114 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Fa, .Lam, .Nun],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 40 ∧ verseTotal .Arabic v0_114 = 2480 := ⟨rfl, rfl⟩

/-- 3:116 (Pym 77, 4867). -/
def v0_115 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Nun],
    [.Ta, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 77 ∧ verseTotal .Arabic v0_115 = 4867 := ⟨rfl, rfl⟩

/-- 3:117 (Pym 98, 8660). -/
def v0_116 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Ra, .Ya, .Hha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Sad, .Ra],
    [.Alif, .Sad, .Alif, .Ba, .Ta],
    [.Hha, .Ra, .Tha],
    [.Qaf, .Waw, .Mim],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Alif, .Ha, .Lam, .Kaf, .Ta, .Ha],
    [.Waw, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 98 ∧ verseTotal .Arabic v0_116 = 8660 := ⟨rfl, rfl⟩

/-- 3:118 (Pym 125, 10967). -/
def v0_117 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Ba, .Tta, .Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ya, .Alif, .Lam, .Waw, .Nun, .Kaf, .Mim],
    [.Kha, .Ba, .Alif, .Lam, .Alif],
    [.Waw, .Dal, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ain, .Nun, .Ta, .Mim],
    [.Qaf, .Dal],
    [.Ba, .Dal, .Ta],
    [.Alif, .Lam, .Ba, .Ghain, .Dad, .Alif, .Alif],
    [.Mim, .Nun],
    [.Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Kha, .Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Qaf, .Dal],
    [.Ba, .Ya, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 125 ∧ verseTotal .Arabic v0_117 = 10967 := ⟨rfl, rfl⟩

/-- 3:119 (Pym 127, 12255). -/
def v0_118 : VerseOf .Arabic := [
    [.Ha, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Waw, .Lam, .Alif, .Alif],
    [.Ta, .Hha, .Ba, .Waw, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Ba, .Waw, .Nun, .Kaf, .Mim],
    [.Waw, .Ta, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Kaf, .Lam, .Ha],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Lam, .Qaf, .Waw, .Kaf, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Kha, .Lam, .Waw, .Alif],
    [.Ain, .Dad, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Alif, .Mim, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Ya, .Zah],
    [.Qaf, .Lam],
    [.Mim, .Waw, .Ta, .Waw, .Alif],
    [.Ba, .Ghain, .Ya, .Zah, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 127 ∧ verseTotal .Arabic v0_118 = 12255 := ⟨rfl, rfl⟩

/-- 3:120 (Pym 88, 5915). -/
def v0_119 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Mim, .Seen, .Seen, .Kaf, .Mim],
    [.Hha, .Seen, .Nun, .Ha],
    [.Ta, .Seen, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Ba, .Kaf, .Mim],
    [.Seen, .Ya, .Ya, .Ha],
    [.Ya, .Fa, .Ra, .Hha, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Dad, .Ra, .Kaf, .Mim],
    [.Kaf, .Ya, .Dal, .Ha, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Mim, .Hha, .Ya, .Tta]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 88 ∧ verseTotal .Arabic v0_119 = 5915 := ⟨rfl, rfl⟩

/-- 3:121 (Pym 49, 4116). -/
def v0_120 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ghain, .Dal, .Waw, .Ta],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam, .Kaf],
    [.Ta, .Ba, .Waw, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Mim, .Qaf, .Alif, .Ain, .Dal],
    [.Lam, .Lam, .Qaf, .Ta, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 49 ∧ verseTotal .Arabic v0_120 = 4116 := ⟨rfl, rfl⟩

/-- 3:122 (Pym 57, 3854). -/
def v0_121 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ha, .Mim, .Ta],
    [.Tta, .Alif, .Ya, .Fa, .Ta, .Alif, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Fa, .Shin, .Lam, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Ha, .Mim, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 57 ∧ verseTotal .Arabic v0_121 = 3854 := ⟨rfl, rfl⟩

/-- 3:123 (Pym 47, 3867). -/
def v0_122 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Nun, .Sad, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ba, .Dal, .Ra],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Dhal, .Lam, .Ha],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 47 ∧ verseTotal .Arabic v0_122 = 3867 := ⟨rfl, rfl⟩

/-- 3:124 (Pym 60, 3745). -/
def v0_123 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Lam, .Nun],
    [.Ya, .Kaf, .Fa, .Ya, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Mim, .Dal, .Kaf, .Mim],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ba, .Tha, .Lam, .Alif, .Tha, .Ha],
    [.Alif, .Lam, .Alif, .Fa],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Mim, .Nun, .Zay, .Lam, .Ya, .Nun]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 60 ∧ verseTotal .Arabic v0_123 = 3745 := ⟨rfl, rfl⟩

/-- 3:125 (Pym 69, 4947). -/
def v0_124 : VerseOf .Arabic := [
    [.Ba, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ta, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Waw, .Ya, .Alif, .Ta, .Waw, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Fa, .Waw, .Ra, .Ha, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Ya, .Mim, .Dal, .Dal, .Kaf, .Mim],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ba, .Kha, .Mim, .Seen, .Ha],
    [.Alif, .Lam, .Alif, .Fa],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Mim, .Seen, .Waw, .Mim, .Ya, .Nun]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 69 ∧ verseTotal .Arabic v0_124 = 4947 := ⟨rfl, rfl⟩

/-- 3:126 (Pym 68, 2569). -/
def v0_125 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Ta, .Tta, .Mim, .Ya, .Nun],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Nun, .Sad, .Ra],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 68 ∧ verseTotal .Arabic v0_125 = 2569 := ⟨rfl, rfl⟩

/-- 3:127 (Pym 43, 3133). -/
def v0_126 : VerseOf .Arabic := [
    [.Lam, .Ya, .Qaf, .Tta, .Ain],
    [.Tta, .Ra, .Fa, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Waw],
    [.Ya, .Kaf, .Ba, .Ta, .Ha, .Mim],
    [.Fa, .Ya, .Nun, .Qaf, .Lam, .Ba, .Waw, .Alif],
    [.Kha, .Alif, .Ya, .Ba, .Ya, .Nun]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 43 ∧ verseTotal .Arabic v0_126 = 3133 := ⟨rfl, rfl⟩

/-- 3:128 (Pym 45, 3440). -/
def v0_127 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Shin, .Ya, .Alif],
    [.Alif, .Waw],
    [.Ya, .Ta, .Waw, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Waw],
    [.Ya, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 45 ∧ verseTotal .Arabic v0_127 = 3440 := ⟨rfl, rfl⟩

/-- 3:129 (Pym 61, 6438). -/
def v0_128 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ain, .Dhal, .Ba],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_128_pair : verseCount .Arabic v0_128 = 61 ∧ verseTotal .Arabic v0_128 = 6438 := ⟨rfl, rfl⟩

/-- 3:130 (Pym 62, 4933). -/
def v0_129 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Ba, .Alif],
    [.Alif, .Dad, .Ain, .Alif, .Fa, .Alif],
    [.Mim, .Dad, .Alif, .Ain, .Fa, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_129_pair : verseCount .Arabic v0_129 = 62 ∧ verseTotal .Arabic v0_129 = 4933 := ⟨rfl, rfl⟩

/-- 3:131 (Pym 27, 2133). -/
def v0_130 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Ain, .Dal, .Ta],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_130_pair : verseCount .Arabic v0_130 = 27 ∧ verseTotal .Arabic v0_130 = 2133 := ⟨rfl, rfl⟩

/-- 3:132 (Pym 29, 1396). -/
def v0_131 : VerseOf .Arabic := [
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ra, .Hha, .Mim, .Waw, .Nun]
  ]
theorem v0_131_pair : verseCount .Arabic v0_131 = 29 ∧ verseTotal .Arabic v0_131 = 1396 := ⟨rfl, rfl⟩

/-- 3:133 (Pym 55, 5914). -/
def v0_132 : VerseOf .Arabic := [
    [.Waw, .Seen, .Alif, .Ra, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Jim, .Nun, .Ha],
    [.Ain, .Ra, .Dad, .Ha, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Ain, .Dal, .Ta],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_132_pair : verseCount .Arabic v0_132 = 55 ∧ verseTotal .Arabic v0_132 = 5914 := ⟨rfl, rfl⟩

/-- 3:134 (Pym 71, 6359). -/
def v0_133 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Ra, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Dad, .Ra, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Kaf, .Alif, .Zah, .Mim, .Ya, .Nun],
    [.Alif, .Lam, .Ghain, .Ya, .Zah],
    [.Waw, .Alif, .Lam, .Ain, .Alif, .Fa, .Ya, .Nun],
    [.Ain, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_133_pair : verseCount .Arabic v0_133 = 71 ∧ verseTotal .Arabic v0_133 = 6359 := ⟨rfl, rfl⟩

/-- 3:135 (Pym 104, 10205). -/
def v0_134 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Fa, .Ain, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Hha, .Shin, .Ha],
    [.Alif, .Waw],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Alif, .Lam, .Dhal, .Nun, .Waw, .Ba],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Mim],
    [.Ya, .Sad, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Fa, .Ain, .Lam, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_134_pair : verseCount .Arabic v0_134 = 104 ∧ verseTotal .Arabic v0_134 = 10205 := ⟨rfl, rfl⟩

/-- 3:136 (Pym 70, 5449). -/
def v0_135 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Jim, .Zay, .Alif, .Waw, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Nun, .Ain, .Mim],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Ain, .Alif, .Mim, .Lam, .Ya, .Nun]
  ]
theorem v0_135_pair : verseCount .Arabic v0_135 = 70 ∧ verseTotal .Arabic v0_135 = 5449 := ⟨rfl, rfl⟩

/-- 3:137 (Pym 54, 5505). -/
def v0_136 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Seen, .Nun, .Nun],
    [.Fa, .Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_136_pair : verseCount .Arabic v0_136 = 54 ∧ verseTotal .Arabic v0_136 = 5505 := ⟨rfl, rfl⟩

/-- 3:138 (Pym 29, 2652). -/
def v0_137 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Ba, .Ya, .Alif, .Nun],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Mim, .Waw, .Ain, .Zah, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_137_pair : verseCount .Arabic v0_137 = 29 ∧ verseTotal .Arabic v0_137 = 2652 := ⟨rfl, rfl⟩

/-- 3:139 (Pym 41, 2450). -/
def v0_138 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Ha, .Nun, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Waw, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_138_pair : verseCount .Arabic v0_138 = 41 ∧ verseTotal .Arabic v0_138 = 2450 := ⟨rfl, rfl⟩

/-- 3:140 (Pym 105, 7276). -/
def v0_139 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Mim, .Seen, .Seen, .Kaf, .Mim],
    [.Qaf, .Ra, .Hha],
    [.Fa, .Qaf, .Dal],
    [.Mim, .Seen],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Qaf, .Ra, .Hha],
    [.Mim, .Tha, .Lam, .Ha],
    [.Waw, .Ta, .Lam, .Kaf],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Mim],
    [.Nun, .Dal, .Alif, .Waw, .Lam, .Ha, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ya, .Ta, .Kha, .Dhal],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_139_pair : verseCount .Arabic v0_139 = 105 ∧ verseTotal .Arabic v0_139 = 7276 := ⟨rfl, rfl⟩

/-- 3:141 (Pym 33, 1695). -/
def v0_140 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Mim, .Hha, .Sad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ya, .Mim, .Hha, .Qaf],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_140_pair : verseCount .Arabic v0_140 = 33 ∧ verseTotal .Arabic v0_140 = 1695 := ⟨rfl, rfl⟩

/-- 3:142 (Pym 60, 3526). -/
def v0_141 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Hha, .Seen, .Ba, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ta, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Lam, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_141_pair : verseCount .Arabic v0_141 = 60 ∧ verseTotal .Arabic v0_141 = 3526 := ⟨rfl, rfl⟩

/-- 3:143 (Pym 51, 5436). -/
def v0_142 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ta, .Lam, .Qaf, .Waw, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Ra, .Alif, .Ya, .Ta, .Mim, .Waw, .Ha],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_142_pair : verseCount .Arabic v0_142 = 51 ∧ verseTotal .Arabic v0_142 = 5436 := ⟨rfl, rfl⟩

/-- 3:144 (Pym 107, 7142). -/
def v0_143 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Mim, .Hha, .Mim, .Dal],
    [.Alif, .Lam, .Alif],
    [.Ra, .Seen, .Waw, .Lam],
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Alif, .Fa, .Alif, .Nun],
    [.Mim, .Alif, .Ta],
    [.Alif, .Waw],
    [.Qaf, .Ta, .Lam],
    [.Alif, .Nun, .Qaf, .Lam, .Ba, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ain, .Qaf, .Alif, .Ba, .Kaf, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Nun, .Qaf, .Lam, .Ba],
    [.Ain, .Lam, .Ya],
    [.Ain, .Qaf, .Ba, .Ya, .Ha],
    [.Fa, .Lam, .Nun],
    [.Ya, .Dad, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Seen, .Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Shin, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_143_pair : verseCount .Arabic v0_143 = 107 ∧ verseTotal .Arabic v0_143 = 7142 := ⟨rfl, rfl⟩

/-- 3:145 (Pym 99, 7023). -/
def v0_144 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Nun, .Fa, .Seen],
    [.Alif, .Nun],
    [.Ta, .Mim, .Waw, .Ta],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Mim, .Waw, .Jim, .Lam, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ra, .Dal],
    [.Tha, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Nun, .Waw, .Ta, .Ha],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ra, .Dal],
    [.Tha, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Nun, .Waw, .Ta, .Ha],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Seen, .Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Shin, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_144_pair : verseCount .Arabic v0_144 = 99 ∧ verseTotal .Arabic v0_144 = 7023 := ⟨rfl, rfl⟩

/-- 3:146 (Pym 88, 4606). -/
def v0_145 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Ya, .Nun],
    [.Mim, .Nun],
    [.Nun, .Ba, .Ya],
    [.Qaf, .Alif, .Ta, .Lam],
    [.Mim, .Ain, .Ha],
    [.Ra, .Ba, .Ya, .Waw, .Nun],
    [.Kaf, .Tha, .Ya, .Ra],
    [.Fa, .Mim, .Alif],
    [.Waw, .Ha, .Nun, .Waw, .Alif],
    [.Lam, .Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Ha, .Mim],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Dad, .Ain, .Fa, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_145_pair : verseCount .Arabic v0_145 = 88 ∧ verseTotal .Arabic v0_145 = 4606 := ⟨rfl, rfl⟩

/-- 3:147 (Pym 87, 5907). -/
def v0_146 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Dhal, .Nun, .Waw, .Ba, .Nun, .Alif],
    [.Waw, .Alif, .Seen, .Ra, .Alif, .Fa, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Waw, .Tha, .Ba, .Ta],
    [.Alif, .Qaf, .Dal, .Alif, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Sad, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_146_pair : verseCount .Arabic v0_146 = 87 ∧ verseTotal .Arabic v0_146 = 5907 := ⟨rfl, rfl⟩

/-- 3:148 (Pym 50, 3009). -/
def v0_147 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Hha, .Seen, .Nun],
    [.Tha, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_147_pair : verseCount .Arabic v0_147 = 50 ∧ verseTotal .Arabic v0_147 = 3009 := ⟨rfl, rfl⟩

/-- 3:149 (Pym 64, 4776). -/
def v0_148 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Ra, .Dal, .Waw, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ain, .Qaf, .Alif, .Ba, .Kaf, .Mim],
    [.Fa, .Ta, .Nun, .Qaf, .Lam, .Ba, .Waw, .Alif],
    [.Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_148_pair : verseCount .Arabic v0_148 = 64 ∧ verseTotal .Arabic v0_148 = 4776 := ⟨rfl, rfl⟩

/-- 3:150 (Pym 26, 1494). -/
def v0_149 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Waw, .Lam, .Alif, .Kaf, .Mim],
    [.Waw, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_149_pair : verseCount .Arabic v0_149 = 26 ∧ verseTotal .Arabic v0_149 = 1494 := ⟨rfl, rfl⟩

/-- 3:151 (Pym 84, 4961). -/
def v0_150 : VerseOf .Arabic := [
    [.Seen, .Nun, .Lam, .Qaf, .Ya],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Ain, .Ba],
    [.Ba, .Mim, .Alif],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Nun, .Zay, .Lam],
    [.Ba, .Ha],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Ba, .Ya, .Seen],
    [.Mim, .Tha, .Waw, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_150_pair : verseCount .Arabic v0_150 = 84 ∧ verseTotal .Arabic v0_150 = 4961 := ⟨rfl, rfl⟩

/-- 3:152 (Pym 166, 13511). -/
def v0_151 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Sad, .Dal, .Qaf, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Dal, .Ha],
    [.Alif, .Dhal],
    [.Ta, .Hha, .Seen, .Waw, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Dhal, .Nun, .Ha],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Fa, .Shin, .Lam, .Ta, .Mim],
    [.Waw, .Ta, .Nun, .Alif, .Zay, .Ain, .Ta, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Waw, .Ain, .Sad, .Ya, .Ta, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Alif, .Ra, .Alif, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Ta, .Hha, .Ba, .Waw, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Tha, .Mim],
    [.Sad, .Ra, .Fa, .Kaf, .Mim],
    [.Ain, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Ba, .Ta, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ain, .Fa, .Alif],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Waw],
    [.Fa, .Dad, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_151_pair : verseCount .Arabic v0_151 = 166 ∧ verseTotal .Arabic v0_151 = 13511 := ⟨rfl, rfl⟩

/-- 3:153 (Pym 106, 9145). -/
def v0_152 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ta, .Sad, .Ain, .Dal, .Waw, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Lam, .Waw, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Hha, .Dal],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ya, .Dal, .Ain, .Waw, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Kha, .Ra, .Alif, .Kaf, .Mim],
    [.Fa, .Alif, .Tha, .Alif, .Ba, .Kaf, .Mim],
    [.Ghain, .Mim, .Alif],
    [.Ba, .Ghain, .Mim],
    [.Lam, .Kaf, .Ya, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Fa, .Alif, .Ta, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_152_pair : verseCount .Arabic v0_152 = 106 ∧ verseTotal .Arabic v0_152 = 9145 := ⟨rfl, rfl⟩

/-- 3:154 (Pym 291, 20591) — word-decomposed (long verse). -/
def v0_153_w0 : WordOf .Arabic := [.Tha, .Mim]
def v0_153_w1 : WordOf .Arabic := [.Alif, .Nun, .Zay, .Lam]
def v0_153_w2 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_153_w3 : WordOf .Arabic := [.Mim, .Nun]
def v0_153_w4 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_153_w5 : WordOf .Arabic := [.Alif, .Lam, .Ghain, .Mim]
def v0_153_w6 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Ha]
def v0_153_w7 : WordOf .Arabic := [.Nun, .Ain, .Alif, .Seen, .Alif]
def v0_153_w8 : WordOf .Arabic := [.Ya, .Ghain, .Shin, .Ya]
def v0_153_w9 : WordOf .Arabic := [.Tta, .Alif, .Ya, .Fa, .Ha]
def v0_153_w10 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_153_w11 : WordOf .Arabic := [.Waw, .Tta, .Alif, .Ya, .Fa, .Ha]
def v0_153_w12 : WordOf .Arabic := [.Qaf, .Dal]
def v0_153_w13 : WordOf .Arabic := [.Alif, .Ha, .Mim, .Ta, .Ha, .Mim]
def v0_153_w14 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim]
def v0_153_w15 : WordOf .Arabic := [.Ya, .Zah, .Nun, .Waw, .Nun]
def v0_153_w16 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Lam, .Ha]
def v0_153_w17 : WordOf .Arabic := [.Ghain, .Ya, .Ra]
def v0_153_w18 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_153_w19 : WordOf .Arabic := [.Zah, .Nun]
def v0_153_w20 : WordOf .Arabic := [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Ha]
def v0_153_w21 : WordOf .Arabic := [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun]
def v0_153_w22 : WordOf .Arabic := [.Ha, .Lam]
def v0_153_w23 : WordOf .Arabic := [.Lam, .Nun, .Alif]
def v0_153_w24 : WordOf .Arabic := [.Mim, .Nun]
def v0_153_w25 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Mim, .Ra]
def v0_153_w26 : WordOf .Arabic := [.Mim, .Nun]
def v0_153_w27 : WordOf .Arabic := [.Shin, .Ya, .Alif]
def v0_153_w28 : WordOf .Arabic := [.Qaf, .Lam]
def v0_153_w29 : WordOf .Arabic := [.Alif, .Nun]
def v0_153_w30 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Mim, .Ra]
def v0_153_w31 : WordOf .Arabic := [.Kaf, .Lam, .Ha]
def v0_153_w32 : WordOf .Arabic := [.Lam, .Lam, .Ha]
def v0_153_w33 : WordOf .Arabic := [.Ya, .Kha, .Fa, .Waw, .Nun]
def v0_153_w34 : WordOf .Arabic := [.Fa, .Ya]
def v0_153_w35 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim]
def v0_153_w36 : WordOf .Arabic := [.Mim, .Alif]
def v0_153_w37 : WordOf .Arabic := [.Lam, .Alif]
def v0_153_w38 : WordOf .Arabic := [.Ya, .Ba, .Dal, .Waw, .Nun]
def v0_153_w39 : WordOf .Arabic := [.Lam, .Kaf]
def v0_153_w40 : WordOf .Arabic := [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun]
def v0_153_w41 : WordOf .Arabic := [.Lam, .Waw]
def v0_153_w42 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_153_w43 : WordOf .Arabic := [.Lam, .Nun, .Alif]
def v0_153_w44 : WordOf .Arabic := [.Mim, .Nun]
def v0_153_w45 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Mim, .Ra]
def v0_153_w46 : WordOf .Arabic := [.Shin, .Ya, .Alif]
def v0_153_w47 : WordOf .Arabic := [.Mim, .Alif]
def v0_153_w48 : WordOf .Arabic := [.Qaf, .Ta, .Lam, .Nun, .Alif]
def v0_153_w49 : WordOf .Arabic := [.Ha, .Alif, .Ha, .Nun, .Alif]
def v0_153_w50 : WordOf .Arabic := [.Qaf, .Lam]
def v0_153_w51 : WordOf .Arabic := [.Lam, .Waw]
def v0_153_w52 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_153_w53 : WordOf .Arabic := [.Fa, .Ya]
def v0_153_w54 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta, .Kaf, .Mim]
def v0_153_w55 : WordOf .Arabic := [.Lam, .Ba, .Ra, .Zay]
def v0_153_w56 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_153_w57 : WordOf .Arabic := [.Kaf, .Ta, .Ba]
def v0_153_w58 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim]
def v0_153_w59 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ta, .Lam]
def v0_153_w60 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_153_w61 : WordOf .Arabic := [.Mim, .Dad, .Alif, .Jim, .Ain, .Ha, .Mim]
def v0_153_w62 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Ba, .Ta, .Lam, .Ya]
def v0_153_w63 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_153_w64 : WordOf .Arabic := [.Mim, .Alif]
def v0_153_w65 : WordOf .Arabic := [.Fa, .Ya]
def v0_153_w66 : WordOf .Arabic := [.Sad, .Dal, .Waw, .Ra, .Kaf, .Mim]
def v0_153_w67 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Mim, .Hha, .Sad]
def v0_153_w68 : WordOf .Arabic := [.Mim, .Alif]
def v0_153_w69 : WordOf .Arabic := [.Fa, .Ya]
def v0_153_w70 : WordOf .Arabic := [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim]
def v0_153_w71 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_153_w72 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim]
def v0_153_w73 : WordOf .Arabic := [.Ba, .Dhal, .Alif, .Ta]
def v0_153_w74 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
def v0_153 : VerseOf .Arabic := [v0_153_w0, v0_153_w1, v0_153_w2, v0_153_w3, v0_153_w4, v0_153_w5, v0_153_w6, v0_153_w7, v0_153_w8, v0_153_w9, v0_153_w10, v0_153_w11, v0_153_w12, v0_153_w13, v0_153_w14, v0_153_w15, v0_153_w16, v0_153_w17, v0_153_w18, v0_153_w19, v0_153_w20, v0_153_w21, v0_153_w22, v0_153_w23, v0_153_w24, v0_153_w25, v0_153_w26, v0_153_w27, v0_153_w28, v0_153_w29, v0_153_w30, v0_153_w31, v0_153_w32, v0_153_w33, v0_153_w34, v0_153_w35, v0_153_w36, v0_153_w37, v0_153_w38, v0_153_w39, v0_153_w40, v0_153_w41, v0_153_w42, v0_153_w43, v0_153_w44, v0_153_w45, v0_153_w46, v0_153_w47, v0_153_w48, v0_153_w49, v0_153_w50, v0_153_w51, v0_153_w52, v0_153_w53, v0_153_w54, v0_153_w55, v0_153_w56, v0_153_w57, v0_153_w58, v0_153_w59, v0_153_w60, v0_153_w61, v0_153_w62, v0_153_w63, v0_153_w64, v0_153_w65, v0_153_w66, v0_153_w67, v0_153_w68, v0_153_w69, v0_153_w70, v0_153_w71, v0_153_w72, v0_153_w73, v0_153_w74]
theorem v0_153_pair : verseCount .Arabic v0_153 = 291 ∧ verseTotal .Arabic v0_153 = 20591 := ⟨rfl, rfl⟩

/-- 3:155 (Pym 89, 6280). -/
def v0_154 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ta, .Qaf, .Ya],
    [.Alif, .Lam, .Jim, .Mim, .Ain, .Alif, .Nun],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Zay, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ba, .Ba, .Ain, .Dad],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ain, .Fa, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Hha, .Lam, .Ya, .Mim]
  ]
theorem v0_154_pair : verseCount .Arabic v0_154 = 89 ∧ verseTotal .Arabic v0_154 = 6280 := ⟨rfl, rfl⟩

/-- 3:156 (Pym 157, 11817). -/
def v0_155 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Dad, .Ra, .Ba, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ghain, .Zay, .Ya],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Mim, .Alif],
    [.Mim, .Alif, .Ta, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Lam, .Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Hha, .Seen, .Ra, .Ha],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ya, .Mim, .Ya, .Ta],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_155_pair : verseCount .Arabic v0_155 = 157 ∧ verseTotal .Arabic v0_155 = 11817 := ⟨rfl, rfl⟩

/-- 3:157 (Pym 53, 4651). -/
def v0_156 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Qaf, .Ta, .Lam, .Ta, .Mim],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw],
    [.Mim, .Ta, .Mim],
    [.Lam, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Kha, .Ya, .Ra],
    [.Mim, .Mim, .Alif],
    [.Ya, .Jim, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_156_pair : verseCount .Arabic v0_156 = 53 ∧ verseTotal .Arabic v0_156 = 4651 := ⟨rfl, rfl⟩

/-- 3:158 (Pym 28, 2654). -/
def v0_157 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Mim, .Ta, .Mim],
    [.Alif, .Waw],
    [.Qaf, .Ta, .Lam, .Ta, .Mim],
    [.Lam, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_157_pair : verseCount .Arabic v0_157 = 28 ∧ verseTotal .Arabic v0_157 = 2654 := ⟨rfl, rfl⟩

/-- 3:159 (Pym 121, 11678). -/
def v0_158 : VerseOf .Arabic := [
    [.Fa, .Ba, .Mim, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Nun, .Ta],
    [.Lam, .Ha, .Mim],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Nun, .Ta],
    [.Fa, .Zah, .Alif],
    [.Ghain, .Lam, .Ya, .Zah],
    [.Alif, .Lam, .Qaf, .Lam, .Ba],
    [.Lam, .Alif, .Nun, .Fa, .Dad, .Waw, .Alif],
    [.Mim, .Nun],
    [.Hha, .Waw, .Lam, .Kaf],
    [.Fa, .Alif, .Ain, .Fa],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Waw, .Shin, .Alif, .Waw, .Ra, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ain, .Zay, .Mim, .Ta],
    [.Fa, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Ta, .Waw, .Kaf, .Lam, .Ya, .Nun]
  ]
theorem v0_158_pair : verseCount .Arabic v0_158 = 121 ∧ verseTotal .Arabic v0_158 = 11678 := ⟨rfl, rfl⟩

/-- 3:160 (Pym 75, 6392). -/
def v0_159 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Nun, .Sad, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ghain, .Alif, .Lam, .Ba],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ya, .Kha, .Dhal, .Lam, .Kaf, .Mim],
    [.Fa, .Mim, .Nun],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Nun, .Sad, .Ra, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_159_pair : verseCount .Arabic v0_159 = 75 ∧ verseTotal .Arabic v0_159 = 6392 := ⟨rfl, rfl⟩

/-- 3:161 (Pym 68, 7111). -/
def v0_160 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Nun, .Ba, .Ya],
    [.Alif, .Nun],
    [.Ya, .Ghain, .Lam],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ghain, .Lam, .Lam],
    [.Ya, .Alif, .Ta],
    [.Ba, .Mim, .Alif],
    [.Ghain, .Lam],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Tha, .Mim],
    [.Ta, .Waw, .Fa, .Ya],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_160_pair : verseCount .Arabic v0_160 = 68 ∧ verseTotal .Arabic v0_160 = 7111 := ⟨rfl, rfl⟩

/-- 3:162 (Pym 53, 3314). -/
def v0_161 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Ra, .Dad, .Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Mim, .Nun],
    [.Ba, .Alif, .Alif],
    [.Ba, .Seen, .Kha, .Tta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_161_pair : verseCount .Arabic v0_161 = 53 ∧ verseTotal .Arabic v0_161 = 3314 := ⟨rfl, rfl⟩

/-- 3:163 (Pym 32, 1466). -/
def v0_162 : VerseOf .Arabic := [
    [.Ha, .Mim],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Sad, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_162_pair : verseCount .Arabic v0_162 = 32 ∧ verseTotal .Arabic v0_162 = 1466 := ⟨rfl, rfl⟩

/-- 3:164 (Pym 107, 5979). -/
def v0_163 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Dhal],
    [.Ba, .Ain, .Tha],
    [.Fa, .Ya, .Ha, .Mim],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Waw, .Ya, .Zay, .Kaf, .Ya, .Ha, .Mim],
    [.Waw, .Ya, .Ain, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Lam, .Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_163_pair : verseCount .Arabic v0_163 = 107 ∧ verseTotal .Arabic v0_163 = 5979 := ⟨rfl, rfl⟩

/-- 3:165 (Pym 73, 4847). -/
def v0_164 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Ta, .Kaf, .Mim],
    [.Mim, .Sad, .Ya, .Ba, .Ha],
    [.Qaf, .Dal],
    [.Alif, .Sad, .Ba, .Ta, .Mim],
    [.Mim, .Tha, .Lam, .Ya, .Ha, .Alif],
    [.Qaf, .Lam, .Ta, .Mim],
    [.Alif, .Nun, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Qaf, .Lam],
    [.Ha, .Waw],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_164_pair : verseCount .Arabic v0_164 = 73 ∧ verseTotal .Arabic v0_164 = 4847 := ⟨rfl, rfl⟩

/-- 3:166 (Pym 47, 2305). -/
def v0_165 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ta, .Qaf, .Ya],
    [.Alif, .Lam, .Jim, .Mim, .Ain, .Alif, .Nun],
    [.Fa, .Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_165_pair : verseCount .Arabic v0_165 = 47 ∧ verseTotal .Arabic v0_165 = 2305 := ⟨rfl, rfl⟩

/-- 3:167 (Pym 151, 7728). -/
def v0_166 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Nun, .Alif, .Fa, .Qaf, .Waw, .Alif],
    [.Waw, .Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Ta, .Ain, .Alif, .Lam, .Waw, .Alif],
    [.Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw],
    [.Alif, .Dal, .Fa, .Ain, .Waw, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw],
    [.Nun, .Ain, .Lam, .Mim],
    [.Qaf, .Ta, .Alif, .Lam, .Alif],
    [.Lam, .Alif, .Ta, .Ba, .Ain, .Nun, .Alif, .Kaf, .Mim],
    [.Ha, .Mim],
    [.Lam, .Lam, .Kaf, .Fa, .Ra],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Alif, .Qaf, .Ra, .Ba],
    [.Mim, .Nun, .Ha, .Mim],
    [.Lam, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ba, .Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Kaf, .Ta, .Mim, .Waw, .Nun]
  ]
theorem v0_166_pair : verseCount .Arabic v0_166 = 151 ∧ verseTotal .Arabic v0_166 = 7728 := ⟨rfl, rfl⟩

/-- 3:168 (Pym 74, 4688). -/
def v0_167 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Ain, .Dal, .Waw, .Alif],
    [.Lam, .Waw],
    [.Alif, .Tta, .Alif, .Ain, .Waw, .Nun, .Alif],
    [.Mim, .Alif],
    [.Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Qaf, .Lam],
    [.Fa, .Alif, .Dal, .Ra, .Alif, .Waw, .Alif],
    [.Ain, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_167_pair : verseCount .Arabic v0_167 = 74 ∧ verseTotal .Arabic v0_167 = 4688 := ⟨rfl, rfl⟩

/-- 3:169 (Pym 54, 3389). -/
def v0_168 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Seen, .Ba, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Mim, .Waw, .Alif, .Ta, .Alif],
    [.Ba, .Lam],
    [.Alif, .Hha, .Ya, .Alif, .Alif],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ra, .Zay, .Qaf, .Waw, .Nun]
  ]
theorem v0_168_pair : verseCount .Arabic v0_168 = 54 ∧ verseTotal .Arabic v0_168 = 3389 := ⟨rfl, rfl⟩

/-- 3:170 (Pym 78, 5939). -/
def v0_169 : VerseOf .Arabic := [
    [.Fa, .Ra, .Hha, .Ya, .Nun],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Ya, .Seen, .Ta, .Ba, .Shin, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ya, .Lam, .Hha, .Qaf, .Waw, .Alif],
    [.Ba, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_169_pair : verseCount .Arabic v0_169 = 78 ∧ verseTotal .Arabic v0_169 = 5939 := ⟨rfl, rfl⟩

/-- 3:171 (Pym 47, 3742). -/
def v0_170 : VerseOf .Arabic := [
    [.Ya, .Seen, .Ta, .Ba, .Shin, .Ra, .Waw, .Nun],
    [.Ba, .Nun, .Ain, .Mim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Fa, .Dad, .Lam],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Dad, .Ya, .Ain],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_170_pair : verseCount .Arabic v0_170 = 47 ∧ verseTotal .Arabic v0_170 = 3742 := ⟨rfl, rfl⟩

/-- 3:172 (Pym 69, 5167). -/
def v0_171 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Jim, .Alif, .Ba, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Qaf, .Ra, .Hha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Hha, .Seen, .Nun, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Jim, .Ra],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_171_pair : verseCount .Arabic v0_171 = 69 ∧ verseTotal .Arabic v0_171 = 5167 := ⟨rfl, rfl⟩

/-- 3:173 (Pym 77, 3512). -/
def v0_172 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Qaf, .Dal],
    [.Jim, .Mim, .Ain, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Alif, .Kha, .Shin, .Waw, .Ha, .Mim],
    [.Fa, .Zay, .Alif, .Dal, .Ha, .Mim],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Hha, .Seen, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_172_pair : verseCount .Arabic v0_172 = 77 ∧ verseTotal .Arabic v0_172 = 3512 := ⟨rfl, rfl⟩

/-- 3:174 (Pym 64, 6178). -/
def v0_173 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Qaf, .Lam, .Ba, .Waw, .Alif],
    [.Ba, .Nun, .Ain, .Mim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Fa, .Dad, .Lam],
    [.Lam, .Mim],
    [.Ya, .Mim, .Seen, .Seen, .Ha, .Mim],
    [.Seen, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Ra, .Dad, .Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Waw],
    [.Fa, .Dad, .Lam],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_173_pair : verseCount .Arabic v0_173 = 64 ∧ verseTotal .Arabic v0_173 = 6178 := ⟨rfl, rfl⟩

/-- 3:175 (Pym 54, 4776). -/
def v0_174 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ya, .Kha, .Waw, .Fa],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kha, .Alif, .Fa, .Waw, .Ha, .Mim],
    [.Waw, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_174_pair : verseCount .Arabic v0_174 = 54 ∧ verseTotal .Arabic v0_174 = 4776 := ⟨rfl, rfl⟩

/-- 3:176 (Pym 87, 7541). -/
def v0_175 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Zay, .Nun, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Seen, .Alif, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Nun],
    [.Ya, .Dad, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ya, .Jim, .Ain, .Lam],
    [.Lam, .Ha, .Mim],
    [.Hha, .Zah, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_175_pair : verseCount .Arabic v0_175 = 87 ∧ verseTotal .Arabic v0_175 = 7541 := ⟨rfl, rfl⟩

/-- 3:177 (Pym 53, 4635). -/
def v0_176 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Lam, .Nun],
    [.Ya, .Dad, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_176_pair : verseCount .Arabic v0_176 = 53 ∧ verseTotal .Arabic v0_176 = 4635 := ⟨rfl, rfl⟩

/-- 3:178 (Pym 74, 4499). -/
def v0_177 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Seen, .Ba, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Nun, .Mim, .Lam, .Ya],
    [.Lam, .Ha, .Mim],
    [.Kha, .Ya, .Ra],
    [.Lam, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Nun, .Mim, .Lam, .Ya],
    [.Lam, .Ha, .Mim],
    [.Lam, .Ya, .Zay, .Dal, .Alif, .Dal, .Waw, .Alif],
    [.Alif, .Tha, .Mim, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_177_pair : verseCount .Arabic v0_177 = 74 ∧ verseTotal .Arabic v0_177 = 4499 := ⟨rfl, rfl⟩

/-- 3:179 (Pym 146, 10216). -/
def v0_178 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Dhal, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Hha, .Ta, .Ya],
    [.Ya, .Mim, .Ya, .Zay],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Tha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ba],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Tta, .Lam, .Ain, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Ta, .Ba, .Ya],
    [.Mim, .Nun],
    [.Ra, .Seen, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Fa, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Fa, .Lam, .Kaf, .Mim],
    [.Alif, .Jim, .Ra],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_178_pair : verseCount .Arabic v0_178 = 146 ∧ verseTotal .Arabic v0_178 = 10216 := ⟨rfl, rfl⟩

/-- 3:180 (Pym 122, 9825). -/
def v0_179 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Seen, .Ba, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ba, .Kha, .Lam, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Ha, .Waw],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ba, .Lam],
    [.Ha, .Waw],
    [.Shin, .Ra],
    [.Lam, .Ha, .Mim],
    [.Seen, .Ya, .Tta, .Waw, .Qaf, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ba, .Kha, .Lam, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Ya, .Ra, .Alif, .Tha],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_179_pair : verseCount .Arabic v0_179 = 122 ∧ verseTotal .Arabic v0_179 = 9825 := ⟨rfl, rfl⟩

/-- 3:181 (Pym 95, 7954). -/
def v0_180 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Seen, .Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Ya, .Ra],
    [.Waw, .Nun, .Hha, .Nun],
    [.Alif, .Ghain, .Nun, .Ya, .Alif, .Alif],
    [.Seen, .Nun, .Kaf, .Ta, .Ba],
    [.Mim, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Qaf, .Ta, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Ba, .Ya, .Alif, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Qaf],
    [.Waw, .Nun, .Qaf, .Waw, .Lam],
    [.Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Hha, .Ra, .Ya, .Qaf]
  ]
theorem v0_180_pair : verseCount .Arabic v0_180 = 95 ∧ verseTotal .Arabic v0_180 = 7954 := ⟨rfl, rfl⟩

/-- 3:182 (Pym 37, 2764). -/
def v0_181 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Seen],
    [.Ba, .Zah, .Lam, .Alif, .Mim],
    [.Lam, .Lam, .Ain, .Ba, .Ya, .Dal]
  ]
theorem v0_181_pair : verseCount .Arabic v0_181 = 37 ∧ verseTotal .Arabic v0_181 = 2764 := ⟨rfl, rfl⟩

/-- 3:183 (Pym 120, 8327). -/
def v0_182 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Ha, .Dal],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Nun, .Waw, .Mim, .Nun],
    [.Lam, .Ra, .Seen, .Waw, .Lam],
    [.Hha, .Ta, .Ya],
    [.Ya, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Ba, .Qaf, .Ra, .Ba, .Alif, .Nun],
    [.Ta, .Alif, .Kaf, .Lam, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Qaf, .Lam],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ya],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Qaf, .Lam, .Ta, .Mim],
    [.Fa, .Lam, .Mim],
    [.Qaf, .Ta, .Lam, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_182_pair : verseCount .Arabic v0_182 = 120 ∧ verseTotal .Arabic v0_182 = 8327 := ⟨rfl, rfl⟩

/-- 3:184 (Pym 55, 3862). -/
def v0_183 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Kaf],
    [.Fa, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba],
    [.Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Jim, .Alif, .Alif, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Zay, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Nun, .Ya, .Ra]
  ]
theorem v0_183_pair : verseCount .Arabic v0_183 = 55 ∧ verseTotal .Arabic v0_183 = 3862 := ⟨rfl, rfl⟩

/-- 3:185 (Pym 99, 6468). -/
def v0_184 : VerseOf .Arabic := [
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Dhal, .Alif, .Ya, .Qaf, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Waw, .Alif, .Nun, .Mim, .Alif],
    [.Ta, .Waw, .Fa, .Waw, .Nun],
    [.Alif, .Jim, .Waw, .Ra, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Mim, .Nun],
    [.Zay, .Hha, .Zay, .Hha],
    [.Ain, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Alif, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Fa, .Alif, .Zay],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Ghain, .Ra, .Waw, .Ra]
  ]
theorem v0_184_pair : verseCount .Arabic v0_184 = 99 ∧ verseTotal .Arabic v0_184 = 6468 := ⟨rfl, rfl⟩

/-- 3:186 (Pym 108, 9582). -/
def v0_185 : VerseOf .Arabic := [
    [.Lam, .Ta, .Ba, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Lam, .Ta, .Seen, .Mim, .Ain, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Alif, .Dhal, .Ya],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ain, .Zay, .Mim],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_185_pair : verseCount .Arabic v0_185 = 108 ∧ verseTotal .Arabic v0_185 = 9582 := ⟨rfl, rfl⟩

/-- 3:187 (Pym 99, 11109). -/
def v0_186 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ya, .Tha, .Alif, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Ta, .Ba, .Ya, .Nun, .Nun, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Ta, .Mim, .Waw, .Nun, .Ha],
    [.Fa, .Nun, .Ba, .Dhal, .Waw, .Ha],
    [.Waw, .Ra, .Alif, .Alif],
    [.Zah, .Ha, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Tha, .Mim, .Nun, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Fa, .Ba, .Ya, .Seen],
    [.Mim, .Alif],
    [.Ya, .Shin, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_186_pair : verseCount .Arabic v0_186 = 99 ∧ verseTotal .Arabic v0_186 = 11109 := ⟨rfl, rfl⟩

/-- 3:188 (Pym 86, 5299). -/
def v0_187 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Hha, .Seen, .Ba, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Fa, .Ra, .Hha, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ta, .Waw, .Alif],
    [.Waw, .Ya, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Hha, .Mim, .Dal, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Hha, .Seen, .Ba, .Nun, .Ha, .Mim],
    [.Ba, .Mim, .Fa, .Alif, .Zay, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_187_pair : verseCount .Arabic v0_187 = 86 ∧ verseTotal .Arabic v0_187 = 5299 := ⟨rfl, rfl⟩

/-- 3:189 (Pym 38, 2595). -/
def v0_188 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_188_pair : verseCount .Arabic v0_188 = 38 ∧ verseTotal .Arabic v0_188 = 2595 := ⟨rfl, rfl⟩

/-- 3:190 (Pym 57, 4546). -/
def v0_189 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Kha, .Ta, .Lam, .Alif, .Fa],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_189_pair : verseCount .Arabic v0_189 = 57 ∧ verseTotal .Arabic v0_189 = 4546 := ⟨rfl, rfl⟩

/-- 3:191 (Pym 100, 9173). -/
def v0_190 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ya, .Alif, .Mim, .Alif],
    [.Waw, .Qaf, .Ain, .Waw, .Dal, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Jim, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun],
    [.Fa, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ra, .Ba, .Nun, .Alif],
    [.Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Ta],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Alif, .Tta, .Lam, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Kaf],
    [.Fa, .Qaf, .Nun, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_190_pair : verseCount .Arabic v0_190 = 100 ∧ verseTotal .Arabic v0_190 = 9173 := ⟨rfl, rfl⟩

/-- 3:192 (Pym 45, 4507). -/
def v0_191 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Ta, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Kha, .Zay, .Ya, .Ta, .Ha],
    [.Waw, .Mim, .Alif],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Nun, .Sad, .Alif, .Ra]
  ]
theorem v0_191_pair : verseCount .Arabic v0_191 = 45 ∧ verseTotal .Arabic v0_191 = 4507 := ⟨rfl, rfl⟩

/-- 3:193 (Pym 95, 6055). -/
def v0_192 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Nun, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Mim, .Nun, .Alif, .Dal, .Ya, .Alif],
    [.Ya, .Nun, .Alif, .Dal, .Ya],
    [.Lam, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Alif, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Mim, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Fa, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Dhal, .Nun, .Waw, .Ba, .Nun, .Alif],
    [.Waw, .Kaf, .Fa, .Ra],
    [.Ain, .Nun, .Alif],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Ta, .Waw, .Fa, .Nun, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Alif, .Ba, .Ra, .Alif, .Ra]
  ]
theorem v0_192_pair : verseCount .Arabic v0_192 = 95 ∧ verseTotal .Arabic v0_192 = 6055 := ⟨rfl, rfl⟩

/-- 3:194 (Pym 58, 4409). -/
def v0_193 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Alif, .Ta, .Nun, .Alif],
    [.Mim, .Alif],
    [.Waw, .Ain, .Dal, .Ta, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Seen, .Lam, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Zay, .Nun, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Alif],
    [.Ta, .Kha, .Lam, .Fa],
    [.Alif, .Lam, .Mim, .Ya, .Ain, .Alif, .Dal]
  ]
theorem v0_193_pair : verseCount .Arabic v0_193 = 58 ∧ verseTotal .Arabic v0_193 = 4409 := ⟨rfl, rfl⟩

/-- 3:195 (Pym 188, 15754). -/
def v0_194 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Jim, .Alif, .Ba],
    [.Lam, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Nun, .Ya],
    [.Lam, .Alif],
    [.Alif, .Dad, .Ya, .Ain],
    [.Ain, .Mim, .Lam],
    [.Ain, .Alif, .Mim, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Waw],
    [.Alif, .Nun, .Tha, .Ya],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dad],
    [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Waw, .Alif, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Dhal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam, .Ya],
    [.Waw, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Waw, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Lam, .Alif, .Kaf, .Fa, .Ra, .Nun],
    [.Ain, .Nun, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Lam, .Alif, .Dal, .Kha, .Lam, .Nun, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Tha, .Waw, .Alif, .Ba, .Alif],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Dal, .Ha],
    [.Hha, .Seen, .Nun],
    [.Alif, .Lam, .Tha, .Waw, .Alif, .Ba]
  ]
theorem v0_194_pair : verseCount .Arabic v0_194 = 188 ∧ verseTotal .Arabic v0_194 = 15754 := ⟨rfl, rfl⟩

/-- 3:196 (Pym 29, 3099). -/
def v0_195 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Ghain, .Ra, .Nun, .Kaf],
    [.Ta, .Qaf, .Lam, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Dal]
  ]
theorem v0_195_pair : verseCount .Arabic v0_195 = 29 ∧ verseTotal .Arabic v0_195 = 3099 := ⟨rfl, rfl⟩

/-- 3:197 (Pym 30, 1571). -/
def v0_196 : VerseOf .Arabic := [
    [.Mim, .Ta, .Alif, .Ain],
    [.Qaf, .Lam, .Ya, .Lam],
    [.Tha, .Mim],
    [.Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Ha, .Alif, .Dal]
  ]
theorem v0_196_pair : verseCount .Arabic v0_196 = 30 ∧ verseTotal .Arabic v0_196 = 1571 := ⟨rfl, rfl⟩

/-- 3:198 (Pym 85, 6650). -/
def v0_197 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Nun, .Zay, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Lam, .Lam, .Alif, .Ba, .Ra, .Alif, .Ra]
  ]
theorem v0_197_pair : verseCount .Arabic v0_197 = 85 ∧ verseTotal .Arabic v0_197 = 6650 := ⟨rfl, rfl⟩

/-- 3:199 (Pym 121, 6044). -/
def v0_198 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Kha, .Alif, .Shin, .Ain, .Ya, .Nun],
    [.Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ta, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim, .Nun, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_198_pair : verseCount .Arabic v0_198 = 121 ∧ verseTotal .Arabic v0_198 = 6044 := ⟨rfl, rfl⟩

/-- 3:200 (Pym 57, 3092). -/
def v0_199 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Sad, .Alif, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ra, .Alif, .Ba, .Tta, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_199_pair : verseCount .Arabic v0_199 = 57 ∧ verseTotal .Arabic v0_199 = 3092 := ⟨rfl, rfl⟩
