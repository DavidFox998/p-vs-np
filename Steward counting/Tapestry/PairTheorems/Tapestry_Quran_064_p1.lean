/-!
# The Tapestry — Quran 064, part 1 of 1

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


/-- 64:1 (Pym 78, 3852). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Seen, .Ba, .Hha],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 78 ∧ verseTotal .Arabic v0_0 = 3852 := ⟨rfl, rfl⟩

/-- 64:2 (Pym 47, 3378). -/
def v0_1 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Fa, .Mim, .Nun, .Kaf, .Mim],
    [.Kaf, .Alif, .Fa, .Ra],
    [.Waw, .Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Waw, .Mim, .Nun],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 47 ∧ verseTotal .Arabic v0_1 = 3378 := ⟨rfl, rfl⟩

/-- 64:3 (Pym 49, 3788). -/
def v0_2 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Sad, .Waw, .Ra, .Kaf, .Mim],
    [.Fa, .Alif, .Hha, .Seen, .Nun],
    [.Sad, .Waw, .Ra, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 49 ∧ verseTotal .Arabic v0_2 = 3788 := ⟨rfl, rfl⟩

/-- 64:4 (Pym 62, 5080). -/
def v0_3 : VerseOf .Arabic := [
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Seen, .Ra, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ain, .Lam, .Nun, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 62 ∧ verseTotal .Arabic v0_3 = 5080 := ⟨rfl, rfl⟩

/-- 64:5 (Pym 53, 4063). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Nun, .Ba, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Dhal, .Alif, .Qaf, .Waw, .Alif],
    [.Waw, .Ba, .Alif, .Lam],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 53 ∧ verseTotal .Arabic v0_4 = 4063 := ⟨rfl, rfl⟩

/-- 64:6 (Pym 82, 7436). -/
def v0_5 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ba, .Shin, .Ra],
    [.Ya, .Ha, .Dal, .Waw, .Nun, .Nun, .Alif],
    [.Fa, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Nun, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Nun, .Ya],
    [.Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 82 ∧ verseTotal .Arabic v0_5 = 7436 := ⟨rfl, rfl⟩

/-- 64:7 (Pym 69, 6290). -/
def v0_6 : VerseOf .Arabic := [
    [.Zay, .Ain, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Ya, .Ba, .Ain, .Tha, .Waw, .Alif],
    [.Qaf, .Lam],
    [.Ba, .Lam, .Ya],
    [.Waw, .Ra, .Ba, .Ya],
    [.Lam, .Ta, .Ba, .Ain, .Tha, .Nun],
    [.Tha, .Mim],
    [.Lam, .Ta, .Nun, .Ba, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Ta, .Mim],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ya, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 69 ∧ verseTotal .Arabic v0_6 = 6290 := ⟨rfl, rfl⟩

/-- 64:8 (Pym 51, 3249). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Waw, .Ra],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 51 ∧ verseTotal .Arabic v0_7 = 3249 := ⟨rfl, rfl⟩

/-- 64:9 (Pym 122, 9874). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Jim, .Mim, .Ain, .Kaf, .Mim],
    [.Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Jim, .Mim, .Ain],
    [.Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ta, .Ghain, .Alif, .Ba, .Nun],
    [.Waw, .Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ain, .Nun, .Ha],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Ha],
    [.Waw, .Ya, .Dal, .Kha, .Lam, .Ha],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 122 ∧ verseTotal .Arabic v0_8 = 9874 := ⟨rfl, rfl⟩

/-- 64:10 (Pym 59, 3995). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 59 ∧ verseTotal .Arabic v0_9 = 3995 := ⟨rfl, rfl⟩

/-- 64:11 (Pym 58, 2234). -/
def v0_10 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba],
    [.Mim, .Nun],
    [.Mim, .Sad, .Ya, .Ba, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ha, .Dal],
    [.Qaf, .Lam, .Ba, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 58 ∧ verseTotal .Arabic v0_10 = 2234 := ⟨rfl, rfl⟩

/-- 64:12 (Pym 59, 3442). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Ya, .Ta, .Mim],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Seen, .Waw, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 59 ∧ verseTotal .Arabic v0_11 = 3442 := ⟨rfl, rfl⟩

/-- 64:13 (Pym 37, 1157). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 37 ∧ verseTotal .Arabic v0_12 = 1157 := ⟨rfl, rfl⟩

/-- 64:14 (Pym 87, 7094). -/
def v0_13 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Kaf, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim],
    [.Ain, .Dal, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Alif, .Hha, .Dhal, .Ra, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ain, .Fa, .Waw, .Alif],
    [.Waw, .Ta, .Sad, .Fa, .Hha, .Waw, .Alif],
    [.Waw, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 87 ∧ verseTotal .Arabic v0_13 = 7094 := ⟨rfl, rfl⟩

/-- 64:15 (Pym 39, 2298). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim],
    [.Fa, .Ta, .Nun, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Dal, .Ha],
    [.Alif, .Jim, .Ra],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 39 ∧ verseTotal .Arabic v0_14 = 2298 := ⟨rfl, rfl⟩

/-- 64:16 (Pym 79, 4450). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Ta, .Mim],
    [.Waw, .Alif, .Seen, .Mim, .Ain, .Waw, .Alif],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Waw, .Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Waw, .Qaf],
    [.Shin, .Hha],
    [.Nun, .Fa, .Seen, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 79 ∧ verseTotal .Arabic v0_15 = 4450 := ⟨rfl, rfl⟩

/-- 64:17 (Pym 50, 5972). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Qaf, .Ra, .Dad, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ra, .Dad, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Ya, .Dad, .Alif, .Ain, .Fa, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Kaf, .Waw, .Ra],
    [.Hha, .Lam, .Ya, .Mim]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 50 ∧ verseTotal .Arabic v0_16 = 5972 := ⟨rfl, rfl⟩

/-- 64:18 (Pym 29, 1770). -/
def v0_17 : VerseOf .Arabic := [
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 29 ∧ verseTotal .Arabic v0_17 = 1770 := ⟨rfl, rfl⟩
