/-!
# The Tapestry — Quran 061, part 1 of 1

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


/-- 61:1 (Pym 62, 3011). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Seen, .Ba, .Hha],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 62 ∧ verseTotal .Arabic v0_0 = 3011 := ⟨rfl, rfl⟩

/-- 61:2 (Pym 34, 2287). -/
def v0_1 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Mim],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 34 ∧ verseTotal .Arabic v0_1 = 2287 := ⟨rfl, rfl⟩

/-- 61:3 (Pym 32, 2255). -/
def v0_2 : VerseOf .Arabic := [
    [.Kaf, .Ba, .Ra],
    [.Mim, .Qaf, .Ta, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 32 ∧ verseTotal .Arabic v0_2 = 2255 := ⟨rfl, rfl⟩

/-- 61:4 (Pym 46, 2548). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Sad, .Fa, .Alif],
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Ba, .Nun, .Ya, .Alif, .Nun],
    [.Mim, .Ra, .Sad, .Waw, .Sad]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 46 ∧ verseTotal .Arabic v0_3 = 2548 := ⟨rfl, rfl⟩

/-- 61:5 (Pym 101, 6879). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Mim],
    [.Ta, .Waw, .Dhal, .Waw, .Nun, .Nun, .Ya],
    [.Waw, .Qaf, .Dal],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun, .Ya],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Lam, .Mim, .Alif],
    [.Zay, .Alif, .Ghain, .Waw, .Alif],
    [.Alif, .Zay, .Alif, .Ghain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 101 ∧ verseTotal .Arabic v0_4 = 6879 := ⟨rfl, rfl⟩

/-- 61:6 (Pym 129, 6879). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Nun, .Ya],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Mim, .Ba, .Shin, .Ra, .Alif],
    [.Ba, .Ra, .Seen, .Waw, .Lam],
    [.Ya, .Alif, .Ta, .Ya],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ya],
    [.Alif, .Seen, .Mim, .Ha],
    [.Alif, .Hha, .Mim, .Dal],
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Seen, .Hha, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 129 ∧ verseTotal .Arabic v0_5 = 6879 := ⟨rfl, rfl⟩

/-- 61:7 (Pym 68, 4503). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Waw, .Ha, .Waw],
    [.Ya, .Dal, .Ain, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Seen, .Lam, .Alif, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 68 ∧ verseTotal .Arabic v0_6 = 4503 := ⟨rfl, rfl⟩

/-- 61:8 (Pym 54, 2356). -/
def v0_7 : VerseOf .Arabic := [
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Lam, .Ya, .Tta, .Fa, .Ya, .Waw, .Alif],
    [.Nun, .Waw, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ta, .Mim],
    [.Nun, .Waw, .Ra, .Ha],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 54 ∧ verseTotal .Arabic v0_7 = 2356 := ⟨rfl, rfl⟩

/-- 61:9 (Pym 60, 3929). -/
def v0_8 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ra, .Seen, .Lam],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Dal, .Ya, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Ya, .Zah, .Ha, .Ra, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Kaf, .Lam, .Ha],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 60 ∧ verseTotal .Arabic v0_8 = 3929 := ⟨rfl, rfl⟩

/-- 61:10 (Pym 47, 3233). -/
def v0_9 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ha, .Lam],
    [.Alif, .Dal, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ta, .Jim, .Alif, .Ra, .Ha],
    [.Ta, .Nun, .Jim, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 47 ∧ verseTotal .Arabic v0_9 = 3233 := ⟨rfl, rfl⟩

/-- 61:11 (Pym 72, 4904). -/
def v0_10 : VerseOf .Arabic := [
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Ta, .Jim, .Alif, .Ha, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 72 ∧ verseTotal .Arabic v0_10 = 4904 := ⟨rfl, rfl⟩

/-- 61:12 (Pym 75, 7963). -/
def v0_11 : VerseOf .Arabic := [
    [.Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Dhal, .Nun, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Ya, .Dal, .Kha, .Lam, .Kaf, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Mim, .Seen, .Alif, .Kaf, .Nun],
    [.Tta, .Ya, .Ba, .Ha],
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ain, .Dal, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 75 ∧ verseTotal .Arabic v0_11 = 7963 := ⟨rfl, rfl⟩

/-- 61:13 (Pym 41, 3326). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ra, .Ya],
    [.Ta, .Hha, .Ba, .Waw, .Nun, .Ha, .Alif],
    [.Nun, .Sad, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Fa, .Ta, .Hha],
    [.Qaf, .Ra, .Ya, .Ba],
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 41 ∧ verseTotal .Arabic v0_12 = 3326 := ⟨rfl, rfl⟩

/-- 61:14 (Pym 164, 8521). -/
def v0_13 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Sad, .Alif, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Lam, .Lam, .Hha, .Waw, .Alif, .Ra, .Ya, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Hha, .Waw, .Alif, .Ra, .Ya, .Waw, .Nun],
    [.Nun, .Hha, .Nun],
    [.Alif, .Nun, .Sad, .Alif, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Mim, .Nun, .Ta],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Waw, .Kaf, .Fa, .Ra, .Ta],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Fa, .Alif, .Ya, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ain, .Dal, .Waw, .Ha, .Mim],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Zah, .Alif, .Ha, .Ra, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 164 ∧ verseTotal .Arabic v0_13 = 8521 := ⟨rfl, rfl⟩
