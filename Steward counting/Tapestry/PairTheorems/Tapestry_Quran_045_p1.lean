/-!
# The Tapestry — Quran 045, part 1 of 1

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


/-- 45:1 (Pym 21, 834). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Hha, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 21 ∧ verseTotal .Arabic v0_0 = 834 := ⟨rfl, rfl⟩

/-- 45:2 (Pym 29, 1341). -/
def v0_1 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 29 ∧ verseTotal .Arabic v0_1 = 1341 := ⟨rfl, rfl⟩

/-- 45:3 (Pym 31, 2416). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 31 ∧ verseTotal .Arabic v0_2 = 2416 := ⟨rfl, rfl⟩

/-- 45:4 (Pym 34, 2357). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ba, .Tha],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ba, .Ha],
    [.Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 34 ∧ verseTotal .Arabic v0_3 = 2357 := ⟨rfl, rfl⟩

/-- 45:5 (Pym 89, 5890). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ta, .Lam, .Alif, .Fa],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ra, .Zay, .Qaf],
    [.Fa, .Alif, .Hha, .Ya, .Alif],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Waw, .Ta, .Sad, .Ra, .Ya, .Fa],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 89 ∧ verseTotal .Arabic v0_4 = 5890 := ⟨rfl, rfl⟩

/-- 45:6 (Pym 53, 3033). -/
def v0_5 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Ta, .Lam, .Waw, .Ha, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Ba, .Alif, .Ya],
    [.Hha, .Dal, .Ya, .Tha],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ya, .Alif, .Ta, .Ha],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 53 ∧ verseTotal .Arabic v0_5 = 3033 := ⟨rfl, rfl⟩

/-- 45:7 (Pym 14, 779). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Lam, .Kaf, .Lam],
    [.Alif, .Fa, .Alif, .Kaf],
    [.Alif, .Tha, .Ya, .Mim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 14 ∧ verseTotal .Arabic v0_6 = 779 := ⟨rfl, rfl⟩

/-- 45:8 (Pym 57, 4946). -/
def v0_7 : VerseOf .Arabic := [
    [.Ya, .Seen, .Mim, .Ain],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Tha, .Mim],
    [.Ya, .Sad, .Ra],
    [.Mim, .Seen, .Ta, .Kaf, .Ba, .Ra, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Seen, .Mim, .Ain, .Ha, .Alif],
    [.Fa, .Ba, .Shin, .Ra, .Ha],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 57 ∧ verseTotal .Arabic v0_7 = 4946 := ⟨rfl, rfl⟩

/-- 45:9 (Pym 45, 4468). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Ta, .Kha, .Dhal, .Ha, .Alif],
    [.Ha, .Zay, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 45 ∧ verseTotal .Arabic v0_8 = 4468 := ⟨rfl, rfl⟩

/-- 45:10 (Pym 72, 6098). -/
def v0_9 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Waw, .Ra, .Alif, .Ya, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 72 ∧ verseTotal .Arabic v0_9 = 6098 := ⟨rfl, rfl⟩

/-- 45:11 (Pym 42, 3719). -/
def v0_10 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Ha, .Dal, .Ya],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ra, .Jim, .Zay],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 42 ∧ verseTotal .Arabic v0_10 = 3719 := ⟨rfl, rfl⟩

/-- 45:12 (Pym 63, 7167). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Seen, .Kha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Lam, .Ta, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Fa, .Ya, .Ha],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Waw, .Lam, .Ta, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 63 ∧ verseTotal .Arabic v0_11 = 7167 := ⟨rfl, rfl⟩

/-- 45:13 (Pym 60, 5289). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Seen, .Kha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Mim, .Nun, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 60 ∧ verseTotal .Arabic v0_12 = 5289 := ⟨rfl, rfl⟩

/-- 45:14 (Pym 61, 4059). -/
def v0_13 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ya, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Alif, .Ya, .Alif, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Jim, .Zay, .Ya],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 61 ∧ verseTotal .Arabic v0_13 = 4059 := ⟨rfl, rfl⟩

/-- 45:15 (Pym 44, 2592). -/
def v0_14 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Seen, .Alif, .Alif],
    [.Fa, .Ain, .Lam, .Ya, .Ha, .Alif],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 44 ∧ verseTotal .Arabic v0_14 = 2592 := ⟨rfl, rfl⟩

/-- 45:16 (Pym 74, 3941). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Nun, .Ba, .Waw, .Ha],
    [.Waw, .Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Waw, .Fa, .Dad, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 74 ∧ verseTotal .Arabic v0_15 = 3941 := ⟨rfl, rfl⟩

/-- 45:17 (Pym 102, 7180). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Fa, .Mim, .Alif],
    [.Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Ba, .Ghain, .Ya, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Ya, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 102 ∧ verseTotal .Arabic v0_16 = 7180 := ⟨rfl, rfl⟩

/-- 45:18 (Pym 55, 4281). -/
def v0_17 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ra, .Ya, .Ain, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain],
    [.Alif, .Ha, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 55 ∧ verseTotal .Arabic v0_17 = 4281 := ⟨rfl, rfl⟩

/-- 45:19 (Pym 64, 5566). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Nun],
    [.Ya, .Ghain, .Nun, .Waw, .Alif],
    [.Ain, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Ba, .Ain, .Dad],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 64 ∧ verseTotal .Arabic v0_18 = 5566 := ⟨rfl, rfl⟩

/-- 45:20 (Pym 32, 1862). -/
def v0_19 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Ba, .Sad, .Alif, .Ya, .Ra],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 32 ∧ verseTotal .Arabic v0_19 = 1862 := ⟨rfl, rfl⟩

/-- 45:21 (Pym 85, 4846). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Hha, .Seen, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Jim, .Ta, .Ra, .Hha, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Alif, .Nun],
    [.Nun, .Jim, .Ain, .Lam, .Ha, .Mim],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Seen, .Waw, .Alif, .Alif],
    [.Mim, .Hha, .Ya, .Alif, .Ha, .Mim],
    [.Waw, .Mim, .Mim, .Alif, .Ta, .Ha, .Mim],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Ya, .Hha, .Kaf, .Mim, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 85 ∧ verseTotal .Arabic v0_20 = 4846 := ⟨rfl, rfl⟩

/-- 45:22 (Pym 56, 4859). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Ta, .Jim, .Zay, .Ya],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 56 ∧ verseTotal .Arabic v0_21 = 4859 := ⟨rfl, rfl⟩

/-- 45:23 (Pym 94, 8925). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta],
    [.Mim, .Nun],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Ha, .Ha],
    [.Ha, .Waw, .Alif, .Ha],
    [.Waw, .Alif, .Dad, .Lam, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ain, .Lam, .Mim],
    [.Waw, .Kha, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Seen, .Mim, .Ain, .Ha],
    [.Waw, .Qaf, .Lam, .Ba, .Ha],
    [.Waw, .Jim, .Ain, .Lam],
    [.Ain, .Lam, .Ya],
    [.Ba, .Sad, .Ra, .Ha],
    [.Ghain, .Shin, .Alif, .Waw, .Ha],
    [.Fa, .Mim, .Nun],
    [.Ya, .Ha, .Dal, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 94 ∧ verseTotal .Arabic v0_22 = 8925 := ⟨rfl, rfl⟩

/-- 45:24 (Pym 78, 4052). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ha, .Ya],
    [.Alif, .Lam, .Alif],
    [.Hha, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Nun, .Mim, .Waw, .Ta],
    [.Waw, .Nun, .Hha, .Ya, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dal, .Ha, .Ra],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ba, .Dhal, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ya, .Zah, .Nun, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 78 ∧ verseTotal .Arabic v0_23 = 4052 := ⟨rfl, rfl⟩

/-- 45:25 (Pym 68, 4719). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Hha, .Jim, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ya, .Ta, .Waw, .Alif],
    [.Ba, .Alif, .Ba, .Alif, .Ya, .Nun, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 68 ∧ verseTotal .Arabic v0_24 = 4719 := ⟨rfl, rfl⟩

/-- 45:26 (Pym 70, 3905). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ya, .Ya, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Mim, .Ya, .Ta, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Jim, .Mim, .Ain, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 70 ∧ verseTotal .Arabic v0_25 = 3905 := ⟨rfl, rfl⟩

/-- 45:27 (Pym 52, 4317). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ya, .Waw, .Mim],
    [.Ta, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Kha, .Seen, .Ra],
    [.Alif, .Lam, .Mim, .Ba, .Tta, .Lam, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 52 ∧ verseTotal .Arabic v0_26 = 4317 := ⟨rfl, rfl⟩

/-- 45:28 (Pym 54, 3981). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Ya],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Jim, .Alif, .Tha, .Ya, .Ha],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Ta, .Dal, .Ain, .Ya],
    [.Alif, .Lam, .Ya],
    [.Kaf, .Ta, .Alif, .Ba, .Ha, .Alif],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ta, .Jim, .Zay, .Waw, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 54 ∧ verseTotal .Arabic v0_27 = 3981 := ⟨rfl, rfl⟩

/-- 45:29 (Pym 47, 4150). -/
def v0_28 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Kaf, .Ta, .Alif, .Ba, .Nun, .Alif],
    [.Ya, .Nun, .Tta, .Qaf],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Seen, .Ta, .Nun, .Seen, .Kha],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 47 ∧ verseTotal .Arabic v0_28 = 4150 := ⟨rfl, rfl⟩

/-- 45:30 (Pym 62, 4502). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Fa, .Ya, .Dal, .Kha, .Lam, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 62 ∧ verseTotal .Arabic v0_29 = 4502 := ⟨rfl, rfl⟩

/-- 45:31 (Pym 59, 5408). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Fa, .Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Ta, .Mim],
    [.Waw, .Kaf, .Nun, .Ta, .Mim],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 59 ∧ verseTotal .Arabic v0_30 = 5408 := ⟨rfl, rfl⟩

/-- 45:32 (Pym 78, 5659). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Waw, .Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha, .Alif],
    [.Qaf, .Lam, .Ta, .Mim],
    [.Mim, .Alif],
    [.Nun, .Dal, .Ra, .Ya],
    [.Mim, .Alif],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Nun],
    [.Nun, .Zah, .Nun],
    [.Alif, .Lam, .Alif],
    [.Zah, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Seen, .Ta, .Ya, .Qaf, .Nun, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 78 ∧ verseTotal .Arabic v0_31 = 5659 := ⟨rfl, rfl⟩

/-- 45:33 (Pym 43, 1593). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Ba, .Dal, .Alif],
    [.Lam, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta],
    [.Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Hha, .Alif, .Qaf],
    [.Ba, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 43 ∧ verseTotal .Arabic v0_32 = 1593 := ⟨rfl, rfl⟩

/-- 45:34 (Pym 61, 3053). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ya, .Lam],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Nun, .Nun, .Seen, .Alif, .Kaf, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Nun, .Seen, .Ya, .Ta, .Mim],
    [.Lam, .Qaf, .Alif, .Alif],
    [.Ya, .Waw, .Mim, .Kaf, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Nun, .Alif, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 61 ∧ verseTotal .Arabic v0_33 = 3053 := ⟨rfl, rfl⟩

/-- 45:35 (Pym 76, 7601). -/
def v0_34 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Ba, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Ta, .Kha, .Dhal, .Ta, .Mim],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Zay, .Waw, .Alif],
    [.Waw, .Ghain, .Ra, .Ta, .Kaf, .Mim],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Fa, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Seen, .Ta, .Ain, .Ta, .Ba, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 76 ∧ verseTotal .Arabic v0_34 = 7601 := ⟨rfl, rfl⟩

/-- 45:36 (Pym 37, 2643). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Ra, .Ba],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 37 ∧ verseTotal .Arabic v0_35 = 2643 := ⟨rfl, rfl⟩

/-- 45:37 (Pym 42, 2224). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Ba, .Ra, .Ya, .Alif, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 42 ∧ verseTotal .Arabic v0_36 = 2224 := ⟨rfl, rfl⟩
