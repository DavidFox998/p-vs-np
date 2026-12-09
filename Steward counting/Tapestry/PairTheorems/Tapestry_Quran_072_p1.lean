/-!
# The Tapestry — Quran 072, part 1 of 1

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


/-- 72:1 (Pym 68, 3032). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Qaf, .Lam],
    [.Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Nun, .Ha],
    [.Alif, .Seen, .Ta, .Mim, .Ain],
    [.Nun, .Fa, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Ain, .Jim, .Ba, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 68 ∧ verseTotal .Arabic v0_0 = 3032 := ⟨rfl, rfl⟩

/-- 72:2 (Pym 35, 1709). -/
def v0_1 : VerseOf .Arabic := [
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Shin, .Dal],
    [.Fa, .Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Waw, .Lam, .Nun],
    [.Nun, .Shin, .Ra, .Kaf],
    [.Ba, .Ra, .Ba, .Nun, .Alif],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 35 ∧ verseTotal .Arabic v0_1 = 1709 := ⟨rfl, rfl⟩

/-- 72:3 (Pym 33, 2759). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Ta, .Ain, .Alif, .Lam, .Ya],
    [.Jim, .Dal],
    [.Ra, .Ba, .Nun, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Sad, .Alif, .Hha, .Ba, .Ha],
    [.Waw, .Lam, .Alif],
    [.Waw, .Lam, .Dal, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 33 ∧ verseTotal .Arabic v0_2 = 2759 := ⟨rfl, rfl⟩

/-- 72:4 (Pym 28, 980). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Seen, .Fa, .Ya, .Ha, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Tta, .Tta, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 28 ∧ verseTotal .Arabic v0_3 = 980 := ⟨rfl, rfl⟩

/-- 72:5 (Pym 37, 2857). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Zah, .Nun, .Nun, .Alif],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Alif, .Nun, .Seen],
    [.Waw, .Alif, .Lam, .Jim, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 37 ∧ verseTotal .Arabic v0_4 = 2857 := ⟨rfl, rfl⟩

/-- 72:6 (Pym 46, 2300). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ra, .Jim, .Alif, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen],
    [.Ya, .Ain, .Waw, .Dhal, .Waw, .Nun],
    [.Ba, .Ra, .Jim, .Alif, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Fa, .Zay, .Alif, .Dal, .Waw, .Ha, .Mim],
    [.Ra, .Ha, .Qaf, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 46 ∧ verseTotal .Arabic v0_5 = 2300 := ⟨rfl, rfl⟩

/-- 72:7 (Pym 33, 3353). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Zah, .Nun, .Waw, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Zah, .Nun, .Nun, .Ta, .Mim],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Ya, .Ba, .Ain, .Tha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 33 ∧ verseTotal .Arabic v0_6 = 3353 := ⟨rfl, rfl⟩

/-- 72:8 (Pym 41, 1904). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Seen, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Waw, .Jim, .Dal, .Nun, .Alif, .Ha, .Alif],
    [.Mim, .Lam, .Ya, .Ta],
    [.Hha, .Ra, .Seen, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Waw, .Shin, .Ha, .Ba, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 41 ∧ verseTotal .Arabic v0_7 = 1904 := ⟨rfl, rfl⟩

/-- 72:9 (Pym 51, 2382). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Nun, .Qaf, .Ain, .Dal],
    [.Mim, .Nun, .Ha, .Alif],
    [.Mim, .Qaf, .Alif, .Ain, .Dal],
    [.Lam, .Lam, .Seen, .Mim, .Ain],
    [.Fa, .Mim, .Nun],
    [.Ya, .Seen, .Ta, .Mim, .Ain],
    [.Alif, .Lam, .Alif, .Nun],
    [.Ya, .Jim, .Dal],
    [.Lam, .Ha],
    [.Shin, .Ha, .Alif, .Ba, .Alif],
    [.Ra, .Sad, .Dal, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 51 ∧ verseTotal .Arabic v0_8 = 2382 := ⟨rfl, rfl⟩

/-- 72:10 (Pym 44, 3329). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Alif],
    [.Nun, .Dal, .Ra, .Ya],
    [.Alif, .Shin, .Ra],
    [.Alif, .Ra, .Ya, .Dal],
    [.Ba, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Mim],
    [.Alif, .Ra, .Alif, .Dal],
    [.Ba, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ra, .Shin, .Dal, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 44 ∧ verseTotal .Arabic v0_9 = 3329 := ⟨rfl, rfl⟩

/-- 72:11 (Pym 37, 1772). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Mim, .Nun, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Waw, .Nun],
    [.Waw, .Mim, .Nun, .Alif],
    [.Dal, .Waw, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Kaf, .Nun, .Alif],
    [.Tta, .Ra, .Alif, .Ya, .Qaf],
    [.Qaf, .Dal, .Dal, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 37 ∧ verseTotal .Arabic v0_10 = 1772 := ⟨rfl, rfl⟩

/-- 72:12 (Pym 39, 2937). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Zah, .Nun, .Nun, .Alif],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Nun, .Ain, .Jim, .Zay],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Nun],
    [.Nun, .Ain, .Jim, .Zay, .Ha],
    [.Ha, .Ra, .Ba, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 39 ∧ verseTotal .Arabic v0_11 = 2937 := ⟨rfl, rfl⟩

/-- 72:13 (Pym 52, 2792). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Fa, .Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Ra, .Ba, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ya, .Kha, .Alif, .Fa],
    [.Ba, .Kha, .Seen, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ra, .Ha, .Qaf, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 52 ∧ verseTotal .Arabic v0_12 = 2792 := ⟨rfl, rfl⟩

/-- 72:14 (Pym 49, 2328). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Mim, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Waw, .Nun],
    [.Waw, .Mim, .Nun, .Alif],
    [.Alif, .Lam, .Qaf, .Alif, .Seen, .Tta, .Waw, .Nun],
    [.Fa, .Mim, .Nun],
    [.Alif, .Seen, .Lam, .Mim],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ta, .Hha, .Ra, .Waw, .Alif],
    [.Ra, .Shin, .Dal, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 49 ∧ verseTotal .Arabic v0_13 = 2328 := ⟨rfl, rfl⟩

/-- 72:15 (Pym 27, 611). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Qaf, .Alif, .Seen, .Tta, .Waw, .Nun],
    [.Fa, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Jim, .Ha, .Nun, .Mim],
    [.Hha, .Tta, .Ba, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 27 ∧ verseTotal .Arabic v0_14 = 611 := ⟨rfl, rfl⟩

/-- 72:16 (Pym 39, 2611). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Waw],
    [.Alif, .Seen, .Ta, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Tta, .Ra, .Ya, .Qaf, .Ha],
    [.Lam, .Alif, .Seen, .Qaf, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Alif, .Alif],
    [.Ghain, .Dal, .Qaf, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 39 ∧ verseTotal .Arabic v0_15 = 2611 := ⟨rfl, rfl⟩

/-- 72:17 (Pym 39, 4237). -/
def v0_16 : VerseOf .Arabic := [
    [.Lam, .Nun, .Fa, .Ta, .Nun, .Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Ra, .Dad],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Ra, .Ba, .Ha],
    [.Ya, .Seen, .Lam, .Kaf, .Ha],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Sad, .Ain, .Dal, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 39 ∧ verseTotal .Arabic v0_16 = 4237 := ⟨rfl, rfl⟩

/-- 72:18 (Pym 31, 1043). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Alif, .Jim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 31 ∧ verseTotal .Arabic v0_17 = 1043 := ⟨rfl, rfl⟩

/-- 72:19 (Pym 41, 837). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Mim, .Alif],
    [.Qaf, .Alif, .Mim],
    [.Ain, .Ba, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dal, .Ain, .Waw, .Ha],
    [.Kaf, .Alif, .Dal, .Waw, .Alif],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha],
    [.Lam, .Ba, .Dal, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 41 ∧ verseTotal .Arabic v0_18 = 837 := ⟨rfl, rfl⟩

/-- 72:20 (Pym 26, 1094). -/
def v0_19 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Dal, .Ain, .Waw],
    [.Ra, .Ba, .Ya],
    [.Waw, .Lam, .Alif],
    [.Alif, .Shin, .Ra, .Kaf],
    [.Ba, .Ha],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 26 ∧ verseTotal .Arabic v0_19 = 1094 := ⟨rfl, rfl⟩

/-- 72:21 (Pym 24, 1946). -/
def v0_20 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Ya],
    [.Lam, .Alif],
    [.Alif, .Mim, .Lam, .Kaf],
    [.Lam, .Kaf, .Mim],
    [.Dad, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ra, .Shin, .Dal, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 24 ∧ verseTotal .Arabic v0_20 = 1946 := ⟨rfl, rfl⟩

/-- 72:22 (Pym 40, 1455). -/
def v0_21 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Ya],
    [.Lam, .Nun],
    [.Ya, .Jim, .Ya, .Ra, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Hha, .Dal],
    [.Waw, .Lam, .Nun],
    [.Alif, .Jim, .Dal],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Lam, .Ta, .Hha, .Dal, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 40 ∧ verseTotal .Arabic v0_21 = 1455 := ⟨rfl, rfl⟩

/-- 72:23 (Pym 64, 3878). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ba, .Lam, .Alif, .Ghain, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Alif, .Lam, .Alif, .Ta, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Sad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Lam, .Ha],
    [.Nun, .Alif, .Ra],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 64 ∧ verseTotal .Arabic v0_22 = 3878 := ⟨rfl, rfl⟩

/-- 72:24 (Pym 45, 3460). -/
def v0_23 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Fa, .Seen, .Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Dad, .Ain, .Fa],
    [.Nun, .Alif, .Sad, .Ra, .Alif],
    [.Waw, .Alif, .Qaf, .Lam],
    [.Ain, .Dal, .Dal, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 45 ∧ verseTotal .Arabic v0_23 = 3460 := ⟨rfl, rfl⟩

/-- 72:25 (Pym 36, 1733). -/
def v0_24 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Dal, .Ra, .Ya],
    [.Alif, .Qaf, .Ra, .Ya, .Ba],
    [.Mim, .Alif],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Alif, .Mim],
    [.Ya, .Jim, .Ain, .Lam],
    [.Lam, .Ha],
    [.Ra, .Ba, .Ya],
    [.Alif, .Mim, .Dal, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 36 ∧ verseTotal .Arabic v0_24 = 1733 := ⟨rfl, rfl⟩

/-- 72:26 (Pym 27, 3551). -/
def v0_25 : VerseOf .Arabic := [
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Fa, .Lam, .Alif],
    [.Ya, .Zah, .Ha, .Ra],
    [.Ain, .Lam, .Ya],
    [.Ghain, .Ya, .Ba, .Ha],
    [.Alif, .Hha, .Dal, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 27 ∧ verseTotal .Arabic v0_25 = 3551 := ⟨rfl, rfl⟩

/-- 72:27 (Pym 44, 3462). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ra, .Ta, .Dad, .Ya],
    [.Mim, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Nun, .Ha],
    [.Ya, .Seen, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha],
    [.Ra, .Sad, .Dal, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 44 ∧ verseTotal .Arabic v0_26 = 3462 := ⟨rfl, rfl⟩

/-- 72:28 (Pym 52, 3026). -/
def v0_27 : VerseOf .Arabic := [
    [.Lam, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Qaf, .Dal],
    [.Alif, .Ba, .Lam, .Ghain, .Waw, .Alif],
    [.Ra, .Seen, .Alif, .Lam, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Hha, .Alif, .Tta],
    [.Ba, .Mim, .Alif],
    [.Lam, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Hha, .Sad, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Dal, .Dal, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 52 ∧ verseTotal .Arabic v0_27 = 3026 := ⟨rfl, rfl⟩
