/-!
# The Tapestry — Quran 085, part 1 of 1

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


/-- 85:1 (Pym 35, 2268). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Ba, .Ra, .Waw, .Jim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 35 ∧ verseTotal .Arabic v0_0 = 2268 := ⟨rfl, rfl⟩

/-- 85:2 (Pym 13, 250). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ain, .Waw, .Dal]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 250 := ⟨rfl, rfl⟩

/-- 85:3 (Pym 11, 677). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Shin, .Alif, .Ha, .Dal],
    [.Waw, .Mim, .Shin, .Ha, .Waw, .Dal]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 11 ∧ verseTotal .Arabic v0_2 = 677 := ⟨rfl, rfl⟩

/-- 85:4 (Pym 15, 1278). -/
def v0_3 : VerseOf .Arabic := [
    [.Qaf, .Ta, .Lam],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kha, .Dal, .Waw, .Dal]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 15 ∧ verseTotal .Arabic v0_3 = 1278 := ⟨rfl, rfl⟩

/-- 85:5 (Pym 14, 1530). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Waw, .Qaf, .Waw, .Dal]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 14 ∧ verseTotal .Arabic v0_4 = 1530 := ⟨rfl, rfl⟩

/-- 85:6 (Pym 13, 1042). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ha, .Mim],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Qaf, .Ain, .Waw, .Dal]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 13 ∧ verseTotal .Arabic v0_5 = 1042 := ⟨rfl, rfl⟩

/-- 85:7 (Pym 27, 992). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Shin, .Ha, .Waw, .Dal]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 27 ∧ verseTotal .Arabic v0_6 = 992 := ⟨rfl, rfl⟩

/-- 85:8 (Pym 40, 861). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Nun, .Qaf, .Mim, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 40 ∧ verseTotal .Arabic v0_7 = 861 := ⟨rfl, rfl⟩

/-- 85:9 (Pym 40, 3305). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 40 ∧ verseTotal .Arabic v0_8 = 3305 := ⟨rfl, rfl⟩

/-- 85:10 (Pym 65, 5444). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ta, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Tha, .Mim],
    [.Lam, .Mim],
    [.Ya, .Ta, .Waw, .Ba, .Waw, .Alif],
    [.Fa, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Hha, .Ra, .Ya, .Qaf]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 65 ∧ verseTotal .Arabic v0_9 = 5444 := ⟨rfl, rfl⟩

/-- 85:11 (Pym 65, 5125). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 65 ∧ verseTotal .Arabic v0_10 = 5125 := ⟨rfl, rfl⟩

/-- 85:12 (Pym 13, 932). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ba, .Tta, .Shin],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 13 ∧ verseTotal .Arabic v0_11 = 932 := ⟨rfl, rfl⟩

/-- 85:13 (Pym 14, 193). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Ya, .Ba, .Dal, .Ya],
    [.Waw, .Ya, .Ain, .Ya, .Dal]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 14 ∧ verseTotal .Arabic v0_12 = 193 := ⟨rfl, rfl⟩

/-- 85:14 (Pym 15, 1385). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Alif, .Lam, .Waw, .Dal, .Waw, .Dal]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 15 ∧ verseTotal .Arabic v0_13 = 1385 := ⟨rfl, rfl⟩

/-- 85:15 (Pym 13, 1395). -/
def v0_14 : VerseOf .Arabic := [
    [.Dhal, .Waw],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Alif, .Lam, .Mim, .Jim, .Ya, .Dal]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 13 ∧ verseTotal .Arabic v0_14 = 1395 := ⟨rfl, rfl⟩

/-- 85:16 (Pym 11, 476). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Ain, .Alif, .Lam],
    [.Lam, .Mim, .Alif],
    [.Ya, .Ra, .Ya, .Dal]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 11 ∧ verseTotal .Arabic v0_15 = 476 := ⟨rfl, rfl⟩

/-- 85:17 (Pym 16, 1073). -/
def v0_16 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Alif, .Ta, .Alif, .Kaf],
    [.Hha, .Dal, .Ya, .Tha],
    [.Alif, .Lam, .Jim, .Nun, .Waw, .Dal]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 16 ∧ verseTotal .Arabic v0_16 = 1073 := ⟨rfl, rfl⟩

/-- 85:18 (Pym 10, 962). -/
def v0_17 : VerseOf .Arabic := [
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Tha, .Mim, .Waw, .Dal]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 10 ∧ verseTotal .Arabic v0_17 = 962 := ⟨rfl, rfl⟩

/-- 85:19 (Pym 19, 2352). -/
def v0_18 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Ta, .Kaf, .Dhal, .Ya, .Ba]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 19 ∧ verseTotal .Arabic v0_18 = 2352 := ⟨rfl, rfl⟩

/-- 85:20 (Pym 17, 491). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Waw, .Ra, .Alif, .Ya, .Ha, .Mim],
    [.Mim, .Hha, .Ya, .Tta]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 17 ∧ verseTotal .Arabic v0_19 = 491 := ⟨rfl, rfl⟩

/-- 85:21 (Pym 12, 451). -/
def v0_20 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ha, .Waw],
    [.Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Jim, .Ya, .Dal]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 12 ∧ verseTotal .Arabic v0_20 = 451 := ⟨rfl, rfl⟩

/-- 85:22 (Pym 10, 1168). -/
def v0_21 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Lam, .Waw, .Hha],
    [.Mim, .Hha, .Fa, .Waw, .Zah]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 10 ∧ verseTotal .Arabic v0_21 = 1168 := ⟨rfl, rfl⟩
