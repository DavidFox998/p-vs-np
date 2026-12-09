/-!
# The Tapestry — Quran 071, part 1 of 1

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


/-- 71:1 (Pym 70, 4198). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Nun, .Waw, .Hha, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Nun, .Dhal, .Ra],
    [.Qaf, .Waw, .Mim, .Kaf],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 70 ∧ verseTotal .Arabic v0_0 = 4198 := ⟨rfl, rfl⟩

/-- 71:2 (Pym 22, 1501). -/
def v0_1 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 22 ∧ verseTotal .Arabic v0_1 = 1501 := ⟨rfl, rfl⟩

/-- 71:3 (Pym 25, 871). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 25 ∧ verseTotal .Arabic v0_2 = 871 := ⟨rfl, rfl⟩

/-- 71:4 (Pym 65, 6242). -/
def v0_3 : VerseOf .Arabic := [
    [.Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Nun, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Ya, .Waw, .Kha, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Alif, .Nun],
    [.Alif, .Jim, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Lam, .Alif],
    [.Ya, .Waw, .Kha, .Ra],
    [.Lam, .Waw],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 65 ∧ verseTotal .Arabic v0_3 = 6242 := ⟨rfl, rfl⟩

/-- 71:5 (Pym 26, 1364). -/
def v0_4 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Dal, .Ain, .Waw, .Ta],
    [.Qaf, .Waw, .Mim, .Ya],
    [.Lam, .Ya, .Lam, .Alif],
    [.Waw, .Nun, .Ha, .Alif, .Ra, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 26 ∧ verseTotal .Arabic v0_4 = 1364 := ⟨rfl, rfl⟩

/-- 71:6 (Pym 21, 825). -/
def v0_5 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim],
    [.Ya, .Zay, .Dal, .Ha, .Mim],
    [.Dal, .Ain, .Alif, .Ya, .Ya],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ra, .Alif, .Ra, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 21 ∧ verseTotal .Arabic v0_5 = 825 := ⟨rfl, rfl⟩

/-- 71:7 (Pym 79, 7691). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ya],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Dal, .Ain, .Waw, .Ta, .Ha, .Mim],
    [.Lam, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Jim, .Ain, .Lam, .Waw, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Ain, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Dhal, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Shin, .Waw, .Alif],
    [.Tha, .Ya, .Alif, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Sad, .Ra, .Waw, .Alif],
    [.Waw, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Alif, .Ra, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 79 ∧ verseTotal .Arabic v0_6 = 7691 := ⟨rfl, rfl⟩

/-- 71:8 (Pym 16, 1336). -/
def v0_7 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Ya],
    [.Dal, .Ain, .Waw, .Ta, .Ha, .Mim],
    [.Jim, .Ha, .Alif, .Ra, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 16 ∧ verseTotal .Arabic v0_7 = 1336 := ⟨rfl, rfl⟩

/-- 71:9 (Pym 28, 2632). -/
def v0_8 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ain, .Lam, .Nun, .Ta],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Seen, .Ra, .Ra, .Ta],
    [.Lam, .Ha, .Mim],
    [.Alif, .Seen, .Ra, .Alif, .Ra, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 28 ∧ verseTotal .Arabic v0_8 = 2632 := ⟨rfl, rfl⟩

/-- 71:10 (Pym 27, 4029). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Lam, .Ta],
    [.Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ghain, .Fa, .Alif, .Ra, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 27 ∧ verseTotal .Arabic v0_9 = 4029 := ⟨rfl, rfl⟩

/-- 71:11 (Pym 21, 1049). -/
def v0_10 : VerseOf .Arabic := [
    [.Ya, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Dal, .Ra, .Alif, .Ra, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 21 ∧ verseTotal .Arabic v0_10 = 1049 := ⟨rfl, rfl⟩

/-- 71:12 (Pym 44, 1452). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Ya, .Mim, .Dal, .Dal, .Kaf, .Mim],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam],
    [.Waw, .Ba, .Nun, .Ya, .Nun],
    [.Waw, .Ya, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Ya, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Ha, .Alif, .Ra, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 44 ∧ verseTotal .Arabic v0_11 = 1452 := ⟨rfl, rfl⟩

/-- 71:13 (Pym 20, 1194). -/
def v0_12 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ra, .Jim, .Waw, .Nun],
    [.Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Alif, .Ra, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 20 ∧ verseTotal .Arabic v0_12 = 1194 := ⟨rfl, rfl⟩

/-- 71:14 (Pym 14, 1118). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dal],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Alif, .Tta, .Waw, .Alif, .Ra, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 14 ∧ verseTotal .Arabic v0_13 = 1118 := ⟨rfl, rfl⟩

/-- 71:15 (Pym 31, 2337). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ba, .Ain],
    [.Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Tta, .Ba, .Alif, .Qaf, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 31 ∧ verseTotal .Arabic v0_14 = 2337 := ⟨rfl, rfl⟩

/-- 71:16 (Pym 31, 1687). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Fa, .Ya, .Ha, .Nun],
    [.Nun, .Waw, .Ra, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Seen, .Ra, .Alif, .Jim, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 31 ∧ verseTotal .Arabic v0_15 = 1687 := ⟨rfl, rfl⟩

/-- 71:17 (Pym 23, 2161). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ba, .Ta, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Nun, .Ba, .Alif, .Ta, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 23 ∧ verseTotal .Arabic v0_16 = 2161 := ⟨rfl, rfl⟩

/-- 71:18 (Pym 25, 2475). -/
def v0_17 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ya, .Ain, .Ya, .Dal, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ya, .Kha, .Ra, .Jim, .Kaf, .Mim],
    [.Alif, .Kha, .Ra, .Alif, .Jim, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 25 ∧ verseTotal .Arabic v0_17 = 2475 := ⟨rfl, rfl⟩

/-- 71:19 (Pym 21, 1370). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Seen, .Alif, .Tta, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 21 ∧ verseTotal .Arabic v0_18 = 1370 := ⟨rfl, rfl⟩

/-- 71:20 (Pym 20, 824). -/
def v0_19 : VerseOf .Arabic := [
    [.Lam, .Ta, .Seen, .Lam, .Kaf, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Seen, .Ba, .Lam, .Alif],
    [.Fa, .Jim, .Alif, .Jim, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 20 ∧ verseTotal .Arabic v0_19 = 824 := ⟨rfl, rfl⟩

/-- 71:21 (Pym 49, 2412). -/
def v0_20 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Nun, .Waw, .Hha],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ain, .Sad, .Waw, .Nun, .Ya],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Lam, .Mim],
    [.Ya, .Zay, .Dal, .Ha],
    [.Mim, .Alif, .Lam, .Ha],
    [.Waw, .Waw, .Lam, .Dal, .Ha],
    [.Alif, .Lam, .Alif],
    [.Kha, .Seen, .Alif, .Ra, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 49 ∧ verseTotal .Arabic v0_20 = 2412 := ⟨rfl, rfl⟩

/-- 71:22 (Pym 15, 758). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Mim, .Kaf, .Ra, .Waw, .Alif],
    [.Mim, .Kaf, .Ra, .Alif],
    [.Kaf, .Ba, .Alif, .Ra, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 15 ∧ verseTotal .Arabic v0_21 = 758 := ⟨rfl, rfl⟩

/-- 71:23 (Pym 53, 5656). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Dhal, .Ra, .Nun],
    [.Alif, .Lam, .Ha, .Ta, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Dhal, .Ra, .Nun],
    [.Waw, .Dal, .Alif],
    [.Waw, .Lam, .Alif],
    [.Seen, .Waw, .Alif, .Ain, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ghain, .Waw, .Tha],
    [.Waw, .Ya, .Ain, .Waw, .Qaf],
    [.Waw, .Nun, .Seen, .Ra, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 53 ∧ verseTotal .Arabic v0_22 = 5656 := ⟨rfl, rfl⟩

/-- 71:24 (Pym 35, 4083). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dal],
    [.Alif, .Dad, .Lam, .Waw, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Zay, .Dal],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Dad, .Lam, .Alif, .Lam, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 35 ∧ verseTotal .Arabic v0_23 = 4083 := ⟨rfl, rfl⟩

/-- 71:25 (Pym 54, 4246). -/
def v0_24 : VerseOf .Arabic := [
    [.Mim, .Mim, .Alif],
    [.Kha, .Tta, .Ya, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Ghain, .Ra, .Qaf, .Waw, .Alif],
    [.Fa, .Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Nun, .Alif, .Ra, .Alif],
    [.Fa, .Lam, .Mim],
    [.Ya, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Sad, .Alif, .Ra, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 54 ∧ verseTotal .Arabic v0_24 = 4246 := ⟨rfl, rfl⟩

/-- 71:26 (Pym 37, 3574). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Nun, .Waw, .Hha],
    [.Ra, .Ba],
    [.Lam, .Alif],
    [.Ta, .Dhal, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 37 ∧ verseTotal .Arabic v0_25 = 3574 := ⟨rfl, rfl⟩

/-- 71:27 (Pym 41, 3118). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun],
    [.Ta, .Dhal, .Ra, .Ha, .Mim],
    [.Ya, .Dad, .Lam, .Waw, .Alif],
    [.Ain, .Ba, .Alif, .Dal, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ya, .Lam, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Fa, .Alif, .Jim, .Ra, .Alif],
    [.Kaf, .Fa, .Alif, .Ra, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 41 ∧ verseTotal .Arabic v0_26 = 3118 := ⟨rfl, rfl⟩

/-- 71:28 (Pym 71, 5911). -/
def v0_27 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Ya],
    [.Waw, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya],
    [.Waw, .Lam, .Mim, .Nun],
    [.Dal, .Kha, .Lam],
    [.Ba, .Ya, .Ta, .Ya],
    [.Mim, .Waw, .Mim, .Nun, .Alif],
    [.Waw, .Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Waw, .Lam, .Alif],
    [.Ta, .Zay, .Dal],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ba, .Alif, .Ra, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 71 ∧ verseTotal .Arabic v0_27 = 5911 := ⟨rfl, rfl⟩
