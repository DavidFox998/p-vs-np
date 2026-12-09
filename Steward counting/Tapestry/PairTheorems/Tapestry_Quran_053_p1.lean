/-!
# The Tapestry — Quran 053, part 1 of 1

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


/-- 53:1 (Pym 31, 1639). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Nun, .Jim, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Waw, .Ya]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 31 ∧ verseTotal .Arabic v0_0 = 1639 := ⟨rfl, rfl⟩

/-- 53:2 (Pym 16, 2095). -/
def v0_1 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Dad, .Lam],
    [.Sad, .Alif, .Hha, .Ba, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ghain, .Waw, .Ya]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 16 ∧ verseTotal .Arabic v0_1 = 2095 := ⟨rfl, rfl⟩

/-- 53:3 (Pym 14, 388). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Nun, .Tta, .Qaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ha, .Waw, .Ya]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 14 ∧ verseTotal .Arabic v0_2 = 388 := ⟨rfl, rfl⟩

/-- 53:4 (Pym 14, 152). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif],
    [.Waw, .Hha, .Ya],
    [.Ya, .Waw, .Hha, .Ya]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 14 ∧ verseTotal .Arabic v0_3 = 152 := ⟨rfl, rfl⟩

/-- 53:5 (Pym 13, 610). -/
def v0_4 : VerseOf .Arabic := [
    [.Ain, .Lam, .Mim, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Qaf, .Waw, .Ya]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 13 ∧ verseTotal .Arabic v0_4 = 610 := ⟨rfl, rfl⟩

/-- 53:6 (Pym 11, 1508). -/
def v0_5 : VerseOf .Arabic := [
    [.Dhal, .Waw],
    [.Mim, .Ra, .Ha],
    [.Fa, .Alif, .Seen, .Ta, .Waw, .Ya]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 11 ∧ verseTotal .Arabic v0_5 = 1508 := ⟨rfl, rfl⟩

/-- 53:7 (Pym 15, 373). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Ba, .Alif, .Lam, .Alif, .Fa, .Qaf],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Ya]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 15 ∧ verseTotal .Arabic v0_6 = 373 := ⟨rfl, rfl⟩

/-- 53:8 (Pym 10, 1119). -/
def v0_7 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Dal, .Nun, .Alif],
    [.Fa, .Ta, .Dal, .Lam, .Ya]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 10 ∧ verseTotal .Arabic v0_7 = 1119 := ⟨rfl, rfl⟩

/-- 53:9 (Pym 18, 552). -/
def v0_8 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Alif, .Nun],
    [.Qaf, .Alif, .Ba],
    [.Qaf, .Waw, .Seen, .Ya, .Nun],
    [.Alif, .Waw],
    [.Alif, .Dal, .Nun, .Ya]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 18 ∧ verseTotal .Arabic v0_8 = 552 := ⟨rfl, rfl⟩

/-- 53:10 (Pym 18, 293). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ain, .Ba, .Dal, .Ha],
    [.Mim, .Alif],
    [.Alif, .Waw, .Hha, .Ya]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 18 ∧ verseTotal .Arabic v0_9 = 293 := ⟨rfl, rfl⟩

/-- 53:11 (Pym 16, 1137). -/
def v0_10 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Fa, .Waw, .Alif, .Dal],
    [.Mim, .Alif],
    [.Ra, .Alif, .Ya]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 16 ∧ verseTotal .Arabic v0_10 = 1137 := ⟨rfl, rfl⟩

/-- 53:12 (Pym 17, 1154). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ta, .Mim, .Alif, .Ra, .Waw, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ya, .Ra, .Ya]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 17 ∧ verseTotal .Arabic v0_11 = 1154 := ⟨rfl, rfl⟩

/-- 53:13 (Pym 15, 1249). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ra, .Alif, .Ha],
    [.Nun, .Zay, .Lam, .Ha],
    [.Alif, .Kha, .Ra, .Ya]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 15 ∧ verseTotal .Arabic v0_12 = 1249 := ⟨rfl, rfl⟩

/-- 53:14 (Pym 14, 929). -/
def v0_13 : VerseOf .Arabic := [
    [.Ain, .Nun, .Dal],
    [.Seen, .Dal, .Ra, .Ha],
    [.Alif, .Lam, .Mim, .Nun, .Ta, .Ha, .Ya]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 14 ∧ verseTotal .Arabic v0_13 = 929 := ⟨rfl, rfl⟩

/-- 53:15 (Pym 14, 276). -/
def v0_14 : VerseOf .Arabic := [
    [.Ain, .Nun, .Dal, .Ha, .Alif],
    [.Jim, .Nun, .Ha],
    [.Alif, .Lam, .Mim, .Alif, .Waw, .Ya]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 14 ∧ verseTotal .Arabic v0_14 = 276 := ⟨rfl, rfl⟩

/-- 53:16 (Pym 18, 3682). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ya, .Ghain, .Shin, .Ya],
    [.Alif, .Lam, .Seen, .Dal, .Ra, .Ha],
    [.Mim, .Alif],
    [.Ya, .Ghain, .Shin, .Ya]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 18 ∧ verseTotal .Arabic v0_15 = 3682 := ⟨rfl, rfl⟩

/-- 53:17 (Pym 16, 2438). -/
def v0_16 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Zay, .Alif, .Ghain],
    [.Alif, .Lam, .Ba, .Sad, .Ra],
    [.Waw, .Mim, .Alif],
    [.Tta, .Ghain, .Ya]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 16 ∧ verseTotal .Arabic v0_16 = 2438 := ⟨rfl, rfl⟩

/-- 53:18 (Pym 21, 1317). -/
def v0_17 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Ra, .Alif, .Ya],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ra, .Ba, .Ha],
    [.Alif, .Lam, .Kaf, .Ba, .Ra, .Ya]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 21 ∧ verseTotal .Arabic v0_17 = 1317 := ⟨rfl, rfl⟩

/-- 53:19 (Pym 18, 1318). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Lam, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Ain, .Zay, .Ya]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 18 ∧ verseTotal .Arabic v0_18 = 1318 := ⟨rfl, rfl⟩

/-- 53:20 (Pym 18, 2011). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Tha, .Alif, .Lam, .Tha, .Ha],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 18 ∧ verseTotal .Arabic v0_19 = 2011 := ⟨rfl, rfl⟩

/-- 53:21 (Pym 18, 1675). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Tha, .Ya]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 18 ∧ verseTotal .Arabic v0_20 = 1675 := ⟨rfl, rfl⟩

/-- 53:22 (Pym 14, 2184). -/
def v0_21 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Dhal, .Alif],
    [.Qaf, .Seen, .Mim, .Ha],
    [.Dad, .Ya, .Zay, .Ya]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 14 ∧ verseTotal .Arabic v0_21 = 2184 := ⟨rfl, rfl⟩

/-- 53:23 (Pym 99, 4642). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Ya],
    [.Alif, .Lam, .Alif],
    [.Alif, .Seen, .Mim, .Alif, .Alif],
    [.Seen, .Mim, .Ya, .Ta, .Mim, .Waw, .Ha, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Waw, .Alif, .Ba, .Alif, .Waw, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha, .Alif],
    [.Mim, .Nun],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Zah, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ha, .Waw, .Ya],
    [.Alif, .Lam, .Alif, .Nun, .Fa, .Seen],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Ha, .Dal, .Ya]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 99 ∧ verseTotal .Arabic v0_22 = 4642 := ⟨rfl, rfl⟩

/-- 53:24 (Pym 15, 804). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Alif],
    [.Ta, .Mim, .Nun, .Ya]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 15 ∧ verseTotal .Arabic v0_23 = 804 := ⟨rfl, rfl⟩

/-- 53:25 (Pym 17, 1066). -/
def v0_24 : VerseOf .Arabic := [
    [.Fa, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 17 ∧ verseTotal .Arabic v0_24 = 1066 := ⟨rfl, rfl⟩

/-- 53:26 (Pym 65, 6117). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Mim, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Lam, .Alif],
    [.Ta, .Ghain, .Nun, .Ya],
    [.Shin, .Fa, .Alif, .Ain, .Ta, .Ha, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Nun],
    [.Ya, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ra, .Dad, .Ya]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 65 ∧ verseTotal .Arabic v0_25 = 6117 := ⟨rfl, rfl⟩

/-- 53:27 (Pym 47, 3314). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Lam, .Ya, .Seen, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ta, .Seen, .Mim, .Ya, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Tha, .Ya]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 47 ∧ verseTotal .Arabic v0_26 = 3314 := ⟨rfl, rfl⟩

/-- 53:28 (Pym 51, 4650). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Zah, .Nun],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Zah, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Shin, .Ya, .Ya, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 51 ∧ verseTotal .Arabic v0_27 = 4650 := ⟨rfl, rfl⟩

/-- 53:29 (Pym 41, 3371). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun],
    [.Mim, .Nun],
    [.Ta, .Waw, .Lam, .Ya],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra, .Nun, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Ra, .Dal],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 41 ∧ verseTotal .Arabic v0_28 = 3371 := ⟨rfl, rfl⟩

/-- 53:30 (Pym 54, 4372). -/
def v0_29 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Ba, .Lam, .Ghain, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Nun],
    [.Dad, .Lam],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Nun],
    [.Alif, .Ha, .Ta, .Dal, .Ya]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 54 ∧ verseTotal .Arabic v0_29 = 4372 := ⟨rfl, rfl⟩

/-- 53:31 (Pym 73, 4135). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Alif, .Alif, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Hha, .Seen, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Seen, .Nun, .Ya]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 73 ∧ verseTotal .Arabic v0_30 = 4135 := ⟨rfl, rfl⟩

/-- 53:32 (Pym 129, 10409). -/
def v0_31 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Jim, .Ta, .Nun, .Ba, .Waw, .Nun],
    [.Kaf, .Ba, .Alif, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Alif, .Lam, .Fa, .Waw, .Alif, .Hha, .Shin],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Mim, .Mim],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Alif, .Seen, .Ain],
    [.Alif, .Lam, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Dhal],
    [.Alif, .Nun, .Shin, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Dhal],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Jim, .Nun, .Ha],
    [.Fa, .Ya],
    [.Ba, .Tta, .Waw, .Nun],
    [.Alif, .Mim, .Ha, .Alif, .Ta, .Kaf, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Zay, .Kaf, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Nun],
    [.Alif, .Ta, .Qaf, .Ya]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 129 ∧ verseTotal .Arabic v0_31 = 10409 := ⟨rfl, rfl⟩

/-- 53:33 (Pym 14, 1879). -/
def v0_32 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ra, .Alif, .Ya, .Ta],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ta, .Waw, .Lam, .Ya]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 14 ∧ verseTotal .Arabic v0_32 = 1879 := ⟨rfl, rfl⟩

/-- 53:34 (Pym 15, 308). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Tta, .Ya],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Waw, .Alif, .Kaf, .Dal, .Ya]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 15 ∧ verseTotal .Arabic v0_33 = 308 := ⟨rfl, rfl⟩

/-- 53:35 (Pym 19, 1624). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Ain, .Nun, .Dal, .Ha],
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Fa, .Ha, .Waw],
    [.Ya, .Ra, .Ya]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 19 ∧ verseTotal .Arabic v0_34 = 1624 := ⟨rfl, rfl⟩

/-- 53:36 (Pym 20, 601). -/
def v0_35 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Mim],
    [.Ya, .Nun, .Ba, .Alif],
    [.Ba, .Mim, .Alif],
    [.Fa, .Ya],
    [.Sad, .Hha, .Fa],
    [.Mim, .Waw, .Seen, .Ya]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 20 ∧ verseTotal .Arabic v0_35 = 601 := ⟨rfl, rfl⟩

/-- 53:37 (Pym 15, 1102). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Waw, .Fa, .Ya]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 15 ∧ verseTotal .Arabic v0_36 = 1102 := ⟨rfl, rfl⟩

/-- 53:38 (Pym 18, 1882). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ta, .Zay, .Ra],
    [.Waw, .Alif, .Zay, .Ra, .Ha],
    [.Waw, .Zay, .Ra],
    [.Alif, .Kha, .Ra, .Ya]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 18 ∧ verseTotal .Arabic v0_37 = 1882 := ⟨rfl, rfl⟩

/-- 53:39 (Pym 21, 592). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Ya, .Seen],
    [.Lam, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Seen, .Ain, .Ya]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 21 ∧ verseTotal .Arabic v0_38 = 592 := ⟨rfl, rfl⟩

/-- 53:40 (Pym 13, 568). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Seen, .Ain, .Ya, .Ha],
    [.Seen, .Waw, .Fa],
    [.Ya, .Ra, .Ya]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 13 ∧ verseTotal .Arabic v0_39 = 568 := ⟨rfl, rfl⟩

/-- 53:41 (Pym 19, 737). -/
def v0_40 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ya, .Jim, .Zay, .Alif, .Ha],
    [.Alif, .Lam, .Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Fa, .Ya]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 19 ∧ verseTotal .Arabic v0_40 = 737 := ⟨rfl, rfl⟩

/-- 53:42 (Pym 16, 856). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Mim, .Nun, .Ta, .Ha, .Ya]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 16 ∧ verseTotal .Arabic v0_41 = 856 := ⟨rfl, rfl⟩

/-- 53:43 (Pym 15, 941). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Dad, .Hha, .Kaf],
    [.Waw, .Alif, .Ba, .Kaf, .Ya]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 15 ∧ verseTotal .Arabic v0_42 = 941 := ⟨rfl, rfl⟩

/-- 53:44 (Pym 15, 541). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Mim, .Alif, .Ta],
    [.Waw, .Alif, .Hha, .Ya, .Alif]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 15 ∧ verseTotal .Arabic v0_43 = 541 := ⟨rfl, rfl⟩

/-- 53:45 (Pym 26, 2448). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Zay, .Waw, .Jim, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Tha, .Ya]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 26 ∧ verseTotal .Arabic v0_44 = 2448 := ⟨rfl, rfl⟩

/-- 53:46 (Pym 13, 1436). -/
def v0_45 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Nun, .Tta, .Fa, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Mim, .Nun, .Ya]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 13 ∧ verseTotal .Arabic v0_45 = 1436 := ⟨rfl, rfl⟩

/-- 53:47 (Pym 19, 1401). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Nun, .Shin, .Alif, .Ha],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 19 ∧ verseTotal .Arabic v0_46 = 1401 := ⟨rfl, rfl⟩

/-- 53:48 (Pym 15, 1301). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Ghain, .Nun, .Ya],
    [.Waw, .Alif, .Qaf, .Nun, .Ya]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 15 ∧ verseTotal .Arabic v0_47 = 1301 := ⟨rfl, rfl⟩

/-- 53:49 (Pym 14, 886). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Ra, .Ba],
    [.Alif, .Lam, .Shin, .Ain, .Ra, .Ya]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 14 ∧ verseTotal .Arabic v0_48 = 886 := ⟨rfl, rfl⟩

/-- 53:50 (Pym 18, 272). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Alif, .Ha, .Lam, .Kaf],
    [.Ain, .Alif, .Dal, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 18 ∧ verseTotal .Arabic v0_49 = 272 := ⟨rfl, rfl⟩

/-- 53:51 (Pym 12, 790). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Tha, .Mim, .Waw, .Dal],
    [.Fa, .Mim, .Alif],
    [.Alif, .Ba, .Qaf, .Ya]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 12 ∧ verseTotal .Arabic v0_50 = 790 := ⟨rfl, rfl⟩

/-- 53:52 (Pym 32, 2654). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ha, .Mim],
    [.Alif, .Zah, .Lam, .Mim],
    [.Waw, .Alif, .Tta, .Ghain, .Ya]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 32 ∧ verseTotal .Arabic v0_51 = 2654 := ⟨rfl, rfl⟩

/-- 53:53 (Pym 13, 610). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Ta, .Fa, .Kaf, .Ha],
    [.Alif, .Ha, .Waw, .Ya]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 13 ∧ verseTotal .Arabic v0_52 = 610 := ⟨rfl, rfl⟩

/-- 53:54 (Pym 11, 2738). -/
def v0_53 : VerseOf .Arabic := [
    [.Fa, .Ghain, .Shin, .Alif, .Ha, .Alif],
    [.Mim, .Alif],
    [.Ghain, .Shin, .Ya]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 11 ∧ verseTotal .Arabic v0_53 = 2738 := ⟨rfl, rfl⟩

/-- 53:55 (Pym 17, 1399). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Alif, .Lam, .Alif, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ta, .Ta, .Mim, .Alif, .Ra, .Ya]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 17 ∧ verseTotal .Arabic v0_54 = 1399 := ⟨rfl, rfl⟩

/-- 53:56 (Pym 20, 2815). -/
def v0_55 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Dhal, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 20 ∧ verseTotal .Arabic v0_55 = 2815 := ⟨rfl, rfl⟩

/-- 53:57 (Pym 10, 612). -/
def v0_56 : VerseOf .Arabic := [
    [.Alif, .Zay, .Fa, .Ta],
    [.Alif, .Lam, .Alif, .Zay, .Fa, .Ha]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 10 ∧ verseTotal .Arabic v0_56 = 612 := ⟨rfl, rfl⟩

/-- 53:58 (Pym 20, 758). -/
def v0_57 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Shin, .Fa, .Ha]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 20 ∧ verseTotal .Arabic v0_57 = 758 := ⟨rfl, rfl⟩

/-- 53:59 (Pym 19, 1961). -/
def v0_58 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Hha, .Dal, .Ya, .Tha],
    [.Ta, .Ain, .Jim, .Ba, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 19 ∧ verseTotal .Arabic v0_58 = 1961 := ⟨rfl, rfl⟩

/-- 53:60 (Pym 15, 1805). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Ta, .Dad, .Hha, .Kaf, .Waw, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ba, .Kaf, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 15 ∧ verseTotal .Arabic v0_59 = 1805 := ⟨rfl, rfl⟩

/-- 53:61 (Pym 11, 658). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Seen, .Alif, .Mim, .Dal, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 11 ∧ verseTotal .Arabic v0_60 = 658 := ⟨rfl, rfl⟩

/-- 53:62 (Pym 17, 310). -/
def v0_61 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ain, .Ba, .Dal, .Waw, .Alif]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 17 ∧ verseTotal .Arabic v0_61 = 310 := ⟨rfl, rfl⟩
