/-!
# The Tapestry — Quran 069, part 1 of 1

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


/-- 69:1 (Pym 25, 931). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Hha, .Alif, .Qaf, .Ha]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 25 ∧ verseTotal .Arabic v0_0 = 931 := ⟨rfl, rfl⟩

/-- 69:2 (Pym 8, 186). -/
def v0_1 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Lam, .Hha, .Alif, .Qaf, .Ha]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 8 ∧ verseTotal .Arabic v0_1 = 186 := ⟨rfl, rfl⟩

/-- 69:3 (Pym 16, 459). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Alif, .Lam, .Hha, .Alif, .Qaf, .Ha]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 16 ∧ verseTotal .Arabic v0_2 = 459 := ⟨rfl, rfl⟩

/-- 69:4 (Pym 20, 2162). -/
def v0_3 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Tha, .Mim, .Waw, .Dal],
    [.Waw, .Ain, .Alif, .Dal],
    [.Ba, .Alif, .Lam, .Qaf, .Alif, .Ra, .Ain, .Ha]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 20 ∧ verseTotal .Arabic v0_3 = 2162 := ⟨rfl, rfl⟩

/-- 69:5 (Pym 23, 1873). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Tha, .Mim, .Waw, .Dal],
    [.Fa, .Alif, .Ha, .Lam, .Kaf, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Tta, .Alif, .Ghain, .Ya, .Ha]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 23 ∧ verseTotal .Arabic v0_4 = 1873 := ⟨rfl, rfl⟩

/-- 69:6 (Pym 27, 1552). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Ain, .Alif, .Dal],
    [.Fa, .Alif, .Ha, .Lam, .Kaf, .Waw, .Alif],
    [.Ba, .Ra, .Ya, .Hha],
    [.Sad, .Ra, .Sad, .Ra],
    [.Ain, .Alif, .Ta, .Ya, .Ha]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 27 ∧ verseTotal .Arabic v0_5 = 1552 := ⟨rfl, rfl⟩

/-- 69:7 (Pym 68, 4836). -/
def v0_6 : VerseOf .Arabic := [
    [.Seen, .Kha, .Ra, .Ha, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Seen, .Ba, .Ain],
    [.Lam, .Ya, .Alif, .Lam],
    [.Waw, .Tha, .Mim, .Alif, .Nun, .Ya, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Hha, .Seen, .Waw, .Mim, .Alif],
    [.Fa, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Sad, .Ra, .Ain, .Ya],
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Ain, .Jim, .Alif, .Zay],
    [.Nun, .Kha, .Lam],
    [.Kha, .Alif, .Waw, .Ya, .Ha]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 68 ∧ verseTotal .Arabic v0_6 = 4836 := ⟨rfl, rfl⟩

/-- 69:8 (Pym 16, 1008). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Ha, .Lam],
    [.Ta, .Ra, .Ya],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Alif, .Qaf, .Ya, .Ha]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 16 ∧ verseTotal .Arabic v0_7 = 1008 := ⟨rfl, rfl⟩

/-- 69:9 (Pym 34, 2292). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Ta, .Fa, .Kaf, .Alif, .Ta],
    [.Ba, .Alif, .Lam, .Kha, .Alif, .Tta, .Ya, .Ha]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 34 ∧ verseTotal .Arabic v0_8 = 2292 := ⟨rfl, rfl⟩

/-- 69:10 (Pym 28, 3740). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Ain, .Sad, .Waw, .Alif],
    [.Ra, .Seen, .Waw, .Lam],
    [.Ra, .Ba, .Ha, .Mim],
    [.Fa, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Alif, .Kha, .Dhal, .Ha],
    [.Ra, .Alif, .Ba, .Ya, .Ha]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 28 ∧ verseTotal .Arabic v0_9 = 3740 := ⟨rfl, rfl⟩

/-- 69:11 (Pym 30, 1744). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Lam, .Mim, .Alif],
    [.Tta, .Ghain, .Ya],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Hha, .Mim, .Lam, .Nun, .Alif, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Jim, .Alif, .Ra, .Ya, .Ha]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 30 ∧ verseTotal .Arabic v0_10 = 1744 := ⟨rfl, rfl⟩

/-- 69:12 (Pym 29, 2939). -/
def v0_11 : VerseOf .Arabic := [
    [.Lam, .Nun, .Jim, .Ain, .Lam, .Ha, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Ta, .Dhal, .Kaf, .Ra, .Ha],
    [.Waw, .Ta, .Ain, .Ya, .Ha, .Alif],
    [.Alif, .Dhal, .Nun],
    [.Waw, .Alif, .Ain, .Ya, .Ha]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 29 ∧ verseTotal .Arabic v0_11 = 2939 := ⟨rfl, rfl⟩

/-- 69:13 (Pym 23, 2688). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Nun, .Fa, .Kha, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 23 ∧ verseTotal .Arabic v0_12 = 2688 := ⟨rfl, rfl⟩

/-- 69:14 (Pym 30, 2147). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Hha, .Mim, .Lam, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Fa, .Dal, .Kaf, .Ta, .Alif],
    [.Dal, .Kaf, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 30 ∧ verseTotal .Arabic v0_13 = 2147 := ⟨rfl, rfl⟩

/-- 69:15 (Pym 17, 1635). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Waw, .Qaf, .Ain, .Ta],
    [.Alif, .Lam, .Waw, .Alif, .Qaf, .Ain, .Ha]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 17 ∧ verseTotal .Arabic v0_14 = 1635 := ⟨rfl, rfl⟩

/-- 69:16 (Pym 25, 1878). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Shin, .Qaf, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Ha, .Ya],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Waw, .Alif, .Ha, .Ya, .Ha]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 25 ∧ verseTotal .Arabic v0_15 = 1878 := ⟨rfl, rfl⟩

/-- 69:17 (Pym 43, 2947). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ra, .Jim, .Alif, .Ya, .Ha, .Alif],
    [.Waw, .Ya, .Hha, .Mim, .Lam],
    [.Ain, .Ra, .Shin],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Tha, .Mim, .Alif, .Nun, .Ya, .Ha]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 43 ∧ verseTotal .Arabic v0_16 = 2947 := ⟨rfl, rfl⟩

/-- 69:18 (Pym 26, 4259). -/
def v0_17 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ta, .Ain, .Ra, .Dad, .Waw, .Nun],
    [.Lam, .Alif],
    [.Ta, .Kha, .Fa, .Ya],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Kha, .Alif, .Fa, .Ya, .Ha]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 26 ∧ verseTotal .Arabic v0_17 = 4259 := ⟨rfl, rfl⟩

/-- 69:19 (Pym 42, 2199). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Waw, .Ta, .Ya],
    [.Kaf, .Ta, .Alif, .Ba, .Ha],
    [.Ba, .Ya, .Mim, .Ya, .Nun, .Ha],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Ha, .Alif, .Waw, .Mim],
    [.Alif, .Qaf, .Ra, .Alif, .Waw, .Alif],
    [.Kaf, .Ta, .Alif, .Ba, .Ya, .Ha]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 42 ∧ verseTotal .Arabic v0_18 = 2199 := ⟨rfl, rfl⟩

/-- 69:20 (Pym 20, 1779). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Zah, .Nun, .Nun, .Ta],
    [.Alif, .Nun, .Ya],
    [.Mim, .Lam, .Alif, .Qaf],
    [.Hha, .Seen, .Alif, .Ba, .Ya, .Ha]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 20 ∧ verseTotal .Arabic v0_19 = 1779 := ⟨rfl, rfl⟩

/-- 69:21 (Pym 14, 1582). -/
def v0_20 : VerseOf .Arabic := [
    [.Fa, .Ha, .Waw],
    [.Fa, .Ya],
    [.Ain, .Ya, .Shin, .Ha],
    [.Ra, .Alif, .Dad, .Ya, .Ha]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 14 ∧ verseTotal .Arabic v0_20 = 1582 := ⟨rfl, rfl⟩

/-- 69:22 (Pym 10, 264). -/
def v0_21 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Jim, .Nun, .Ha],
    [.Ain, .Alif, .Lam, .Ya, .Ha]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 10 ∧ verseTotal .Arabic v0_21 = 264 := ⟨rfl, rfl⟩

/-- 69:23 (Pym 11, 271). -/
def v0_22 : VerseOf .Arabic := [
    [.Qaf, .Tta, .Waw, .Fa, .Ha, .Alif],
    [.Dal, .Alif, .Nun, .Ya, .Ha]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 11 ∧ verseTotal .Arabic v0_22 = 271 := ⟨rfl, rfl⟩

/-- 69:24 (Pym 40, 2153). -/
def v0_23 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Shin, .Ra, .Ba, .Waw, .Alif],
    [.Ha, .Nun, .Ya, .Ya, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Seen, .Lam, .Fa, .Ta, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Ya, .Ha]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 40 ∧ verseTotal .Arabic v0_23 = 2153 := ⟨rfl, rfl⟩

/-- 69:25 (Pym 44, 3013). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Waw, .Ta, .Ya],
    [.Kaf, .Ta, .Alif, .Ba, .Ha],
    [.Ba, .Shin, .Mim, .Alif, .Lam, .Ha],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Nun, .Ya],
    [.Lam, .Mim],
    [.Alif, .Waw, .Ta],
    [.Kaf, .Ta, .Alif, .Ba, .Ya, .Ha]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 44 ∧ verseTotal .Arabic v0_24 = 3013 := ⟨rfl, rfl⟩

/-- 69:26 (Pym 14, 408). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim],
    [.Alif, .Dal, .Ra],
    [.Mim, .Alif],
    [.Hha, .Seen, .Alif, .Ba, .Ya, .Ha]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 14 ∧ verseTotal .Arabic v0_25 = 408 := ⟨rfl, rfl⟩

/-- 69:27 (Pym 18, 1875). -/
def v0_26 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Ha, .Alif],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Lam, .Qaf, .Alif, .Dad, .Ya, .Ha]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 18 ∧ verseTotal .Arabic v0_26 = 1875 := ⟨rfl, rfl⟩

/-- 69:28 (Pym 14, 1318). -/
def v0_27 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ya],
    [.Mim, .Alif, .Lam, .Ya, .Ha]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 14 ∧ verseTotal .Arabic v0_27 = 1318 := ⟨rfl, rfl⟩

/-- 69:29 (Pym 13, 350). -/
def v0_28 : VerseOf .Arabic := [
    [.Ha, .Lam, .Kaf],
    [.Ain, .Nun, .Ya],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Ya, .Ha]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 13 ∧ verseTotal .Arabic v0_28 = 350 := ⟨rfl, rfl⟩

/-- 69:30 (Pym 9, 2432). -/
def v0_29 : VerseOf .Arabic := [
    [.Kha, .Dhal, .Waw, .Ha],
    [.Fa, .Ghain, .Lam, .Waw, .Ha]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 9 ∧ verseTotal .Arabic v0_29 = 2432 := ⟨rfl, rfl⟩

/-- 69:31 (Pym 12, 763). -/
def v0_30 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim],
    [.Sad, .Lam, .Waw, .Ha]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 12 ∧ verseTotal .Arabic v0_30 = 763 := ⟨rfl, rfl⟩

/-- 69:32 (Pym 31, 3153). -/
def v0_31 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Fa, .Ya],
    [.Seen, .Lam, .Seen, .Lam, .Ha],
    [.Dhal, .Ra, .Ain, .Ha, .Alif],
    [.Seen, .Ba, .Ain, .Waw, .Nun],
    [.Dhal, .Ra, .Alif, .Ain, .Alif],
    [.Fa, .Alif, .Seen, .Lam, .Kaf, .Waw, .Ha]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 31 ∧ verseTotal .Arabic v0_31 = 3153 := ⟨rfl, rfl⟩

/-- 69:33 (Pym 23, 1383). -/
def v0_32 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 23 ∧ verseTotal .Arabic v0_32 = 1383 := ⟨rfl, rfl⟩

/-- 69:34 (Pym 20, 1296). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Dad],
    [.Ain, .Lam, .Ya],
    [.Tta, .Ain, .Alif, .Mim],
    [.Alif, .Lam, .Mim, .Seen, .Kaf, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 20 ∧ verseTotal .Arabic v0_33 = 1296 := ⟨rfl, rfl⟩

/-- 69:35 (Pym 20, 462). -/
def v0_34 : VerseOf .Arabic := [
    [.Fa, .Lam, .Ya, .Seen],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ha, .Alif, .Ha, .Nun, .Alif],
    [.Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 20 ∧ verseTotal .Arabic v0_34 = 462 := ⟨rfl, rfl⟩

/-- 69:36 (Pym 17, 1429). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Tta, .Ain, .Alif, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ghain, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 17 ∧ verseTotal .Arabic v0_35 = 1429 := ⟨rfl, rfl⟩

/-- 69:37 (Pym 18, 836). -/
def v0_36 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Alif, .Kaf, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Kha, .Alif, .Tta, .Ya, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 18 ∧ verseTotal .Arabic v0_36 = 836 := ⟨rfl, rfl⟩

/-- 69:38 (Pym 16, 1103). -/
def v0_37 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Alif, .Qaf, .Seen, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 16 ∧ verseTotal .Arabic v0_37 = 1103 := ⟨rfl, rfl⟩

/-- 69:39 (Pym 11, 826). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 11 ∧ verseTotal .Arabic v0_38 = 826 := ⟨rfl, rfl⟩

/-- 69:40 (Pym 15, 788). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Lam, .Qaf, .Waw, .Lam],
    [.Ra, .Seen, .Waw, .Lam],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 15 ∧ verseTotal .Arabic v0_39 = 788 := ⟨rfl, rfl⟩

/-- 69:41 (Pym 26, 1531). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ha, .Waw],
    [.Ba, .Qaf, .Waw, .Lam],
    [.Shin, .Alif, .Ain, .Ra],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 26 ∧ verseTotal .Arabic v0_40 = 1531 := ⟨rfl, rfl⟩

/-- 69:42 (Pym 24, 1839). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ba, .Qaf, .Waw, .Lam],
    [.Kaf, .Alif, .Ha, .Nun],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 24 ∧ verseTotal .Arabic v0_41 = 1839 := ⟨rfl, rfl⟩

/-- 69:43 (Pym 17, 1021). -/
def v0_42 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 17 ∧ verseTotal .Arabic v0_42 = 1021 := ⟨rfl, rfl⟩

/-- 69:44 (Pym 23, 1790). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Alif, .Qaf, .Alif, .Waw, .Ya, .Lam]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 23 ∧ verseTotal .Arabic v0_43 = 1790 := ⟨rfl, rfl⟩

/-- 69:45 (Pym 16, 1620). -/
def v0_44 : VerseOf .Arabic := [
    [.Lam, .Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Nun, .Ha],
    [.Ba, .Alif, .Lam, .Ya, .Mim, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 16 ∧ verseTotal .Arabic v0_44 = 1620 := ⟨rfl, rfl⟩

/-- 69:46 (Pym 17, 1392). -/
def v0_45 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Lam, .Qaf, .Tta, .Ain, .Nun, .Alif],
    [.Mim, .Nun, .Ha],
    [.Alif, .Lam, .Waw, .Ta, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 17 ∧ verseTotal .Arabic v0_45 = 1392 := ⟨rfl, rfl⟩

/-- 69:47 (Pym 21, 578). -/
def v0_46 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal],
    [.Ain, .Nun, .Ha],
    [.Hha, .Alif, .Jim, .Zay, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 21 ∧ verseTotal .Arabic v0_46 = 578 := ⟨rfl, rfl⟩

/-- 69:48 (Pym 17, 2077). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Ta, .Dhal, .Kaf, .Ra, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 17 ∧ verseTotal .Arabic v0_47 = 2077 := ⟨rfl, rfl⟩

/-- 69:49 (Pym 21, 1301). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Nun, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 21 ∧ verseTotal .Arabic v0_48 = 1301 := ⟨rfl, rfl⟩

/-- 69:50 (Pym 20, 867). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Hha, .Seen, .Ra, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 20 ∧ verseTotal .Arabic v0_49 = 867 := ⟨rfl, rfl⟩

/-- 69:51 (Pym 13, 401). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Hha, .Qaf],
    [.Alif, .Lam, .Ya, .Qaf, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 13 ∧ verseTotal .Arabic v0_50 = 401 := ⟨rfl, rfl⟩

/-- 69:52 (Pym 17, 1526). -/
def v0_51 : VerseOf .Arabic := [
    [.Fa, .Seen, .Ba, .Hha],
    [.Ba, .Alif, .Seen, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 17 ∧ verseTotal .Arabic v0_51 = 1526 := ⟨rfl, rfl⟩
