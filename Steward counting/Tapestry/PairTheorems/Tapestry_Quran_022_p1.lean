/-!
# The Tapestry — Quran 022, part 1 of 1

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


/-- 22:1 (Pym 59, 3354). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Zay, .Lam, .Zay, .Lam, .Ha],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Shin, .Ya, .Alif],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 59 ∧ verseTotal .Arabic v0_0 = 3354 := ⟨rfl, rfl⟩

/-- 22:2 (Pym 86, 9886). -/
def v0_1 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Ra, .Waw, .Nun, .Ha, .Alif],
    [.Ta, .Dhal, .Ha, .Lam],
    [.Kaf, .Lam],
    [.Mim, .Ra, .Dad, .Ain, .Ha],
    [.Ain, .Mim, .Alif],
    [.Alif, .Ra, .Dad, .Ain, .Ta],
    [.Waw, .Ta, .Dad, .Ain],
    [.Kaf, .Lam],
    [.Dhal, .Alif, .Ta],
    [.Hha, .Mim, .Lam],
    [.Hha, .Mim, .Lam, .Ha, .Alif],
    [.Waw, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Seen, .Kaf, .Alif, .Ra, .Ya],
    [.Waw, .Mim, .Alif],
    [.Ha, .Mim],
    [.Ba, .Seen, .Kaf, .Alif, .Ra, .Ya],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 86 ∧ verseTotal .Arabic v0_1 = 9886 := ⟨rfl, rfl⟩

/-- 22:3 (Pym 44, 3046). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Jim, .Alif, .Dal, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Waw, .Ya, .Ta, .Ba, .Ain],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Tta, .Alif, .Nun],
    [.Mim, .Ra, .Ya, .Dal]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 44 ∧ verseTotal .Arabic v0_2 = 3046 := ⟨rfl, rfl⟩

/-- 22:4 (Pym 44, 3331). -/
def v0_3 : VerseOf .Arabic := [
    [.Kaf, .Ta, .Ba],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ta, .Waw, .Lam, .Alif, .Ha],
    [.Fa, .Alif, .Nun, .Ha],
    [.Ya, .Dad, .Lam, .Ha],
    [.Waw, .Ya, .Ha, .Dal, .Ya, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Ain, .Ya, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 44 ∧ verseTotal .Arabic v0_3 = 3331 := ⟨rfl, rfl⟩

/-- 22:5 (Pym 262, 24428) — word-decomposed (long verse). -/
def v0_4_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_4_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_4_w2 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Alif, .Seen]
def v0_4_w3 : WordOf .Arabic := [.Alif, .Nun]
def v0_4_w4 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_4_w5 : WordOf .Arabic := [.Fa, .Ya]
def v0_4_w6 : WordOf .Arabic := [.Ra, .Ya, .Ba]
def v0_4_w7 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w8 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Ain, .Tha]
def v0_4_w9 : WordOf .Arabic := [.Fa, .Alif, .Nun, .Alif]
def v0_4_w10 : WordOf .Arabic := [.Kha, .Lam, .Qaf, .Nun, .Alif, .Kaf, .Mim]
def v0_4_w11 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w12 : WordOf .Arabic := [.Ta, .Ra, .Alif, .Ba]
def v0_4_w13 : WordOf .Arabic := [.Tha, .Mim]
def v0_4_w14 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w15 : WordOf .Arabic := [.Nun, .Tta, .Fa, .Ha]
def v0_4_w16 : WordOf .Arabic := [.Tha, .Mim]
def v0_4_w17 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w18 : WordOf .Arabic := [.Ain, .Lam, .Qaf, .Ha]
def v0_4_w19 : WordOf .Arabic := [.Tha, .Mim]
def v0_4_w20 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w21 : WordOf .Arabic := [.Mim, .Dad, .Ghain, .Ha]
def v0_4_w22 : WordOf .Arabic := [.Mim, .Kha, .Lam, .Qaf, .Ha]
def v0_4_w23 : WordOf .Arabic := [.Waw, .Ghain, .Ya, .Ra]
def v0_4_w24 : WordOf .Arabic := [.Mim, .Kha, .Lam, .Qaf, .Ha]
def v0_4_w25 : WordOf .Arabic := [.Lam, .Nun, .Ba, .Ya, .Nun]
def v0_4_w26 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_4_w27 : WordOf .Arabic := [.Waw, .Nun, .Qaf, .Ra]
def v0_4_w28 : WordOf .Arabic := [.Fa, .Ya]
def v0_4_w29 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ra, .Hha, .Alif, .Mim]
def v0_4_w30 : WordOf .Arabic := [.Mim, .Alif]
def v0_4_w31 : WordOf .Arabic := [.Nun, .Shin, .Alif, .Alif]
def v0_4_w32 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_4_w33 : WordOf .Arabic := [.Alif, .Jim, .Lam]
def v0_4_w34 : WordOf .Arabic := [.Mim, .Seen, .Mim, .Ya]
def v0_4_w35 : WordOf .Arabic := [.Tha, .Mim]
def v0_4_w36 : WordOf .Arabic := [.Nun, .Kha, .Ra, .Jim, .Kaf, .Mim]
def v0_4_w37 : WordOf .Arabic := [.Tta, .Fa, .Lam, .Alif]
def v0_4_w38 : WordOf .Arabic := [.Tha, .Mim]
def v0_4_w39 : WordOf .Arabic := [.Lam, .Ta, .Ba, .Lam, .Ghain, .Waw, .Alif]
def v0_4_w40 : WordOf .Arabic := [.Alif, .Shin, .Dal, .Kaf, .Mim]
def v0_4_w41 : WordOf .Arabic := [.Waw, .Mim, .Nun, .Kaf, .Mim]
def v0_4_w42 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w43 : WordOf .Arabic := [.Ya, .Ta, .Waw, .Fa, .Ya]
def v0_4_w44 : WordOf .Arabic := [.Waw, .Mim, .Nun, .Kaf, .Mim]
def v0_4_w45 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w46 : WordOf .Arabic := [.Ya, .Ra, .Dal]
def v0_4_w47 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_4_w48 : WordOf .Arabic := [.Alif, .Ra, .Dhal, .Lam]
def v0_4_w49 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Mim, .Ra]
def v0_4_w50 : WordOf .Arabic := [.Lam, .Kaf, .Ya, .Lam, .Alif]
def v0_4_w51 : WordOf .Arabic := [.Ya, .Ain, .Lam, .Mim]
def v0_4_w52 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w53 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_4_w54 : WordOf .Arabic := [.Ain, .Lam, .Mim]
def v0_4_w55 : WordOf .Arabic := [.Shin, .Ya, .Ya, .Alif]
def v0_4_w56 : WordOf .Arabic := [.Waw, .Ta, .Ra, .Ya]
def v0_4_w57 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ra, .Dad]
def v0_4_w58 : WordOf .Arabic := [.Ha, .Alif, .Mim, .Dal, .Ha]
def v0_4_w59 : WordOf .Arabic := [.Fa, .Alif, .Dhal, .Alif]
def v0_4_w60 : WordOf .Arabic := [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif]
def v0_4_w61 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Alif]
def v0_4_w62 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Alif, .Alif]
def v0_4_w63 : WordOf .Arabic := [.Alif, .Ha, .Ta, .Zay, .Ta]
def v0_4_w64 : WordOf .Arabic := [.Waw, .Ra, .Ba, .Ta]
def v0_4_w65 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Ba, .Ta, .Ta]
def v0_4_w66 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w67 : WordOf .Arabic := [.Kaf, .Lam]
def v0_4_w68 : WordOf .Arabic := [.Zay, .Waw, .Jim]
def v0_4_w69 : WordOf .Arabic := [.Ba, .Ha, .Ya, .Jim]
def v0_4 : VerseOf .Arabic := [v0_4_w0, v0_4_w1, v0_4_w2, v0_4_w3, v0_4_w4, v0_4_w5, v0_4_w6, v0_4_w7, v0_4_w8, v0_4_w9, v0_4_w10, v0_4_w11, v0_4_w12, v0_4_w13, v0_4_w14, v0_4_w15, v0_4_w16, v0_4_w17, v0_4_w18, v0_4_w19, v0_4_w20, v0_4_w21, v0_4_w22, v0_4_w23, v0_4_w24, v0_4_w25, v0_4_w26, v0_4_w27, v0_4_w28, v0_4_w29, v0_4_w30, v0_4_w31, v0_4_w32, v0_4_w33, v0_4_w34, v0_4_w35, v0_4_w36, v0_4_w37, v0_4_w38, v0_4_w39, v0_4_w40, v0_4_w41, v0_4_w42, v0_4_w43, v0_4_w44, v0_4_w45, v0_4_w46, v0_4_w47, v0_4_w48, v0_4_w49, v0_4_w50, v0_4_w51, v0_4_w52, v0_4_w53, v0_4_w54, v0_4_w55, v0_4_w56, v0_4_w57, v0_4_w58, v0_4_w59, v0_4_w60, v0_4_w61, v0_4_w62, v0_4_w63, v0_4_w64, v0_4_w65, v0_4_w66, v0_4_w67, v0_4_w68, v0_4_w69]
theorem v0_4_pair : verseCount .Arabic v0_4 = 262 ∧ verseTotal .Arabic v0_4 = 24428 := ⟨rfl, rfl⟩

/-- 22:6 (Pym 46, 2453). -/
def v0_5 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun, .Ha],
    [.Ya, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Waw, .Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 46 ∧ verseTotal .Arabic v0_5 = 2453 := ⟨rfl, rfl⟩

/-- 22:7 (Pym 43, 2203). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Ta, .Ya, .Ha],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Ain, .Tha],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Ba, .Waw, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 43 ∧ verseTotal .Arabic v0_6 = 2203 := ⟨rfl, rfl⟩

/-- 22:8 (Pym 45, 2700). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Jim, .Alif, .Dal, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Dal, .Ya],
    [.Waw, .Lam, .Alif],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun, .Ya, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 45 ∧ verseTotal .Arabic v0_7 = 2700 := ⟨rfl, rfl⟩

/-- 22:9 (Pym 61, 4957). -/
def v0_8 : VerseOf .Arabic := [
    [.Tha, .Alif, .Nun, .Ya],
    [.Ain, .Tta, .Fa, .Ha],
    [.Lam, .Ya, .Dad, .Lam],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Kha, .Zay, .Ya],
    [.Waw, .Nun, .Dhal, .Ya, .Qaf, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Hha, .Ra, .Ya, .Qaf]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 61 ∧ verseTotal .Arabic v0_8 = 4957 := ⟨rfl, rfl⟩

/-- 22:10 (Pym 35, 2714). -/
def v0_9 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Ya, .Dal, .Alif, .Kaf],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Seen],
    [.Ba, .Zah, .Lam, .Alif, .Mim],
    [.Lam, .Lam, .Ain, .Ba, .Ya, .Dal]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 35 ∧ verseTotal .Arabic v0_9 = 2714 := ⟨rfl, rfl⟩

/-- 22:11 (Pym 101, 7064). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Hha, .Ra, .Fa],
    [.Fa, .Alif, .Nun],
    [.Alif, .Sad, .Alif, .Ba, .Ha],
    [.Kha, .Ya, .Ra],
    [.Alif, .Tta, .Mim, .Alif, .Nun],
    [.Ba, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Sad, .Alif, .Ba, .Ta, .Ha],
    [.Fa, .Ta, .Nun, .Ha],
    [.Alif, .Nun, .Qaf, .Lam, .Ba],
    [.Ain, .Lam, .Ya],
    [.Waw, .Jim, .Ha, .Ha],
    [.Kha, .Seen, .Ra],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Kha, .Seen, .Ra, .Alif, .Nun],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 101 ∧ verseTotal .Arabic v0_10 = 7064 := ⟨rfl, rfl⟩

/-- 22:12 (Pym 48, 3456). -/
def v0_11 : VerseOf .Arabic := [
    [.Ya, .Dal, .Ain, .Waw],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Dad, .Ra, .Ha],
    [.Waw, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Dad, .Lam, .Alif, .Lam],
    [.Alif, .Lam, .Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 48 ∧ verseTotal .Arabic v0_11 = 3456 := ⟨rfl, rfl⟩

/-- 22:13 (Pym 41, 2751). -/
def v0_12 : VerseOf .Arabic := [
    [.Ya, .Dal, .Ain, .Waw],
    [.Lam, .Mim, .Nun],
    [.Dad, .Ra, .Ha],
    [.Alif, .Qaf, .Ra, .Ba],
    [.Mim, .Nun],
    [.Nun, .Fa, .Ain, .Ha],
    [.Lam, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Waw, .Lam, .Ya],
    [.Waw, .Lam, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Ain, .Shin, .Ya, .Ra]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 41 ∧ verseTotal .Arabic v0_12 = 2751 := ⟨rfl, rfl⟩

/-- 22:14 (Pym 72, 5195). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Fa, .Ain, .Lam],
    [.Mim, .Alif],
    [.Ya, .Ra, .Ya, .Dal]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 72 ∧ verseTotal .Arabic v0_13 = 5195 := ⟨rfl, rfl⟩

/-- 22:15 (Pym 85, 7941). -/
def v0_14 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Zah, .Nun],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Ya, .Nun, .Sad, .Ra, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Fa, .Lam, .Ya, .Mim, .Dal, .Dal],
    [.Ba, .Seen, .Ba, .Ba],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Tha, .Mim],
    [.Lam, .Ya, .Qaf, .Tta, .Ain],
    [.Fa, .Lam, .Ya, .Nun, .Zah, .Ra],
    [.Ha, .Lam],
    [.Ya, .Dhal, .Ha, .Ba, .Nun],
    [.Kaf, .Ya, .Dal, .Ha],
    [.Mim, .Alif],
    [.Ya, .Ghain, .Ya, .Zah]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 85 ∧ verseTotal .Arabic v0_14 = 7941 := ⟨rfl, rfl⟩

/-- 22:16 (Pym 38, 2261). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Ra, .Ya, .Dal]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 38 ∧ verseTotal .Arabic v0_15 = 2261 := ⟨rfl, rfl⟩

/-- 22:17 (Pym 102, 5397). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Dal, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Ba, .Ya, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Jim, .Waw, .Seen],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Fa, .Sad, .Lam],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 102 ∧ verseTotal .Arabic v0_16 = 5397 := ⟨rfl, rfl⟩

/-- 22:18 (Pym 144, 8614). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Jim, .Dal],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Waw, .Alif, .Lam, .Nun, .Jim, .Waw, .Mim],
    [.Waw, .Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Shin, .Jim, .Ra],
    [.Waw, .Alif, .Lam, .Dal, .Waw, .Alif, .Ba],
    [.Waw, .Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Kaf, .Tha, .Ya, .Ra],
    [.Hha, .Qaf],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ha, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Mim, .Kaf, .Ra, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Fa, .Ain, .Lam],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 144 ∧ verseTotal .Arabic v0_17 = 8614 := ⟨rfl, rfl⟩

/-- 22:19 (Pym 69, 6517). -/
def v0_18 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif, .Nun],
    [.Kha, .Sad, .Mim, .Alif, .Nun],
    [.Alif, .Kha, .Ta, .Sad, .Mim, .Waw, .Alif],
    [.Fa, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Qaf, .Tta, .Ain, .Ta],
    [.Lam, .Ha, .Mim],
    [.Tha, .Ya, .Alif, .Ba],
    [.Mim, .Nun],
    [.Nun, .Alif, .Ra],
    [.Ya, .Sad, .Ba],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf],
    [.Ra, .Alif, .Waw, .Seen, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 69 ∧ verseTotal .Arabic v0_18 = 6517 := ⟨rfl, rfl⟩

/-- 22:20 (Pym 23, 635). -/
def v0_19 : VerseOf .Arabic := [
    [.Ya, .Sad, .Ha, .Ra],
    [.Ba, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Ba, .Tta, .Waw, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Jim, .Lam, .Waw, .Dal]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 23 ∧ verseTotal .Arabic v0_19 = 635 := ⟨rfl, rfl⟩

/-- 22:21 (Pym 15, 448). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha, .Mim],
    [.Mim, .Qaf, .Alif, .Mim, .Ain],
    [.Mim, .Nun],
    [.Hha, .Dal, .Ya, .Dal]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 15 ∧ verseTotal .Arabic v0_20 = 448 := ⟨rfl, rfl⟩

/-- 22:22 (Pym 52, 4530). -/
def v0_21 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Mim, .Alif],
    [.Alif, .Ra, .Alif, .Dal, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ghain, .Mim],
    [.Alif, .Ain, .Ya, .Dal, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Hha, .Ra, .Ya, .Qaf]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 52 ∧ verseTotal .Arabic v0_21 = 4530 := ⟨rfl, rfl⟩

/-- 22:23 (Pym 98, 6715). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Ya, .Hha, .Lam, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Seen, .Alif, .Waw, .Ra],
    [.Mim, .Nun],
    [.Dhal, .Ha, .Ba],
    [.Waw, .Lam, .Waw, .Lam, .Waw, .Alif],
    [.Waw, .Lam, .Ba, .Alif, .Seen, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Hha, .Ra, .Ya, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 98 ∧ verseTotal .Arabic v0_22 = 6715 := ⟨rfl, rfl⟩

/-- 22:24 (Pym 38, 828). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Ha, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Tta, .Ya, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Waw, .Ha, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 38 ∧ verseTotal .Arabic v0_23 = 828 := ⟨rfl, rfl⟩

/-- 22:25 (Pym 108, 6729). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Ya, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Ain, .Alif, .Kaf, .Fa],
    [.Fa, .Ya, .Ha],
    [.Waw, .Alif, .Lam, .Ba, .Alif, .Dal],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ra, .Dal],
    [.Fa, .Ya, .Ha],
    [.Ba, .Alif, .Lam, .Hha, .Alif, .Dal],
    [.Ba, .Zah, .Lam, .Mim],
    [.Nun, .Dhal, .Qaf, .Ha],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 108 ∧ verseTotal .Arabic v0_24 = 6729 := ⟨rfl, rfl⟩

/-- 22:26 (Pym 76, 4486). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ba, .Waw, .Alif, .Nun, .Alif],
    [.Lam, .Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Alif, .Nun],
    [.Lam, .Alif],
    [.Ta, .Shin, .Ra, .Kaf],
    [.Ba, .Ya],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Tta, .Ha, .Ra],
    [.Ba, .Ya, .Ta, .Ya],
    [.Lam, .Lam, .Tta, .Alif, .Ya, .Fa, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Qaf, .Alif, .Ya, .Mim, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Ra, .Kaf, .Ain],
    [.Alif, .Lam, .Seen, .Jim, .Waw, .Dal]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 76 ∧ verseTotal .Arabic v0_25 = 4486 := ⟨rfl, rfl⟩

/-- 22:27 (Pym 51, 3826). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Hha, .Jim],
    [.Ya, .Alif, .Ta, .Waw, .Kaf],
    [.Ra, .Jim, .Alif, .Lam, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Dad, .Alif, .Mim, .Ra],
    [.Ya, .Alif, .Ta, .Ya, .Nun],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Fa, .Jim],
    [.Ain, .Mim, .Ya, .Qaf]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 51 ∧ verseTotal .Arabic v0_26 = 3826 := ⟨rfl, rfl⟩

/-- 22:28 (Pym 94, 4250). -/
def v0_27 : VerseOf .Arabic := [
    [.Lam, .Ya, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Mim, .Nun, .Alif, .Fa, .Ain],
    [.Lam, .Ha, .Mim],
    [.Waw, .Ya, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Mim],
    [.Mim, .Ain, .Lam, .Waw, .Mim, .Alif, .Ta],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ha, .Ya, .Mim, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Fa, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Alif, .Tta, .Ain, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Ba, .Alif, .Ya, .Seen],
    [.Alif, .Lam, .Fa, .Qaf, .Ya, .Ra]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 94 ∧ verseTotal .Arabic v0_27 = 4250 := ⟨rfl, rfl⟩

/-- 22:29 (Pym 46, 4856). -/
def v0_28 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Lam, .Ya, .Qaf, .Dad, .Waw, .Alif],
    [.Ta, .Fa, .Tha, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Waw, .Fa, .Waw, .Alif],
    [.Nun, .Dhal, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Tta, .Waw, .Fa, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Ta],
    [.Alif, .Lam, .Ain, .Ta, .Ya, .Qaf]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 46 ∧ verseTotal .Arabic v0_28 = 4856 := ⟨rfl, rfl⟩

/-- 22:30 (Pym 100, 7634). -/
def v0_29 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Zah, .Mim],
    [.Hha, .Ra, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Lam, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha],
    [.Waw, .Alif, .Hha, .Lam, .Ta],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ya, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Alif, .Jim, .Ta, .Nun, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Jim, .Seen],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Waw, .Tha, .Alif, .Nun],
    [.Waw, .Alif, .Jim, .Ta, .Nun, .Ba, .Waw, .Alif],
    [.Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Zay, .Waw, .Ra]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 100 ∧ verseTotal .Arabic v0_29 = 7634 := ⟨rfl, rfl⟩

/-- 22:31 (Pym 81, 6438). -/
def v0_30 : VerseOf .Arabic := [
    [.Hha, .Nun, .Fa, .Alif, .Alif],
    [.Lam, .Lam, .Ha],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Ba, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Shin, .Ra, .Kaf],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Fa, .Kaf, .Alif, .Nun, .Mim, .Alif],
    [.Kha, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Ta, .Kha, .Tta, .Fa, .Ha],
    [.Alif, .Lam, .Tta, .Ya, .Ra],
    [.Alif, .Waw],
    [.Ta, .Ha, .Waw, .Ya],
    [.Ba, .Ha],
    [.Alif, .Lam, .Ra, .Ya, .Hha],
    [.Fa, .Ya],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Seen, .Hha, .Ya, .Qaf]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 81 ∧ verseTotal .Arabic v0_30 = 6438 := ⟨rfl, rfl⟩

/-- 22:32 (Pym 36, 3425). -/
def v0_31 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Zah, .Mim],
    [.Shin, .Ain, .Alif, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ta, .Qaf, .Waw, .Ya],
    [.Alif, .Lam, .Qaf, .Lam, .Waw, .Ba]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 36 ∧ verseTotal .Arabic v0_31 = 3425 := ⟨rfl, rfl⟩

/-- 22:33 (Pym 43, 2371). -/
def v0_32 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun, .Alif, .Fa, .Ain],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Tha, .Mim],
    [.Mim, .Hha, .Lam, .Ha, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Alif, .Lam, .Ain, .Ta, .Ya, .Qaf]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 43 ∧ verseTotal .Arabic v0_32 = 2371 := ⟨rfl, rfl⟩

/-- 22:34 (Pym 89, 4564). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Nun, .Seen, .Kaf, .Alif],
    [.Lam, .Ya, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ha, .Ya, .Mim, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Fa, .Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Fa, .Lam, .Ha],
    [.Alif, .Seen, .Lam, .Mim, .Waw, .Alif],
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Kha, .Ba, .Ta, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 89 ∧ verseTotal .Arabic v0_33 = 4564 := ⟨rfl, rfl⟩

/-- 22:35 (Pym 76, 4961). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Jim, .Lam, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Mim, .Qaf, .Ya, .Mim, .Ya],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 76 ∧ verseTotal .Arabic v0_34 = 4961 := ⟨rfl, rfl⟩

/-- 22:36 (Pym 128, 9112). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ba, .Dal, .Nun],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ain, .Alif, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Ya, .Ra],
    [.Fa, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Sad, .Waw, .Alif, .Fa],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Waw, .Jim, .Ba, .Ta],
    [.Jim, .Nun, .Waw, .Ba, .Ha, .Alif],
    [.Fa, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Alif, .Tta, .Ain, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Qaf, .Alif, .Nun, .Ain],
    [.Waw, .Alif, .Lam, .Mim, .Ain, .Ta, .Ra],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Seen, .Kha, .Ra, .Nun, .Alif, .Ha, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 128 ∧ verseTotal .Arabic v0_35 = 9112 := ⟨rfl, rfl⟩

/-- 22:37 (Pym 89, 4749). -/
def v0_36 : VerseOf .Arabic := [
    [.Lam, .Nun],
    [.Ya, .Nun, .Alif, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Hha, .Waw, .Mim, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Dal, .Mim, .Alif, .Waw, .Ha, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ya, .Nun, .Alif, .Lam, .Ha],
    [.Alif, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Seen, .Kha, .Ra, .Ha, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ha, .Dal, .Alif, .Kaf, .Mim],
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 89 ∧ verseTotal .Arabic v0_36 = 4749 := ⟨rfl, rfl⟩

/-- 22:38 (Pym 44, 2472). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dal, .Alif, .Fa, .Ain],
    [.Ain, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Kaf, .Lam],
    [.Kha, .Waw, .Alif, .Nun],
    [.Kaf, .Fa, .Waw, .Ra]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 44 ∧ verseTotal .Arabic v0_37 = 2472 := ⟨rfl, rfl⟩

/-- 22:39 (Pym 45, 4205). -/
def v0_38 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Nun, .Sad, .Ra, .Ha, .Mim],
    [.Lam, .Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 45 ∧ verseTotal .Arabic v0_38 = 4205 := ⟨rfl, rfl⟩

/-- 22:40 (Pym 148, 10702). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Ha, .Mim],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Qaf],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Dal, .Fa, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ba, .Ba, .Ain, .Dad],
    [.Lam, .Ha, .Dal, .Mim, .Ta],
    [.Sad, .Waw, .Alif, .Mim, .Ain],
    [.Waw, .Ba, .Ya, .Ain],
    [.Waw, .Sad, .Lam, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Seen, .Alif, .Jim, .Dal],
    [.Ya, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Lam, .Ya, .Nun, .Sad, .Ra, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ya, .Nun, .Sad, .Ra, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Qaf, .Waw, .Ya],
    [.Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 148 ∧ verseTotal .Arabic v0_39 = 10702 := ⟨rfl, rfl⟩

/-- 22:41 (Pym 85, 4643). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Nun],
    [.Mim, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Alif, .Mim, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Nun, .Ha, .Waw, .Alif],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Lam, .Lam, .Ha],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 85 ∧ verseTotal .Arabic v0_40 = 4643 := ⟨rfl, rfl⟩

/-- 22:42 (Pym 36, 3145). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Kaf],
    [.Fa, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Waw, .Ain, .Alif, .Dal],
    [.Waw, .Tha, .Mim, .Waw, .Dal]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 36 ∧ verseTotal .Arabic v0_41 = 3145 := ⟨rfl, rfl⟩

/-- 22:43 (Pym 18, 608). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Waw, .Mim],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Qaf, .Waw, .Mim],
    [.Lam, .Waw, .Tta]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 18 ∧ verseTotal .Arabic v0_42 = 608 := ⟨rfl, rfl⟩

/-- 22:44 (Pym 51, 4865). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Mim, .Dal, .Ya, .Nun],
    [.Waw, .Kaf, .Dhal, .Ba],
    [.Mim, .Waw, .Seen, .Ya],
    [.Fa, .Alif, .Mim, .Lam, .Ya, .Ta],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Tha, .Mim],
    [.Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Fa, .Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Nun, .Kaf, .Ya, .Ra]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 51 ∧ verseTotal .Arabic v0_43 = 4865 := ⟨rfl, rfl⟩

/-- 22:45 (Pym 61, 4207). -/
def v0_44 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Alif, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Alif],
    [.Waw, .Ha, .Ya],
    [.Zah, .Alif, .Lam, .Mim, .Ha],
    [.Fa, .Ha, .Ya],
    [.Kha, .Alif, .Waw, .Ya, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ain, .Ra, .Waw, .Shin, .Ha, .Alif],
    [.Waw, .Ba, .Ya, .Ra],
    [.Mim, .Ain, .Tta, .Lam, .Ha],
    [.Waw, .Qaf, .Sad, .Ra],
    [.Mim, .Shin, .Ya, .Dal]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 61 ∧ verseTotal .Arabic v0_44 = 4207 := ⟨rfl, rfl⟩

/-- 22:46 (Pym 97, 6276). -/
def v0_45 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Alif, .Waw],
    [.Alif, .Dhal, .Alif, .Nun],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Fa, .Alif, .Nun, .Ha, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Mim, .Ya],
    [.Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ta, .Ain, .Mim, .Ya],
    [.Alif, .Lam, .Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Ta, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 97 ∧ verseTotal .Arabic v0_45 = 6276 := ⟨rfl, rfl⟩

/-- 22:47 (Pym 60, 3735). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun, .Kaf],
    [.Ba, .Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Lam, .Nun],
    [.Ya, .Kha, .Lam, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Dal, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ya, .Waw, .Mim, .Alif],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Kaf, .Alif, .Lam, .Fa],
    [.Seen, .Nun, .Ha],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 60 ∧ verseTotal .Arabic v0_46 = 3735 := ⟨rfl, rfl⟩

/-- 22:48 (Pym 45, 4671). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Mim, .Lam, .Ya, .Ta],
    [.Lam, .Ha, .Alif],
    [.Waw, .Ha, .Ya],
    [.Zah, .Alif, .Lam, .Mim, .Ha],
    [.Tha, .Mim],
    [.Alif, .Kha, .Dhal, .Ta, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 45 ∧ verseTotal .Arabic v0_47 = 4671 := ⟨rfl, rfl⟩

/-- 22:49 (Pym 31, 1596). -/
def v0_48 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 31 ∧ verseTotal .Arabic v0_48 = 1596 := ⟨rfl, rfl⟩

/-- 22:50 (Pym 41, 3666). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Ra, .Zay, .Qaf],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 41 ∧ verseTotal .Arabic v0_49 = 3666 := ⟨rfl, rfl⟩

/-- 22:51 (Pym 41, 1929). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Seen, .Ain, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Mim, .Ain, .Alif, .Jim, .Zay, .Ya, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 41 ∧ verseTotal .Arabic v0_50 = 1929 := ⟨rfl, rfl⟩

/-- 22:52 (Pym 106, 6347). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Waw, .Lam, .Alif],
    [.Nun, .Ba, .Ya],
    [.Alif, .Lam, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Mim, .Nun, .Ya],
    [.Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Mim, .Nun, .Ya, .Ta, .Ha],
    [.Fa, .Ya, .Nun, .Seen, .Kha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ya, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Tha, .Mim],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 106 ∧ verseTotal .Arabic v0_51 = 6347 := ⟨rfl, rfl⟩

/-- 22:53 (Pym 74, 5625). -/
def v0_52 : VerseOf .Arabic := [
    [.Lam, .Ya, .Jim, .Ain, .Lam],
    [.Mim, .Alif],
    [.Ya, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Fa, .Ta, .Nun, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Qaf, .Alif, .Seen, .Ya, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Lam, .Fa, .Ya],
    [.Shin, .Qaf, .Alif, .Qaf],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 74 ∧ verseTotal .Arabic v0_52 = 5625 := ⟨rfl, rfl⟩

/-- 22:54 (Pym 89, 6012). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Fa, .Ta, .Kha, .Ba, .Ta],
    [.Lam, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Alif, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 89 ∧ verseTotal .Arabic v0_53 = 6012 := ⟨rfl, rfl⟩

/-- 22:55 (Pym 64, 5993). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Mim, .Ra, .Ya, .Ha],
    [.Mim, .Nun, .Ha],
    [.Hha, .Ta, .Ya],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Alif, .Waw],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Ain, .Qaf, .Ya, .Mim]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 64 ∧ verseTotal .Arabic v0_54 = 5993 := ⟨rfl, rfl⟩

/-- 22:56 (Pym 59, 3565). -/
def v0_55 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Ha],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 59 ∧ verseTotal .Arabic v0_55 = 3565 := ⟨rfl, rfl⟩

/-- 22:57 (Pym 41, 3404). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 41 ∧ verseTotal .Arabic v0_56 = 3404 := ⟨rfl, rfl⟩

/-- 22:58 (Pym 77, 5111). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Waw],
    [.Mim, .Alif, .Ta, .Waw, .Alif],
    [.Lam, .Ya, .Ra, .Zay, .Qaf, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Ra, .Alif, .Zay, .Qaf, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 77 ∧ verseTotal .Arabic v0_57 = 5111 := ⟨rfl, rfl⟩

/-- 22:59 (Pym 35, 2906). -/
def v0_58 : VerseOf .Arabic := [
    [.Lam, .Ya, .Dal, .Kha, .Lam, .Nun, .Ha, .Mim],
    [.Mim, .Dal, .Kha, .Lam, .Alif],
    [.Ya, .Ra, .Dad, .Waw, .Nun, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Ya, .Mim],
    [.Hha, .Lam, .Ya, .Mim]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 35 ∧ verseTotal .Arabic v0_58 = 2906 := ⟨rfl, rfl⟩

/-- 22:60 (Pym 56, 5574). -/
def v0_59 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Mim, .Nun],
    [.Ain, .Alif, .Qaf, .Ba],
    [.Ba, .Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Ain, .Waw, .Qaf, .Ba],
    [.Ba, .Ha],
    [.Tha, .Mim],
    [.Ba, .Ghain, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Lam, .Ya, .Nun, .Sad, .Ra, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Fa, .Waw],
    [.Ghain, .Fa, .Waw, .Ra]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 56 ∧ verseTotal .Arabic v0_59 = 5574 := ⟨rfl, rfl⟩

/-- 22:61 (Pym 60, 2534). -/
def v0_60 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Lam, .Jim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Ya, .Waw, .Lam, .Jim],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 60 ∧ verseTotal .Arabic v0_60 = 2534 := ⟨rfl, rfl⟩

/-- 22:62 (Pym 60, 2034). -/
def v0_61 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun],
    [.Mim, .Alif],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 60 ∧ verseTotal .Arabic v0_61 = 2034 := ⟨rfl, rfl⟩

/-- 22:63 (Pym 55, 5456). -/
def v0_62 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Ta, .Sad, .Ba, .Hha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Kha, .Dad, .Ra, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Tta, .Ya, .Fa],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 55 ∧ verseTotal .Arabic v0_62 = 5456 := ⟨rfl, rfl⟩

/-- 22:64 (Pym 45, 3222). -/
def v0_63 : VerseOf .Arabic := [
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Nun, .Ya],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 45 ∧ verseTotal .Arabic v0_63 = 3222 := ⟨rfl, rfl⟩

/-- 22:65 (Pym 101, 7918). -/
def v0_64 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Kha, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Ta, .Jim, .Ra, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Waw, .Ya, .Mim, .Seen, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Ain],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ra, .Alif, .Waw, .Fa],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 101 ∧ verseTotal .Arabic v0_64 = 7918 := ⟨rfl, rfl⟩

/-- 22:66 (Pym 43, 3116). -/
def v0_65 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Hha, .Ya, .Alif, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Mim, .Ya, .Ta, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Hha, .Ya, .Ya, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Lam, .Kaf, .Fa, .Waw, .Ra]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 43 ∧ verseTotal .Arabic v0_65 = 3116 := ⟨rfl, rfl⟩

/-- 22:67 (Pym 67, 2543). -/
def v0_66 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Nun, .Seen, .Kaf, .Alif],
    [.Ha, .Mim],
    [.Nun, .Alif, .Seen, .Kaf, .Waw, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ya, .Nun, .Alif, .Zay, .Ain, .Nun, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Waw, .Alif, .Dal, .Ain],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Ain, .Lam, .Ya],
    [.Ha, .Dal, .Ya],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 67 ∧ verseTotal .Arabic v0_66 = 2543 := ⟨rfl, rfl⟩

/-- 22:68 (Pym 29, 1177). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Jim, .Alif, .Dal, .Lam, .Waw, .Kaf],
    [.Fa, .Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 29 ∧ verseTotal .Arabic v0_67 = 1177 := ⟨rfl, rfl⟩

/-- 22:69 (Pym 41, 2811). -/
def v0_68 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Ya, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Ya, .Ha],
    [.Ta, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 41 ∧ verseTotal .Arabic v0_68 = 2811 := ⟨rfl, rfl⟩

/-- 22:70 (Pym 60, 4751). -/
def v0_69 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ya, .Ra]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 60 ∧ verseTotal .Arabic v0_69 = 4751 := ⟨rfl, rfl⟩

/-- 22:71 (Pym 63, 2677). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Nun, .Zay, .Lam],
    [.Ba, .Ha],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha, .Mim],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Waw, .Mim, .Alif],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Mim, .Nun],
    [.Nun, .Sad, .Ya, .Ra]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 63 ∧ verseTotal .Arabic v0_70 = 2677 := ⟨rfl, rfl⟩

/-- 22:72 (Pym 136, 10758). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Ta, .Ain, .Ra, .Fa],
    [.Fa, .Ya],
    [.Waw, .Jim, .Waw, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Ya, .Kaf, .Alif, .Dal, .Waw, .Nun],
    [.Ya, .Seen, .Tta, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Fa, .Alif, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Shin, .Ra],
    [.Mim, .Nun],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Ain, .Dal, .Ha, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 136 ∧ verseTotal .Arabic v0_71 = 10758 := ⟨rfl, rfl⟩

/-- 22:73 (Pym 122, 10019). -/
def v0_72 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Dad, .Ra, .Ba],
    [.Mim, .Tha, .Lam],
    [.Fa, .Alif, .Seen, .Ta, .Mim, .Ain, .Waw, .Alif],
    [.Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Nun],
    [.Ya, .Kha, .Lam, .Qaf, .Waw, .Alif],
    [.Dhal, .Ba, .Alif, .Ba, .Alif],
    [.Waw, .Lam, .Waw],
    [.Alif, .Jim, .Ta, .Mim, .Ain, .Waw, .Alif],
    [.Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ya, .Seen, .Lam, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ba, .Alif, .Ba],
    [.Shin, .Ya, .Ya, .Alif],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Nun, .Qaf, .Dhal, .Waw, .Ha],
    [.Mim, .Nun, .Ha],
    [.Dad, .Ain, .Fa],
    [.Alif, .Lam, .Tta, .Alif, .Lam, .Ba],
    [.Waw, .Alif, .Lam, .Mim, .Tta, .Lam, .Waw, .Ba]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 122 ∧ verseTotal .Arabic v0_72 = 10019 := ⟨rfl, rfl⟩

/-- 22:74 (Pym 31, 1192). -/
def v0_73 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Qaf, .Dal, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Qaf, .Dal, .Ra, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Qaf, .Waw, .Ya],
    [.Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 31 ∧ verseTotal .Arabic v0_73 = 1192 := ⟨rfl, rfl⟩

/-- 22:75 (Pym 45, 1620). -/
def v0_74 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Sad, .Tta, .Fa, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ra, .Seen, .Lam, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 45 ∧ verseTotal .Arabic v0_74 = 1620 := ⟨rfl, rfl⟩

/-- 22:76 (Pym 41, 2189). -/
def v0_75 : VerseOf .Arabic := [
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 41 ∧ verseTotal .Arabic v0_75 = 2189 := ⟨rfl, rfl⟩

/-- 22:77 (Pym 63, 3447). -/
def v0_76 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ra, .Kaf, .Ain, .Waw, .Alif],
    [.Waw, .Alif, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Waw, .Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Kha, .Ya, .Ra],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 63 ∧ verseTotal .Arabic v0_76 = 3447 := ⟨rfl, rfl⟩

/-- 22:78 (Pym 199, 8048). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Jim, .Ha, .Alif, .Dal, .Ha],
    [.Ha, .Waw],
    [.Alif, .Jim, .Ta, .Ba, .Alif, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Hha, .Ra, .Jim],
    [.Mim, .Lam, .Ha],
    [.Alif, .Ba, .Ya, .Kaf, .Mim],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ha, .Waw],
    [.Seen, .Mim, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Fa, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Ya, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Alif, .Ain, .Ta, .Sad, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Mim, .Waw, .Lam, .Alif, .Kaf, .Mim],
    [.Fa, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Lam, .Ya],
    [.Waw, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Nun, .Sad, .Ya, .Ra]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 199 ∧ verseTotal .Arabic v0_77 = 8048 := ⟨rfl, rfl⟩
