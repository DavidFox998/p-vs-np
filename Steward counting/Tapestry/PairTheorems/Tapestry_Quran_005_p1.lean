/-!
# The Tapestry — Quran 005, part 1 of 1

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


/-- 5:1 (Pym 116, 6125). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Waw, .Fa, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ain, .Qaf, .Waw, .Dal],
    [.Alif, .Hha, .Lam, .Ta],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ha, .Ya, .Mim, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ya, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Hha, .Lam, .Ya],
    [.Alif, .Lam, .Sad, .Ya, .Dal],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Hha, .Ra, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Ya, .Ra, .Ya, .Dal]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 116 ∧ verseTotal .Arabic v0_0 = 6125 := ⟨rfl, rfl⟩

/-- 5:2 (Pym 242, 15946) — word-decomposed (long verse). -/
def v0_1_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_1_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_1_w2 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_1_w3 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_1_w4 : WordOf .Arabic := [.Lam, .Alif]
def v0_1_w5 : WordOf .Arabic := [.Ta, .Hha, .Lam, .Waw, .Alif]
def v0_1_w6 : WordOf .Arabic := [.Shin, .Ain, .Alif, .Ya, .Ra]
def v0_1_w7 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_1_w8 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_1_w9 : WordOf .Arabic := [.Alif, .Lam, .Shin, .Ha, .Ra]
def v0_1_w10 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim]
def v0_1_w11 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_1_w12 : WordOf .Arabic := [.Alif, .Lam, .Ha, .Dal, .Ya]
def v0_1_w13 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_1_w14 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Lam, .Alif, .Ya, .Dal]
def v0_1_w15 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_1_w16 : WordOf .Arabic := [.Alif, .Mim, .Ya, .Nun]
def v0_1_w17 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Ya, .Ta]
def v0_1_w18 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim]
def v0_1_w19 : WordOf .Arabic := [.Ya, .Ba, .Ta, .Ghain, .Waw, .Nun]
def v0_1_w20 : WordOf .Arabic := [.Fa, .Dad, .Lam, .Alif]
def v0_1_w21 : WordOf .Arabic := [.Mim, .Nun]
def v0_1_w22 : WordOf .Arabic := [.Ra, .Ba, .Ha, .Mim]
def v0_1_w23 : WordOf .Arabic := [.Waw, .Ra, .Dad, .Waw, .Alif, .Nun, .Alif]
def v0_1_w24 : WordOf .Arabic := [.Waw, .Alif, .Dhal, .Alif]
def v0_1_w25 : WordOf .Arabic := [.Hha, .Lam, .Lam, .Ta, .Mim]
def v0_1_w26 : WordOf .Arabic := [.Fa, .Alif, .Sad, .Tta, .Alif, .Dal, .Waw, .Alif]
def v0_1_w27 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_1_w28 : WordOf .Arabic := [.Ya, .Jim, .Ra, .Mim, .Nun, .Kaf, .Mim]
def v0_1_w29 : WordOf .Arabic := [.Shin, .Nun, .Alif, .Nun]
def v0_1_w30 : WordOf .Arabic := [.Qaf, .Waw, .Mim]
def v0_1_w31 : WordOf .Arabic := [.Alif, .Nun]
def v0_1_w32 : WordOf .Arabic := [.Sad, .Dal, .Waw, .Kaf, .Mim]
def v0_1_w33 : WordOf .Arabic := [.Ain, .Nun]
def v0_1_w34 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal]
def v0_1_w35 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim]
def v0_1_w36 : WordOf .Arabic := [.Alif, .Nun]
def v0_1_w37 : WordOf .Arabic := [.Ta, .Ain, .Ta, .Dal, .Waw, .Alif]
def v0_1_w38 : WordOf .Arabic := [.Waw, .Ta, .Ain, .Alif, .Waw, .Nun, .Waw, .Alif]
def v0_1_w39 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_1_w40 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Ra]
def v0_1_w41 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ta, .Qaf, .Waw, .Ya]
def v0_1_w42 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_1_w43 : WordOf .Arabic := [.Ta, .Ain, .Alif, .Waw, .Nun, .Waw, .Alif]
def v0_1_w44 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_1_w45 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Tha, .Mim]
def v0_1_w46 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ain, .Dal, .Waw, .Alif, .Nun]
def v0_1_w47 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif]
def v0_1_w48 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_1_w49 : WordOf .Arabic := [.Alif, .Nun]
def v0_1_w50 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_1_w51 : WordOf .Arabic := [.Shin, .Dal, .Ya, .Dal]
def v0_1_w52 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
def v0_1 : VerseOf .Arabic := [v0_1_w0, v0_1_w1, v0_1_w2, v0_1_w3, v0_1_w4, v0_1_w5, v0_1_w6, v0_1_w7, v0_1_w8, v0_1_w9, v0_1_w10, v0_1_w11, v0_1_w12, v0_1_w13, v0_1_w14, v0_1_w15, v0_1_w16, v0_1_w17, v0_1_w18, v0_1_w19, v0_1_w20, v0_1_w21, v0_1_w22, v0_1_w23, v0_1_w24, v0_1_w25, v0_1_w26, v0_1_w27, v0_1_w28, v0_1_w29, v0_1_w30, v0_1_w31, v0_1_w32, v0_1_w33, v0_1_w34, v0_1_w35, v0_1_w36, v0_1_w37, v0_1_w38, v0_1_w39, v0_1_w40, v0_1_w41, v0_1_w42, v0_1_w43, v0_1_w44, v0_1_w45, v0_1_w46, v0_1_w47, v0_1_w48, v0_1_w49, v0_1_w50, v0_1_w51, v0_1_w52]
theorem v0_1_pair : verseCount .Arabic v0_1 = 242 ∧ verseTotal .Arabic v0_1 = 15946 := ⟨rfl, rfl⟩

/-- 5:3 (Pym 278, 25362) — word-decomposed (long verse). -/
def v0_2_w0 : WordOf .Arabic := [.Hha, .Ra, .Mim, .Ta]
def v0_2_w1 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_2_w2 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Ya, .Ta, .Ha]
def v0_2_w3 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dal, .Mim]
def v0_2_w4 : WordOf .Arabic := [.Waw, .Lam, .Hha, .Mim]
def v0_2_w5 : WordOf .Arabic := [.Alif, .Lam, .Kha, .Nun, .Zay, .Ya, .Ra]
def v0_2_w6 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_2_w7 : WordOf .Arabic := [.Alif, .Ha, .Lam]
def v0_2_w8 : WordOf .Arabic := [.Lam, .Ghain, .Ya, .Ra]
def v0_2_w9 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_2_w10 : WordOf .Arabic := [.Ba, .Ha]
def v0_2_w11 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Nun, .Kha, .Nun, .Qaf, .Ha]
def v0_2_w12 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Waw, .Qaf, .Waw, .Dhal, .Ha]
def v0_2_w13 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Ta, .Ra, .Dal, .Ya, .Ha]
def v0_2_w14 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Nun, .Tta, .Ya, .Hha, .Ha]
def v0_2_w15 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_2_w16 : WordOf .Arabic := [.Alif, .Kaf, .Lam]
def v0_2_w17 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Ba, .Ain]
def v0_2_w18 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_2_w19 : WordOf .Arabic := [.Mim, .Alif]
def v0_2_w20 : WordOf .Arabic := [.Dhal, .Kaf, .Ya, .Ta, .Mim]
def v0_2_w21 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_2_w22 : WordOf .Arabic := [.Dhal, .Ba, .Hha]
def v0_2_w23 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_2_w24 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Sad, .Ba]
def v0_2_w25 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_2_w26 : WordOf .Arabic := [.Ta, .Seen, .Ta, .Qaf, .Seen, .Mim, .Waw, .Alif]
def v0_2_w27 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Alif, .Zay, .Lam, .Alif, .Mim]
def v0_2_w28 : WordOf .Arabic := [.Dhal, .Lam, .Kaf, .Mim]
def v0_2_w29 : WordOf .Arabic := [.Fa, .Seen, .Qaf]
def v0_2_w30 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Waw, .Mim]
def v0_2_w31 : WordOf .Arabic := [.Ya, .Ya, .Seen]
def v0_2_w32 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_2_w33 : WordOf .Arabic := [.Kaf, .Fa, .Ra, .Waw, .Alif]
def v0_2_w34 : WordOf .Arabic := [.Mim, .Nun]
def v0_2_w35 : WordOf .Arabic := [.Dal, .Ya, .Nun, .Kaf, .Mim]
def v0_2_w36 : WordOf .Arabic := [.Fa, .Lam, .Alif]
def v0_2_w37 : WordOf .Arabic := [.Ta, .Kha, .Shin, .Waw, .Ha, .Mim]
def v0_2_w38 : WordOf .Arabic := [.Waw, .Alif, .Kha, .Shin, .Waw, .Nun]
def v0_2_w39 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Waw, .Mim]
def v0_2_w40 : WordOf .Arabic := [.Alif, .Kaf, .Mim, .Lam, .Ta]
def v0_2_w41 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_2_w42 : WordOf .Arabic := [.Dal, .Ya, .Nun, .Kaf, .Mim]
def v0_2_w43 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Mim, .Mim, .Ta]
def v0_2_w44 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_2_w45 : WordOf .Arabic := [.Nun, .Ain, .Mim, .Ta, .Ya]
def v0_2_w46 : WordOf .Arabic := [.Waw, .Ra, .Dad, .Ya, .Ta]
def v0_2_w47 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_2_w48 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Seen, .Lam, .Alif, .Mim]
def v0_2_w49 : WordOf .Arabic := [.Dal, .Ya, .Nun, .Alif]
def v0_2_w50 : WordOf .Arabic := [.Fa, .Mim, .Nun]
def v0_2_w51 : WordOf .Arabic := [.Alif, .Dad, .Tta, .Ra]
def v0_2_w52 : WordOf .Arabic := [.Fa, .Ya]
def v0_2_w53 : WordOf .Arabic := [.Mim, .Kha, .Mim, .Sad, .Ha]
def v0_2_w54 : WordOf .Arabic := [.Ghain, .Ya, .Ra]
def v0_2_w55 : WordOf .Arabic := [.Mim, .Ta, .Jim, .Alif, .Nun, .Fa]
def v0_2_w56 : WordOf .Arabic := [.Lam, .Alif, .Tha, .Mim]
def v0_2_w57 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_2_w58 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_2_w59 : WordOf .Arabic := [.Ghain, .Fa, .Waw, .Ra]
def v0_2_w60 : WordOf .Arabic := [.Ra, .Hha, .Ya, .Mim]
def v0_2 : VerseOf .Arabic := [v0_2_w0, v0_2_w1, v0_2_w2, v0_2_w3, v0_2_w4, v0_2_w5, v0_2_w6, v0_2_w7, v0_2_w8, v0_2_w9, v0_2_w10, v0_2_w11, v0_2_w12, v0_2_w13, v0_2_w14, v0_2_w15, v0_2_w16, v0_2_w17, v0_2_w18, v0_2_w19, v0_2_w20, v0_2_w21, v0_2_w22, v0_2_w23, v0_2_w24, v0_2_w25, v0_2_w26, v0_2_w27, v0_2_w28, v0_2_w29, v0_2_w30, v0_2_w31, v0_2_w32, v0_2_w33, v0_2_w34, v0_2_w35, v0_2_w36, v0_2_w37, v0_2_w38, v0_2_w39, v0_2_w40, v0_2_w41, v0_2_w42, v0_2_w43, v0_2_w44, v0_2_w45, v0_2_w46, v0_2_w47, v0_2_w48, v0_2_w49, v0_2_w50, v0_2_w51, v0_2_w52, v0_2_w53, v0_2_w54, v0_2_w55, v0_2_w56, v0_2_w57, v0_2_w58, v0_2_w59, v0_2_w60]
theorem v0_2_pair : verseCount .Arabic v0_2 = 278 ∧ verseTotal .Arabic v0_2 = 25362 := ⟨rfl, rfl⟩

/-- 5:4 (Pym 137, 6775). -/
def v0_3 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Alif, .Hha, .Lam],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Alif, .Hha, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Ta, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Waw, .Alif, .Ra, .Hha],
    [.Mim, .Kaf, .Lam, .Ba, .Ya, .Nun],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun, .Ha, .Nun],
    [.Mim, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Alif, .Mim, .Seen, .Kaf, .Nun],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 137 ∧ verseTotal .Arabic v0_3 = 6775 := ⟨rfl, rfl⟩

/-- 5:5 (Pym 201, 15726) — word-decomposed (long verse). -/
def v0_4_w0 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Waw, .Mim]
def v0_4_w1 : WordOf .Arabic := [.Alif, .Hha, .Lam]
def v0_4_w2 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_4_w3 : WordOf .Arabic := [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta]
def v0_4_w4 : WordOf .Arabic := [.Waw, .Tta, .Ain, .Alif, .Mim]
def v0_4_w5 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_4_w6 : WordOf .Arabic := [.Alif, .Waw, .Ta, .Waw, .Alif]
def v0_4_w7 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_4_w8 : WordOf .Arabic := [.Hha, .Lam]
def v0_4_w9 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_4_w10 : WordOf .Arabic := [.Waw, .Tta, .Ain, .Alif, .Mim, .Kaf, .Mim]
def v0_4_w11 : WordOf .Arabic := [.Hha, .Lam]
def v0_4_w12 : WordOf .Arabic := [.Lam, .Ha, .Mim]
def v0_4_w13 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Hha, .Sad, .Nun, .Alif, .Ta]
def v0_4_w14 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w15 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta]
def v0_4_w16 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Hha, .Sad, .Nun, .Alif, .Ta]
def v0_4_w17 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w18 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_4_w19 : WordOf .Arabic := [.Alif, .Waw, .Ta, .Waw, .Alif]
def v0_4_w20 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_4_w21 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w22 : WordOf .Arabic := [.Qaf, .Ba, .Lam, .Kaf, .Mim]
def v0_4_w23 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_4_w24 : WordOf .Arabic := [.Alif, .Ta, .Ya, .Ta, .Mim, .Waw, .Ha, .Nun]
def v0_4_w25 : WordOf .Arabic := [.Alif, .Jim, .Waw, .Ra, .Ha, .Nun]
def v0_4_w26 : WordOf .Arabic := [.Mim, .Hha, .Sad, .Nun, .Ya, .Nun]
def v0_4_w27 : WordOf .Arabic := [.Ghain, .Ya, .Ra]
def v0_4_w28 : WordOf .Arabic := [.Mim, .Seen, .Alif, .Fa, .Hha, .Ya, .Nun]
def v0_4_w29 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_4_w30 : WordOf .Arabic := [.Mim, .Ta, .Kha, .Dhal, .Ya]
def v0_4_w31 : WordOf .Arabic := [.Alif, .Kha, .Dal, .Alif, .Nun]
def v0_4_w32 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_4_w33 : WordOf .Arabic := [.Ya, .Kaf, .Fa, .Ra]
def v0_4_w34 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun]
def v0_4_w35 : WordOf .Arabic := [.Fa, .Qaf, .Dal]
def v0_4_w36 : WordOf .Arabic := [.Hha, .Ba, .Tta]
def v0_4_w37 : WordOf .Arabic := [.Ain, .Mim, .Lam, .Ha]
def v0_4_w38 : WordOf .Arabic := [.Waw, .Ha, .Waw]
def v0_4_w39 : WordOf .Arabic := [.Fa, .Ya]
def v0_4_w40 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha]
def v0_4_w41 : WordOf .Arabic := [.Mim, .Nun]
def v0_4_w42 : WordOf .Arabic := [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
def v0_4 : VerseOf .Arabic := [v0_4_w0, v0_4_w1, v0_4_w2, v0_4_w3, v0_4_w4, v0_4_w5, v0_4_w6, v0_4_w7, v0_4_w8, v0_4_w9, v0_4_w10, v0_4_w11, v0_4_w12, v0_4_w13, v0_4_w14, v0_4_w15, v0_4_w16, v0_4_w17, v0_4_w18, v0_4_w19, v0_4_w20, v0_4_w21, v0_4_w22, v0_4_w23, v0_4_w24, v0_4_w25, v0_4_w26, v0_4_w27, v0_4_w28, v0_4_w29, v0_4_w30, v0_4_w31, v0_4_w32, v0_4_w33, v0_4_w34, v0_4_w35, v0_4_w36, v0_4_w37, v0_4_w38, v0_4_w39, v0_4_w40, v0_4_w41, v0_4_w42]
theorem v0_4_pair : verseCount .Arabic v0_4 = 201 ∧ verseTotal .Arabic v0_4 = 15726 := ⟨rfl, rfl⟩

/-- 5:6 (Pym 281, 16070) — word-decomposed (long verse). -/
def v0_5_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_5_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_5_w2 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_5_w3 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_5_w4 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_5_w5 : WordOf .Arabic := [.Qaf, .Mim, .Ta, .Mim]
def v0_5_w6 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_5_w7 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha]
def v0_5_w8 : WordOf .Arabic := [.Fa, .Alif, .Ghain, .Seen, .Lam, .Waw, .Alif]
def v0_5_w9 : WordOf .Arabic := [.Waw, .Jim, .Waw, .Ha, .Kaf, .Mim]
def v0_5_w10 : WordOf .Arabic := [.Waw, .Alif, .Ya, .Dal, .Ya, .Kaf, .Mim]
def v0_5_w11 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_5_w12 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Ra, .Alif, .Fa, .Qaf]
def v0_5_w13 : WordOf .Arabic := [.Waw, .Alif, .Mim, .Seen, .Hha, .Waw, .Alif]
def v0_5_w14 : WordOf .Arabic := [.Ba, .Ra, .Alif, .Waw, .Seen, .Kaf, .Mim]
def v0_5_w15 : WordOf .Arabic := [.Waw, .Alif, .Ra, .Jim, .Lam, .Kaf, .Mim]
def v0_5_w16 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_5_w17 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ain, .Ba, .Ya, .Nun]
def v0_5_w18 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_5_w19 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_5_w20 : WordOf .Arabic := [.Jim, .Nun, .Ba, .Alif]
def v0_5_w21 : WordOf .Arabic := [.Fa, .Alif, .Tta, .Ha, .Ra, .Waw, .Alif]
def v0_5_w22 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_5_w23 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_5_w24 : WordOf .Arabic := [.Mim, .Ra, .Dad, .Ya]
def v0_5_w25 : WordOf .Arabic := [.Alif, .Waw]
def v0_5_w26 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_5_w27 : WordOf .Arabic := [.Seen, .Fa, .Ra]
def v0_5_w28 : WordOf .Arabic := [.Alif, .Waw]
def v0_5_w29 : WordOf .Arabic := [.Jim, .Alif, .Alif]
def v0_5_w30 : WordOf .Arabic := [.Alif, .Hha, .Dal]
def v0_5_w31 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_5_w32 : WordOf .Arabic := [.Mim, .Nun]
def v0_5_w33 : WordOf .Arabic := [.Alif, .Lam, .Ghain, .Alif, .Ya, .Tta]
def v0_5_w34 : WordOf .Arabic := [.Alif, .Waw]
def v0_5_w35 : WordOf .Arabic := [.Lam, .Alif, .Mim, .Seen, .Ta, .Mim]
def v0_5_w36 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif]
def v0_5_w37 : WordOf .Arabic := [.Fa, .Lam, .Mim]
def v0_5_w38 : WordOf .Arabic := [.Ta, .Jim, .Dal, .Waw, .Alif]
def v0_5_w39 : WordOf .Arabic := [.Mim, .Alif, .Alif]
def v0_5_w40 : WordOf .Arabic := [.Fa, .Ta, .Ya, .Mim, .Mim, .Waw, .Alif]
def v0_5_w41 : WordOf .Arabic := [.Sad, .Ain, .Ya, .Dal, .Alif]
def v0_5_w42 : WordOf .Arabic := [.Tta, .Ya, .Ba, .Alif]
def v0_5_w43 : WordOf .Arabic := [.Fa, .Alif, .Mim, .Seen, .Hha, .Waw, .Alif]
def v0_5_w44 : WordOf .Arabic := [.Ba, .Waw, .Jim, .Waw, .Ha, .Kaf, .Mim]
def v0_5_w45 : WordOf .Arabic := [.Waw, .Alif, .Ya, .Dal, .Ya, .Kaf, .Mim]
def v0_5_w46 : WordOf .Arabic := [.Mim, .Nun, .Ha]
def v0_5_w47 : WordOf .Arabic := [.Mim, .Alif]
def v0_5_w48 : WordOf .Arabic := [.Ya, .Ra, .Ya, .Dal]
def v0_5_w49 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_5_w50 : WordOf .Arabic := [.Lam, .Ya, .Jim, .Ain, .Lam]
def v0_5_w51 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_5_w52 : WordOf .Arabic := [.Mim, .Nun]
def v0_5_w53 : WordOf .Arabic := [.Hha, .Ra, .Jim]
def v0_5_w54 : WordOf .Arabic := [.Waw, .Lam, .Kaf, .Nun]
def v0_5_w55 : WordOf .Arabic := [.Ya, .Ra, .Ya, .Dal]
def v0_5_w56 : WordOf .Arabic := [.Lam, .Ya, .Tta, .Ha, .Ra, .Kaf, .Mim]
def v0_5_w57 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Ta, .Mim]
def v0_5_w58 : WordOf .Arabic := [.Nun, .Ain, .Mim, .Ta, .Ha]
def v0_5_w59 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_5_w60 : WordOf .Arabic := [.Lam, .Ain, .Lam, .Kaf, .Mim]
def v0_5_w61 : WordOf .Arabic := [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
def v0_5 : VerseOf .Arabic := [v0_5_w0, v0_5_w1, v0_5_w2, v0_5_w3, v0_5_w4, v0_5_w5, v0_5_w6, v0_5_w7, v0_5_w8, v0_5_w9, v0_5_w10, v0_5_w11, v0_5_w12, v0_5_w13, v0_5_w14, v0_5_w15, v0_5_w16, v0_5_w17, v0_5_w18, v0_5_w19, v0_5_w20, v0_5_w21, v0_5_w22, v0_5_w23, v0_5_w24, v0_5_w25, v0_5_w26, v0_5_w27, v0_5_w28, v0_5_w29, v0_5_w30, v0_5_w31, v0_5_w32, v0_5_w33, v0_5_w34, v0_5_w35, v0_5_w36, v0_5_w37, v0_5_w38, v0_5_w39, v0_5_w40, v0_5_w41, v0_5_w42, v0_5_w43, v0_5_w44, v0_5_w45, v0_5_w46, v0_5_w47, v0_5_w48, v0_5_w49, v0_5_w50, v0_5_w51, v0_5_w52, v0_5_w53, v0_5_w54, v0_5_w55, v0_5_w56, v0_5_w57, v0_5_w58, v0_5_w59, v0_5_w60, v0_5_w61]
theorem v0_5_pair : verseCount .Arabic v0_5 = 281 ∧ verseTotal .Arabic v0_5 = 16070 := ⟨rfl, rfl⟩

/-- 5:7 (Pym 86, 7322). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Mim, .Ya, .Tha, .Alif, .Qaf, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Waw, .Alif, .Tha, .Qaf, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Alif, .Dhal],
    [.Qaf, .Lam, .Ta, .Mim],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Waw, .Alif, .Tta, .Ain, .Nun, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 86 ∧ verseTotal .Arabic v0_6 = 7322 := ⟨rfl, rfl⟩

/-- 5:8 (Pym 117, 6535). -/
def v0_7 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Alif, .Mim, .Ya, .Nun],
    [.Lam, .Lam, .Ha],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Waw, .Lam, .Alif],
    [.Ya, .Jim, .Ra, .Mim, .Nun, .Kaf, .Mim],
    [.Shin, .Nun, .Alif, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ain, .Dal, .Lam, .Waw, .Alif],
    [.Alif, .Ain, .Dal, .Lam, .Waw, .Alif],
    [.Ha, .Waw],
    [.Alif, .Qaf, .Ra, .Ba],
    [.Lam, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 117 ∧ verseTotal .Arabic v0_7 = 6535 := ⟨rfl, rfl⟩

/-- 5:9 (Pym 47, 4379). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Alif, .Jim, .Ra],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 47 ∧ verseTotal .Arabic v0_8 = 4379 := ⟨rfl, rfl⟩

/-- 5:10 (Pym 40, 2565). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 40 ∧ verseTotal .Arabic v0_9 = 2565 := ⟨rfl, rfl⟩

/-- 5:11 (Pym 107, 5834). -/
def v0_10 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Dhal],
    [.Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun],
    [.Ya, .Ba, .Seen, .Tta, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Kaf, .Fa],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 107 ∧ verseTotal .Arabic v0_10 = 5834 := ⟨rfl, rfl⟩

/-- 5:12 (Pym 207, 18022) — word-decomposed (long verse). -/
def v0_11_w0 : WordOf .Arabic := [.Waw, .Lam, .Qaf, .Dal]
def v0_11_w1 : WordOf .Arabic := [.Alif, .Kha, .Dhal]
def v0_11_w2 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_11_w3 : WordOf .Arabic := [.Mim, .Ya, .Tha, .Alif, .Qaf]
def v0_11_w4 : WordOf .Arabic := [.Ba, .Nun, .Ya]
def v0_11_w5 : WordOf .Arabic := [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
def v0_11_w6 : WordOf .Arabic := [.Waw, .Ba, .Ain, .Tha, .Nun, .Alif]
def v0_11_w7 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim]
def v0_11_w8 : WordOf .Arabic := [.Alif, .Tha, .Nun, .Ya]
def v0_11_w9 : WordOf .Arabic := [.Ain, .Shin, .Ra]
def v0_11_w10 : WordOf .Arabic := [.Nun, .Qaf, .Ya, .Ba, .Alif]
def v0_11_w11 : WordOf .Arabic := [.Waw, .Qaf, .Alif, .Lam]
def v0_11_w12 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_11_w13 : WordOf .Arabic := [.Alif, .Nun, .Ya]
def v0_11_w14 : WordOf .Arabic := [.Mim, .Ain, .Kaf, .Mim]
def v0_11_w15 : WordOf .Arabic := [.Lam, .Ya, .Nun]
def v0_11_w16 : WordOf .Arabic := [.Alif, .Qaf, .Mim, .Ta, .Mim]
def v0_11_w17 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha]
def v0_11_w18 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Ya, .Ta, .Mim]
def v0_11_w19 : WordOf .Arabic := [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha]
def v0_11_w20 : WordOf .Arabic := [.Waw, .Alif, .Mim, .Nun, .Ta, .Mim]
def v0_11_w21 : WordOf .Arabic := [.Ba, .Ra, .Seen, .Lam, .Ya]
def v0_11_w22 : WordOf .Arabic := [.Waw, .Ain, .Zay, .Ra, .Ta, .Mim, .Waw, .Ha, .Mim]
def v0_11_w23 : WordOf .Arabic := [.Waw, .Alif, .Qaf, .Ra, .Dad, .Ta, .Mim]
def v0_11_w24 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_11_w25 : WordOf .Arabic := [.Qaf, .Ra, .Dad, .Alif]
def v0_11_w26 : WordOf .Arabic := [.Hha, .Seen, .Nun, .Alif]
def v0_11_w27 : WordOf .Arabic := [.Lam, .Alif, .Kaf, .Fa, .Ra, .Nun]
def v0_11_w28 : WordOf .Arabic := [.Ain, .Nun, .Kaf, .Mim]
def v0_11_w29 : WordOf .Arabic := [.Seen, .Ya, .Ya, .Alif, .Ta, .Kaf, .Mim]
def v0_11_w30 : WordOf .Arabic := [.Waw, .Lam, .Alif, .Dal, .Kha, .Lam, .Nun, .Kaf, .Mim]
def v0_11_w31 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Ta]
def v0_11_w32 : WordOf .Arabic := [.Ta, .Jim, .Ra, .Ya]
def v0_11_w33 : WordOf .Arabic := [.Mim, .Nun]
def v0_11_w34 : WordOf .Arabic := [.Ta, .Hha, .Ta, .Ha, .Alif]
def v0_11_w35 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra]
def v0_11_w36 : WordOf .Arabic := [.Fa, .Mim, .Nun]
def v0_11_w37 : WordOf .Arabic := [.Kaf, .Fa, .Ra]
def v0_11_w38 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_11_w39 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_11_w40 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_11_w41 : WordOf .Arabic := [.Fa, .Qaf, .Dal]
def v0_11_w42 : WordOf .Arabic := [.Dad, .Lam]
def v0_11_w43 : WordOf .Arabic := [.Seen, .Waw, .Alif, .Alif]
def v0_11_w44 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
def v0_11 : VerseOf .Arabic := [v0_11_w0, v0_11_w1, v0_11_w2, v0_11_w3, v0_11_w4, v0_11_w5, v0_11_w6, v0_11_w7, v0_11_w8, v0_11_w9, v0_11_w10, v0_11_w11, v0_11_w12, v0_11_w13, v0_11_w14, v0_11_w15, v0_11_w16, v0_11_w17, v0_11_w18, v0_11_w19, v0_11_w20, v0_11_w21, v0_11_w22, v0_11_w23, v0_11_w24, v0_11_w25, v0_11_w26, v0_11_w27, v0_11_w28, v0_11_w29, v0_11_w30, v0_11_w31, v0_11_w32, v0_11_w33, v0_11_w34, v0_11_w35, v0_11_w36, v0_11_w37, v0_11_w38, v0_11_w39, v0_11_w40, v0_11_w41, v0_11_w42, v0_11_w43, v0_11_w44]
theorem v0_11_pair : verseCount .Arabic v0_11 = 207 ∧ verseTotal .Arabic v0_11 = 18022 := ⟨rfl, rfl⟩

/-- 5:13 (Pym 141, 9293). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Ba, .Mim, .Alif],
    [.Nun, .Qaf, .Dad, .Ha, .Mim],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Ha, .Mim],
    [.Lam, .Ain, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Qaf, .Alif, .Seen, .Ya, .Ha],
    [.Ya, .Hha, .Ra, .Fa, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Lam, .Mim],
    [.Ain, .Nun],
    [.Mim, .Waw, .Alif, .Dad, .Ain, .Ha],
    [.Waw, .Nun, .Seen, .Waw, .Alif],
    [.Hha, .Zah, .Alif],
    [.Mim, .Mim, .Alif],
    [.Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Zay, .Alif, .Lam],
    [.Ta, .Tta, .Lam, .Ain],
    [.Ain, .Lam, .Ya],
    [.Kha, .Alif, .Ya, .Nun, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Ain, .Fa],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Sad, .Fa, .Hha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 141 ∧ verseTotal .Arabic v0_12 = 9293 := ⟨rfl, rfl⟩

/-- 5:14 (Pym 119, 10020). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Nun, .Sad, .Alif, .Ra, .Ya],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Ha, .Mim],
    [.Fa, .Nun, .Seen, .Waw, .Alif],
    [.Hha, .Zah, .Alif],
    [.Mim, .Mim, .Alif],
    [.Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Fa, .Alif, .Ghain, .Ra, .Ya, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dal, .Alif, .Waw, .Ha],
    [.Waw, .Alif, .Lam, .Ba, .Ghain, .Dad, .Alif, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Seen, .Waw, .Fa],
    [.Ya, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Sad, .Nun, .Ain, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 119 ∧ verseTotal .Arabic v0_13 = 10020 := ⟨rfl, rfl⟩

/-- 5:15 (Pym 92, 6315). -/
def v0_14 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam, .Nun, .Alif],
    [.Ya, .Ba, .Ya, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kha, .Fa, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Ya, .Ain, .Fa, .Waw],
    [.Ain, .Nun],
    [.Kaf, .Tha, .Ya, .Ra],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Waw, .Ra],
    [.Waw, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 92 ∧ verseTotal .Arabic v0_14 = 6315 := ⟨rfl, rfl⟩

/-- 5:16 (Pym 80, 6494). -/
def v0_15 : VerseOf .Arabic := [
    [.Ya, .Ha, .Dal, .Ya],
    [.Ba, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Ra, .Dad, .Waw, .Alif, .Nun, .Ha],
    [.Seen, .Ba, .Lam],
    [.Alif, .Lam, .Seen, .Lam, .Alif, .Mim],
    [.Waw, .Ya, .Kha, .Ra, .Jim, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Waw, .Ra],
    [.Ba, .Alif, .Dhal, .Nun, .Ha],
    [.Waw, .Ya, .Ha, .Dal, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 80 ∧ verseTotal .Arabic v0_15 = 6494 := ⟨rfl, rfl⟩

/-- 5:17 (Pym 157, 8962). -/
def v0_16 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Fa, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Qaf, .Lam],
    [.Fa, .Mim, .Nun],
    [.Ya, .Mim, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ra, .Alif, .Dal],
    [.Alif, .Nun],
    [.Ya, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Waw, .Alif, .Mim, .Ha],
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 157 ∧ verseTotal .Arabic v0_16 = 8962 := ⟨rfl, rfl⟩

/-- 5:18 (Pym 134, 10294). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Lam, .Ya, .Ha, .Waw, .Dal],
    [.Waw, .Alif, .Lam, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Nun, .Hha, .Nun],
    [.Alif, .Ba, .Nun, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Ba, .Alif, .Waw, .Ha],
    [.Qaf, .Lam],
    [.Fa, .Lam, .Mim],
    [.Ya, .Ain, .Dhal, .Ba, .Kaf, .Mim],
    [.Ba, .Dhal, .Nun, .Waw, .Ba, .Kaf, .Mim],
    [.Ba, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Shin, .Ra],
    [.Mim, .Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ain, .Dhal, .Ba],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 134 ∧ verseTotal .Arabic v0_17 = 10294 := ⟨rfl, rfl⟩

/-- 5:19 (Pym 107, 7259). -/
def v0_18 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam, .Nun, .Alif],
    [.Ya, .Ba, .Ya, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Fa, .Ta, .Ra, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Shin, .Ya, .Ra],
    [.Waw, .Lam, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Fa, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ba, .Shin, .Ya, .Ra],
    [.Waw, .Nun, .Dhal, .Ya, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 107 ∧ verseTotal .Arabic v0_18 = 7259 := ⟨rfl, rfl⟩

/-- 5:20 (Pym 92, 5237). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Dhal],
    [.Jim, .Ain, .Lam],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Alif, .Nun, .Ba, .Ya, .Alif, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Kaf, .Mim],
    [.Mim, .Lam, .Waw, .Kaf, .Alif],
    [.Waw, .Alif, .Ta, .Alif, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Waw, .Ta],
    [.Alif, .Hha, .Dal, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 92 ∧ verseTotal .Arabic v0_19 = 5237 := ⟨rfl, rfl⟩

/-- 5:21 (Pym 70, 6106). -/
def v0_20 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Mim, .Qaf, .Dal, .Seen, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Ta, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ra, .Ta, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Dal, .Ba, .Alif, .Ra, .Kaf, .Mim],
    [.Fa, .Ta, .Nun, .Qaf, .Lam, .Ba, .Waw, .Alif],
    [.Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 70 ∧ verseTotal .Arabic v0_20 = 6106 := ⟨rfl, rfl⟩

/-- 5:22 (Pym 75, 4857). -/
def v0_21 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Jim, .Ba, .Alif, .Ra, .Ya, .Nun],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Nun],
    [.Nun, .Dal, .Kha, .Lam, .Ha, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Alif, .Nun],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Fa, .Alif, .Nun, .Alif],
    [.Dal, .Alif, .Kha, .Lam, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 75 ∧ verseTotal .Arabic v0_21 = 4857 := ⟨rfl, rfl⟩

/-- 5:23 (Pym 100, 7888). -/
def v0_22 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Jim, .Lam, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Alif, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim, .Alif],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Alif, .Ba],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Dal, .Kha, .Lam, .Ta, .Mim, .Waw, .Ha],
    [.Fa, .Alif, .Nun, .Kaf, .Mim],
    [.Ghain, .Alif, .Lam, .Ba, .Waw, .Nun],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ta, .Waw, .Kaf, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 100 ∧ verseTotal .Arabic v0_22 = 7888 := ⟨rfl, rfl⟩

/-- 5:24 (Pym 69, 3708). -/
def v0_23 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun, .Alif],
    [.Lam, .Nun],
    [.Nun, .Dal, .Kha, .Lam, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Mim, .Alif],
    [.Dal, .Alif, .Mim, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Dhal, .Ha, .Ba],
    [.Alif, .Nun, .Ta],
    [.Waw, .Ra, .Ba, .Kaf],
    [.Fa, .Qaf, .Alif, .Ta, .Lam, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ha, .Alif, .Ha, .Nun, .Alif],
    [.Qaf, .Alif, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 69 ∧ verseTotal .Arabic v0_23 = 3708 := ⟨rfl, rfl⟩

/-- 5:25 (Pym 52, 2516). -/
def v0_24 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Lam, .Alif],
    [.Alif, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Nun, .Fa, .Seen, .Ya],
    [.Waw, .Alif, .Kha, .Ya],
    [.Fa, .Alif, .Fa, .Ra, .Qaf],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 52 ∧ verseTotal .Arabic v0_24 = 2516 := ⟨rfl, rfl⟩

/-- 5:26 (Pym 62, 3958). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Alif, .Nun, .Ha, .Alif],
    [.Mim, .Hha, .Ra, .Mim, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ra, .Ba, .Ain, .Ya, .Nun],
    [.Seen, .Nun, .Ha],
    [.Ya, .Ta, .Ya, .Ha, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Lam, .Alif],
    [.Ta, .Alif, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 62 ∧ verseTotal .Arabic v0_25 = 3958 := ⟨rfl, rfl⟩

/-- 5:27 (Pym 99, 6867). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Nun, .Ba, .Alif],
    [.Alif, .Ba, .Nun, .Ya],
    [.Alif, .Dal, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Dhal],
    [.Qaf, .Ra, .Ba, .Alif],
    [.Qaf, .Ra, .Ba, .Alif, .Nun, .Alif],
    [.Fa, .Ta, .Qaf, .Ba, .Lam],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal, .Ha, .Mim, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Ta, .Qaf, .Ba, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif, .Qaf, .Ta, .Lam, .Nun, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ta, .Qaf, .Ba, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 99 ∧ verseTotal .Arabic v0_26 = 6867 := ⟨rfl, rfl⟩

/-- 5:28 (Pym 64, 3732). -/
def v0_27 : VerseOf .Arabic := [
    [.Lam, .Ya, .Nun],
    [.Ba, .Seen, .Tta, .Ta],
    [.Alif, .Lam, .Ya],
    [.Ya, .Dal, .Kaf],
    [.Lam, .Ta, .Qaf, .Ta, .Lam, .Nun, .Ya],
    [.Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Ba, .Alif, .Seen, .Tta],
    [.Ya, .Dal, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Lam, .Alif, .Qaf, .Ta, .Lam, .Kaf],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 64 ∧ verseTotal .Arabic v0_27 = 3732 := ⟨rfl, rfl⟩

/-- 5:29 (Pym 56, 4716). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ya],
    [.Alif, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ta, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Tha, .Mim, .Ya],
    [.Waw, .Alif, .Tha, .Mim, .Kaf],
    [.Fa, .Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 56 ∧ verseTotal .Arabic v0_28 = 4716 := ⟨rfl, rfl⟩

/-- 5:30 (Pym 38, 3779). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Tta, .Waw, .Ain, .Ta],
    [.Lam, .Ha],
    [.Nun, .Fa, .Seen, .Ha],
    [.Qaf, .Ta, .Lam],
    [.Alif, .Kha, .Ya, .Ha],
    [.Fa, .Qaf, .Ta, .Lam, .Ha],
    [.Fa, .Alif, .Sad, .Ba, .Hha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 38 ∧ verseTotal .Arabic v0_29 = 3779 := ⟨rfl, rfl⟩

/-- 5:31 (Pym 106, 9990). -/
def v0_30 : VerseOf .Arabic := [
    [.Fa, .Ba, .Ain, .Tha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Ra, .Alif, .Ba, .Alif],
    [.Ya, .Ba, .Hha, .Tha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Ya, .Ra, .Ya, .Ha],
    [.Kaf, .Ya, .Fa],
    [.Ya, .Waw, .Alif, .Ra, .Ya],
    [.Seen, .Waw, .Alif, .Ha],
    [.Alif, .Kha, .Ya, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Ta, .Alif],
    [.Alif, .Ain, .Jim, .Zay, .Ta],
    [.Alif, .Nun],
    [.Alif, .Kaf, .Waw, .Nun],
    [.Mim, .Tha, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Ghain, .Ra, .Alif, .Ba],
    [.Fa, .Alif, .Waw, .Alif, .Ra, .Ya],
    [.Seen, .Waw, .Alif, .Ha],
    [.Alif, .Kha, .Ya],
    [.Fa, .Alif, .Sad, .Ba, .Hha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Dal, .Mim, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 106 ∧ verseTotal .Arabic v0_30 = 9990 := ⟨rfl, rfl⟩

/-- 5:32 (Pym 162, 12260). -/
def v0_31 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Alif, .Jim, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Kaf, .Ta, .Ba, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ta, .Lam],
    [.Nun, .Fa, .Seen, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Nun, .Fa, .Seen],
    [.Alif, .Waw],
    [.Fa, .Seen, .Alif, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Kaf, .Alif, .Nun, .Mim, .Alif],
    [.Qaf, .Ta, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Hha, .Ya, .Alif, .Ha, .Alif],
    [.Fa, .Kaf, .Alif, .Nun, .Mim, .Alif],
    [.Alif, .Hha, .Ya, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Tha, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Mim, .Seen, .Ra, .Fa, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 162 ∧ verseTotal .Arabic v0_31 = 12260 := ⟨rfl, rfl⟩

/-- 5:33 (Pym 140, 11206). -/
def v0_32 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Hha, .Alif, .Ra, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Ya, .Seen, .Ain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Seen, .Alif, .Dal, .Alif],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Waw],
    [.Ya, .Sad, .Lam, .Ba, .Waw, .Alif],
    [.Alif, .Waw],
    [.Ta, .Qaf, .Tta, .Ain],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Ra, .Jim, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Alif, .Fa],
    [.Alif, .Waw],
    [.Ya, .Nun, .Fa, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Kha, .Zay, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 140 ∧ verseTotal .Arabic v0_32 = 11206 := ⟨rfl, rfl⟩

/-- 5:34 (Pym 52, 4261). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Dal, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Fa, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 52 ∧ verseTotal .Arabic v0_33 = 4261 := ⟨rfl, rfl⟩

/-- 5:35 (Pym 68, 4082). -/
def v0_34 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Waw, .Seen, .Ya, .Lam, .Ha],
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 68 ∧ verseTotal .Arabic v0_34 = 4082 := ⟨rfl, rfl⟩

/-- 5:36 (Pym 88, 6581). -/
def v0_35 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Waw],
    [.Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Mim, .Tha, .Lam, .Ha],
    [.Mim, .Ain, .Ha],
    [.Lam, .Ya, .Fa, .Ta, .Dal, .Waw, .Alif],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Mim, .Alif],
    [.Ta, .Qaf, .Ba, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 88 ∧ verseTotal .Arabic v0_35 = 6581 := ⟨rfl, rfl⟩

/-- 5:37 (Pym 49, 3621). -/
def v0_36 : VerseOf .Arabic := [
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Mim, .Alif],
    [.Ha, .Mim],
    [.Ba, .Kha, .Alif, .Ra, .Jim, .Ya, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Qaf, .Ya, .Mim]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 49 ∧ verseTotal .Arabic v0_36 = 3621 := ⟨rfl, rfl⟩

/-- 5:38 (Pym 64, 1779). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Alif, .Ra, .Qaf],
    [.Waw, .Alif, .Lam, .Seen, .Alif, .Ra, .Qaf, .Ha],
    [.Fa, .Alif, .Qaf, .Tta, .Ain, .Waw, .Alif],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim, .Alif],
    [.Jim, .Zay, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Alif],
    [.Nun, .Kaf, .Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 64 ∧ verseTotal .Arabic v0_37 = 1779 := ⟨rfl, rfl⟩

/-- 5:39 (Pym 49, 4240). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Zah, .Lam, .Mim, .Ha],
    [.Waw, .Alif, .Sad, .Lam, .Hha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ta, .Waw, .Ba],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 49 ∧ verseTotal .Arabic v0_38 = 4240 := ⟨rfl, rfl⟩

/-- 5:40 (Pym 71, 6199). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Ain, .Dhal, .Ba],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 71 ∧ verseTotal .Arabic v0_39 = 6199 := ⟨rfl, rfl⟩

/-- 5:41 (Pym 281, 22308) — word-decomposed (long verse). -/
def v0_40_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_40_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_40_w2 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam]
def v0_40_w3 : WordOf .Arabic := [.Lam, .Alif]
def v0_40_w4 : WordOf .Arabic := [.Ya, .Hha, .Zay, .Nun, .Kaf]
def v0_40_w5 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_40_w6 : WordOf .Arabic := [.Ya, .Seen, .Alif, .Ra, .Ain, .Waw, .Nun]
def v0_40_w7 : WordOf .Arabic := [.Fa, .Ya]
def v0_40_w8 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Fa, .Ra]
def v0_40_w9 : WordOf .Arabic := [.Mim, .Nun]
def v0_40_w10 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_40_w11 : WordOf .Arabic := [.Qaf, .Alif, .Lam, .Waw, .Alif]
def v0_40_w12 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Alif]
def v0_40_w13 : WordOf .Arabic := [.Ba, .Alif, .Fa, .Waw, .Alif, .Ha, .Ha, .Mim]
def v0_40_w14 : WordOf .Arabic := [.Waw, .Lam, .Mim]
def v0_40_w15 : WordOf .Arabic := [.Ta, .Waw, .Mim, .Nun]
def v0_40_w16 : WordOf .Arabic := [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim]
def v0_40_w17 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_40_w18 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_40_w19 : WordOf .Arabic := [.Ha, .Alif, .Dal, .Waw, .Alif]
def v0_40_w20 : WordOf .Arabic := [.Seen, .Mim, .Alif, .Ain, .Waw, .Nun]
def v0_40_w21 : WordOf .Arabic := [.Lam, .Lam, .Kaf, .Dhal, .Ba]
def v0_40_w22 : WordOf .Arabic := [.Seen, .Mim, .Alif, .Ain, .Waw, .Nun]
def v0_40_w23 : WordOf .Arabic := [.Lam, .Qaf, .Waw, .Mim]
def v0_40_w24 : WordOf .Arabic := [.Alif, .Kha, .Ra, .Ya, .Nun]
def v0_40_w25 : WordOf .Arabic := [.Lam, .Mim]
def v0_40_w26 : WordOf .Arabic := [.Ya, .Alif, .Ta, .Waw, .Kaf]
def v0_40_w27 : WordOf .Arabic := [.Ya, .Hha, .Ra, .Fa, .Waw, .Nun]
def v0_40_w28 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Lam, .Mim]
def v0_40_w29 : WordOf .Arabic := [.Mim, .Nun]
def v0_40_w30 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_40_w31 : WordOf .Arabic := [.Mim, .Waw, .Alif, .Dad, .Ain, .Ha]
def v0_40_w32 : WordOf .Arabic := [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun]
def v0_40_w33 : WordOf .Arabic := [.Alif, .Nun]
def v0_40_w34 : WordOf .Arabic := [.Alif, .Waw, .Ta, .Ya, .Ta, .Mim]
def v0_40_w35 : WordOf .Arabic := [.Ha, .Dhal, .Alif]
def v0_40_w36 : WordOf .Arabic := [.Fa, .Kha, .Dhal, .Waw, .Ha]
def v0_40_w37 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_40_w38 : WordOf .Arabic := [.Lam, .Mim]
def v0_40_w39 : WordOf .Arabic := [.Ta, .Waw, .Ta, .Waw, .Ha]
def v0_40_w40 : WordOf .Arabic := [.Fa, .Alif, .Hha, .Dhal, .Ra, .Waw, .Alif]
def v0_40_w41 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_40_w42 : WordOf .Arabic := [.Ya, .Ra, .Dal]
def v0_40_w43 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_40_w44 : WordOf .Arabic := [.Fa, .Ta, .Nun, .Ta, .Ha]
def v0_40_w45 : WordOf .Arabic := [.Fa, .Lam, .Nun]
def v0_40_w46 : WordOf .Arabic := [.Ta, .Mim, .Lam, .Kaf]
def v0_40_w47 : WordOf .Arabic := [.Lam, .Ha]
def v0_40_w48 : WordOf .Arabic := [.Mim, .Nun]
def v0_40_w49 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_40_w50 : WordOf .Arabic := [.Shin, .Ya, .Ya, .Alif]
def v0_40_w51 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Ya, .Kaf]
def v0_40_w52 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_40_w53 : WordOf .Arabic := [.Lam, .Mim]
def v0_40_w54 : WordOf .Arabic := [.Ya, .Ra, .Dal]
def v0_40_w55 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_40_w56 : WordOf .Arabic := [.Alif, .Nun]
def v0_40_w57 : WordOf .Arabic := [.Ya, .Tta, .Ha, .Ra]
def v0_40_w58 : WordOf .Arabic := [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim]
def v0_40_w59 : WordOf .Arabic := [.Lam, .Ha, .Mim]
def v0_40_w60 : WordOf .Arabic := [.Fa, .Ya]
def v0_40_w61 : WordOf .Arabic := [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif]
def v0_40_w62 : WordOf .Arabic := [.Kha, .Zay, .Ya]
def v0_40_w63 : WordOf .Arabic := [.Waw, .Lam, .Ha, .Mim]
def v0_40_w64 : WordOf .Arabic := [.Fa, .Ya]
def v0_40_w65 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha]
def v0_40_w66 : WordOf .Arabic := [.Ain, .Dhal, .Alif, .Ba]
def v0_40_w67 : WordOf .Arabic := [.Ain, .Zah, .Ya, .Mim]
def v0_40 : VerseOf .Arabic := [v0_40_w0, v0_40_w1, v0_40_w2, v0_40_w3, v0_40_w4, v0_40_w5, v0_40_w6, v0_40_w7, v0_40_w8, v0_40_w9, v0_40_w10, v0_40_w11, v0_40_w12, v0_40_w13, v0_40_w14, v0_40_w15, v0_40_w16, v0_40_w17, v0_40_w18, v0_40_w19, v0_40_w20, v0_40_w21, v0_40_w22, v0_40_w23, v0_40_w24, v0_40_w25, v0_40_w26, v0_40_w27, v0_40_w28, v0_40_w29, v0_40_w30, v0_40_w31, v0_40_w32, v0_40_w33, v0_40_w34, v0_40_w35, v0_40_w36, v0_40_w37, v0_40_w38, v0_40_w39, v0_40_w40, v0_40_w41, v0_40_w42, v0_40_w43, v0_40_w44, v0_40_w45, v0_40_w46, v0_40_w47, v0_40_w48, v0_40_w49, v0_40_w50, v0_40_w51, v0_40_w52, v0_40_w53, v0_40_w54, v0_40_w55, v0_40_w56, v0_40_w57, v0_40_w58, v0_40_w59, v0_40_w60, v0_40_w61, v0_40_w62, v0_40_w63, v0_40_w64, v0_40_w65, v0_40_w66, v0_40_w67]
theorem v0_40_pair : verseCount .Arabic v0_40 = 281 ∧ verseTotal .Arabic v0_40 = 22308 := ⟨rfl, rfl⟩

/-- 5:42 (Pym 113, 7935). -/
def v0_41 : VerseOf .Arabic := [
    [.Seen, .Mim, .Alif, .Ain, .Waw, .Nun],
    [.Lam, .Lam, .Kaf, .Dhal, .Ba],
    [.Alif, .Kaf, .Alif, .Lam, .Waw, .Nun],
    [.Lam, .Lam, .Seen, .Hha, .Ta],
    [.Fa, .Alif, .Nun],
    [.Jim, .Alif, .Alif, .Waw, .Kaf],
    [.Fa, .Alif, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Waw],
    [.Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ain, .Ra, .Dad],
    [.Ain, .Nun, .Ha, .Mim],
    [.Fa, .Lam, .Nun],
    [.Ya, .Dad, .Ra, .Waw, .Kaf],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Alif, .Nun],
    [.Hha, .Kaf, .Mim, .Ta],
    [.Fa, .Alif, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Qaf, .Seen, .Tta, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 113 ∧ verseTotal .Arabic v0_41 = 7935 := ⟨rfl, rfl⟩

/-- 5:43 (Pym 68, 3619). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Ya, .Fa],
    [.Ya, .Hha, .Kaf, .Mim, .Waw, .Nun, .Kaf],
    [.Waw, .Ain, .Nun, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ya, .Ta, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ba, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 68 ∧ verseTotal .Arabic v0_42 = 3619 := ⟨rfl, rfl⟩

/-- 5:44 (Pym 195, 12479). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ha, .Dal, .Ya],
    [.Waw, .Nun, .Waw, .Ra],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya, .Waw, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Lam, .Mim, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Dal, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Ra, .Ba, .Alif, .Nun, .Ya, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Hha, .Ba, .Alif, .Ra],
    [.Ba, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Hha, .Fa, .Zah, .Waw, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kha, .Shin, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Kha, .Shin, .Waw, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Ya],
    [.Tha, .Mim, .Nun, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Waw, .Mim, .Nun],
    [.Lam, .Mim],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 195 ∧ verseTotal .Arabic v0_43 = 12479 := ⟨rfl, rfl⟩

/-- 5:45 (Pym 140, 7178). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Ta, .Ba, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Nun, .Fa, .Seen],
    [.Ba, .Alif, .Lam, .Nun, .Fa, .Seen],
    [.Waw, .Alif, .Lam, .Ain, .Ya, .Nun],
    [.Ba, .Alif, .Lam, .Ain, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Fa],
    [.Ba, .Alif, .Lam, .Alif, .Nun, .Fa],
    [.Waw, .Alif, .Lam, .Alif, .Dhal, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Dhal, .Nun],
    [.Waw, .Alif, .Lam, .Seen, .Nun],
    [.Ba, .Alif, .Lam, .Seen, .Nun],
    [.Waw, .Alif, .Lam, .Jim, .Ra, .Waw, .Hha],
    [.Qaf, .Sad, .Alif, .Sad],
    [.Fa, .Mim, .Nun],
    [.Ta, .Sad, .Dal, .Qaf],
    [.Ba, .Ha],
    [.Fa, .Ha, .Waw],
    [.Kaf, .Fa, .Alif, .Ra, .Ha],
    [.Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Lam, .Mim],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 140 ∧ verseTotal .Arabic v0_44 = 7178 := ⟨rfl, rfl⟩

/-- 5:46 (Pym 117, 6551). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Fa, .Ya, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Tha, .Alif, .Ra, .Ha, .Mim],
    [.Ba, .Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam],
    [.Fa, .Ya, .Ha],
    [.Ha, .Dal, .Ya],
    [.Waw, .Nun, .Waw, .Ra],
    [.Waw, .Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Mim, .Waw, .Ain, .Zah, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 117 ∧ verseTotal .Arabic v0_45 = 6551 := ⟨rfl, rfl⟩

/-- 5:47 (Pym 66, 1528). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Hha, .Kaf, .Mim],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya, .Ha],
    [.Waw, .Mim, .Nun],
    [.Lam, .Mim],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 66 ∧ verseTotal .Arabic v0_46 = 1528 := ⟨rfl, rfl⟩

/-- 5:48 (Pym 228, 11292) — word-decomposed (long verse). -/
def v0_47_w0 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif]
def v0_47_w1 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Kaf]
def v0_47_w2 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_47_w3 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Hha, .Qaf]
def v0_47_w4 : WordOf .Arabic := [.Mim, .Sad, .Dal, .Qaf, .Alif]
def v0_47_w5 : WordOf .Arabic := [.Lam, .Mim, .Alif]
def v0_47_w6 : WordOf .Arabic := [.Ba, .Ya, .Nun]
def v0_47_w7 : WordOf .Arabic := [.Ya, .Dal, .Ya, .Ha]
def v0_47_w8 : WordOf .Arabic := [.Mim, .Nun]
def v0_47_w9 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_47_w10 : WordOf .Arabic := [.Waw, .Mim, .Ha, .Ya, .Mim, .Nun, .Alif]
def v0_47_w11 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha]
def v0_47_w12 : WordOf .Arabic := [.Fa, .Alif, .Hha, .Kaf, .Mim]
def v0_47_w13 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Ha, .Mim]
def v0_47_w14 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_47_w15 : WordOf .Arabic := [.Alif, .Nun, .Zay, .Lam]
def v0_47_w16 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_47_w17 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_47_w18 : WordOf .Arabic := [.Ta, .Ta, .Ba, .Ain]
def v0_47_w19 : WordOf .Arabic := [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim]
def v0_47_w20 : WordOf .Arabic := [.Ain, .Mim, .Alif]
def v0_47_w21 : WordOf .Arabic := [.Jim, .Alif, .Alif, .Kaf]
def v0_47_w22 : WordOf .Arabic := [.Mim, .Nun]
def v0_47_w23 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_47_w24 : WordOf .Arabic := [.Lam, .Kaf, .Lam]
def v0_47_w25 : WordOf .Arabic := [.Jim, .Ain, .Lam, .Nun, .Alif]
def v0_47_w26 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_47_w27 : WordOf .Arabic := [.Shin, .Ra, .Ain, .Ha]
def v0_47_w28 : WordOf .Arabic := [.Waw, .Mim, .Nun, .Ha, .Alif, .Jim, .Alif]
def v0_47_w29 : WordOf .Arabic := [.Waw, .Lam, .Waw]
def v0_47_w30 : WordOf .Arabic := [.Shin, .Alif, .Alif]
def v0_47_w31 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_47_w32 : WordOf .Arabic := [.Lam, .Jim, .Ain, .Lam, .Kaf, .Mim]
def v0_47_w33 : WordOf .Arabic := [.Alif, .Mim, .Ha]
def v0_47_w34 : WordOf .Arabic := [.Waw, .Alif, .Hha, .Dal, .Ha]
def v0_47_w35 : WordOf .Arabic := [.Waw, .Lam, .Kaf, .Nun]
def v0_47_w36 : WordOf .Arabic := [.Lam, .Ya, .Ba, .Lam, .Waw, .Kaf, .Mim]
def v0_47_w37 : WordOf .Arabic := [.Fa, .Ya]
def v0_47_w38 : WordOf .Arabic := [.Mim, .Alif]
def v0_47_w39 : WordOf .Arabic := [.Alif, .Ta, .Alif, .Kaf, .Mim]
def v0_47_w40 : WordOf .Arabic := [.Fa, .Alif, .Seen, .Ta, .Ba, .Qaf, .Waw, .Alif]
def v0_47_w41 : WordOf .Arabic := [.Alif, .Lam, .Kha, .Ya, .Ra, .Alif, .Ta]
def v0_47_w42 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_47_w43 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_47_w44 : WordOf .Arabic := [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim]
def v0_47_w45 : WordOf .Arabic := [.Jim, .Mim, .Ya, .Ain, .Alif]
def v0_47_w46 : WordOf .Arabic := [.Fa, .Ya, .Nun, .Ba, .Ya, .Kaf, .Mim]
def v0_47_w47 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_47_w48 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_47_w49 : WordOf .Arabic := [.Fa, .Ya, .Ha]
def v0_47_w50 : WordOf .Arabic := [.Ta, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
def v0_47 : VerseOf .Arabic := [v0_47_w0, v0_47_w1, v0_47_w2, v0_47_w3, v0_47_w4, v0_47_w5, v0_47_w6, v0_47_w7, v0_47_w8, v0_47_w9, v0_47_w10, v0_47_w11, v0_47_w12, v0_47_w13, v0_47_w14, v0_47_w15, v0_47_w16, v0_47_w17, v0_47_w18, v0_47_w19, v0_47_w20, v0_47_w21, v0_47_w22, v0_47_w23, v0_47_w24, v0_47_w25, v0_47_w26, v0_47_w27, v0_47_w28, v0_47_w29, v0_47_w30, v0_47_w31, v0_47_w32, v0_47_w33, v0_47_w34, v0_47_w35, v0_47_w36, v0_47_w37, v0_47_w38, v0_47_w39, v0_47_w40, v0_47_w41, v0_47_w42, v0_47_w43, v0_47_w44, v0_47_w45, v0_47_w46, v0_47_w47, v0_47_w48, v0_47_w49, v0_47_w50]
theorem v0_47_pair : verseCount .Arabic v0_47 = 228 ∧ verseTotal .Arabic v0_47 = 11292 := ⟨rfl, rfl⟩

/-- 5:49 (Pym 136, 8632). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Alif, .Hha, .Dhal, .Ra, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Fa, .Ta, .Nun, .Waw, .Kaf],
    [.Ain, .Nun],
    [.Ba, .Ain, .Dad],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Ba, .Ba, .Ain, .Dad],
    [.Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 136 ∧ verseTotal .Arabic v0_48 = 8632 := ⟨rfl, rfl⟩

/-- 5:50 (Pym 45, 2140). -/
def v0_49 : VerseOf .Arabic := [
    [.Alif, .Fa, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Ha],
    [.Ya, .Ba, .Ghain, .Waw, .Nun],
    [.Waw, .Mim, .Nun],
    [.Alif, .Hha, .Seen, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 45 ∧ verseTotal .Arabic v0_49 = 2140 := ⟨rfl, rfl⟩

/-- 5:51 (Pym 104, 7810). -/
def v0_50 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Waw, .Dal],
    [.Waw, .Alif, .Lam, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Ba, .Ain, .Dad],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Waw, .Lam, .Ha, .Mim],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Fa, .Alif, .Nun, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 104 ∧ verseTotal .Arabic v0_50 = 7810 := ⟨rfl, rfl⟩

/-- 5:52 (Pym 116, 8155). -/
def v0_51 : VerseOf .Arabic := [
    [.Fa, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Ya, .Seen, .Alif, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Nun, .Kha, .Shin, .Ya],
    [.Alif, .Nun],
    [.Ta, .Sad, .Ya, .Ba, .Nun, .Alif],
    [.Dal, .Alif, .Ya, .Ra, .Ha],
    [.Fa, .Ain, .Seen, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ba, .Alif, .Lam, .Fa, .Ta, .Hha],
    [.Alif, .Waw],
    [.Alif, .Mim, .Ra],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Ha],
    [.Fa, .Ya, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Seen, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Nun, .Alif, .Dal, .Mim, .Ya, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 116 ∧ verseTotal .Arabic v0_51 = 8155 := ⟨rfl, rfl⟩

/-- 5:53 (Pym 80, 4322). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Qaf, .Seen, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ha, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Mim, .Ain, .Kaf, .Mim],
    [.Hha, .Ba, .Tta, .Ta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 80 ∧ verseTotal .Arabic v0_52 = 4322 := ⟨rfl, rfl⟩

/-- 5:54 (Pym 158, 8832). -/
def v0_53 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ya, .Ra, .Ta, .Dal],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ain, .Nun],
    [.Dal, .Ya, .Nun, .Ha],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Alif, .Ta, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Qaf, .Waw, .Mim],
    [.Ya, .Hha, .Ba, .Ha, .Mim],
    [.Waw, .Ya, .Hha, .Ba, .Waw, .Nun, .Ha],
    [.Alif, .Dhal, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Ain, .Zay, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ya, .Jim, .Alif, .Ha, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Lam, .Waw, .Mim, .Ha],
    [.Lam, .Alif, .Ya, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Ta, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 158 ∧ verseTotal .Arabic v0_53 = 8832 := ⟨rfl, rfl⟩

/-- 5:55 (Pym 68, 3570). -/
def v0_54 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Waw, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Ya, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Ya, .Waw, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ra, .Alif, .Kaf, .Ain, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 68 ∧ verseTotal .Arabic v0_54 = 3570 := ⟨rfl, rfl⟩

/-- 5:56 (Pym 48, 3189). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Hha, .Zay, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Alif, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 48 ∧ verseTotal .Arabic v0_55 = 3189 := ⟨rfl, rfl⟩

/-- 5:57 (Pym 109, 9561). -/
def v0_56 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Dal, .Ya, .Nun, .Kaf, .Mim],
    [.Ha, .Zay, .Waw, .Alif],
    [.Waw, .Lam, .Ain, .Ba, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 109 ∧ verseTotal .Arabic v0_56 = 9561 := ⟨rfl, rfl⟩

/-- 5:58 (Pym 54, 4543). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Nun, .Alif, .Dal, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Ha, .Alif],
    [.Ha, .Zay, .Waw, .Alif],
    [.Waw, .Lam, .Ain, .Ba, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 54 ∧ verseTotal .Arabic v0_57 = 4543 := ⟨rfl, rfl⟩

/-- 5:59 (Pym 77, 3365). -/
def v0_58 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ha, .Lam],
    [.Ta, .Nun, .Qaf, .Mim, .Waw, .Nun],
    [.Mim, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Kaf, .Mim],
    [.Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 77 ∧ verseTotal .Arabic v0_58 = 3365 := ⟨rfl, rfl⟩

/-- 5:60 (Pym 110, 9462). -/
def v0_59 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Lam],
    [.Alif, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Shin, .Ra],
    [.Mim, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Tha, .Waw, .Ba, .Ha],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Lam, .Ain, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ghain, .Dad, .Ba],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Jim, .Ain, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Qaf, .Ra, .Dal, .Ha],
    [.Waw, .Alif, .Lam, .Kha, .Nun, .Alif, .Zay, .Ya, .Ra],
    [.Waw, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Tta, .Alif, .Ghain, .Waw, .Ta],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Shin, .Ra],
    [.Mim, .Kaf, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Dad, .Lam],
    [.Ain, .Nun],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 110 ∧ verseTotal .Arabic v0_59 = 9462 := ⟨rfl, rfl⟩

/-- 5:61 (Pym 68, 3925). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Waw, .Kaf, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Qaf, .Dal],
    [.Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Waw, .Ha, .Mim],
    [.Qaf, .Dal],
    [.Kha, .Ra, .Jim, .Waw, .Alif],
    [.Ba, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Ta, .Mim, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 68 ∧ verseTotal .Arabic v0_60 = 3925 := ⟨rfl, rfl⟩

/-- 5:62 (Pym 63, 3737). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Ya],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ya, .Seen, .Alif, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Alif, .Lam, .Ain, .Dal, .Waw, .Alif, .Nun],
    [.Waw, .Alif, .Kaf, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Hha, .Ta],
    [.Lam, .Ba, .Ya, .Seen],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 63 ∧ verseTotal .Arabic v0_61 = 3737 := ⟨rfl, rfl⟩

/-- 5:63 (Pym 67, 2748). -/
def v0_62 : VerseOf .Arabic := [
    [.Lam, .Waw, .Lam, .Alif],
    [.Ya, .Nun, .Ha, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Ba, .Alif, .Nun, .Ya, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Hha, .Ba, .Alif, .Ra],
    [.Ain, .Nun],
    [.Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Alif, .Kaf, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Hha, .Ta],
    [.Lam, .Ba, .Ya, .Seen],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Sad, .Nun, .Ain, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 67 ∧ verseTotal .Arabic v0_62 = 2748 := ⟨rfl, rfl⟩

/-- 5:64 (Pym 218, 13082) — word-decomposed (long verse). -/
def v0_63_w0 : WordOf .Arabic := [.Waw, .Qaf, .Alif, .Lam, .Ta]
def v0_63_w1 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Ha, .Waw, .Dal]
def v0_63_w2 : WordOf .Arabic := [.Ya, .Dal]
def v0_63_w3 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_63_w4 : WordOf .Arabic := [.Mim, .Ghain, .Lam, .Waw, .Lam, .Ha]
def v0_63_w5 : WordOf .Arabic := [.Ghain, .Lam, .Ta]
def v0_63_w6 : WordOf .Arabic := [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim]
def v0_63_w7 : WordOf .Arabic := [.Waw, .Lam, .Ain, .Nun, .Waw, .Alif]
def v0_63_w8 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_63_w9 : WordOf .Arabic := [.Qaf, .Alif, .Lam, .Waw, .Alif]
def v0_63_w10 : WordOf .Arabic := [.Ba, .Lam]
def v0_63_w11 : WordOf .Arabic := [.Ya, .Dal, .Alif, .Ha]
def v0_63_w12 : WordOf .Arabic := [.Mim, .Ba, .Seen, .Waw, .Tta, .Ta, .Alif, .Nun]
def v0_63_w13 : WordOf .Arabic := [.Ya, .Nun, .Fa, .Qaf]
def v0_63_w14 : WordOf .Arabic := [.Kaf, .Ya, .Fa]
def v0_63_w15 : WordOf .Arabic := [.Ya, .Shin, .Alif, .Alif]
def v0_63_w16 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Zay, .Ya, .Dal, .Nun]
def v0_63_w17 : WordOf .Arabic := [.Kaf, .Tha, .Ya, .Ra, .Alif]
def v0_63_w18 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim]
def v0_63_w19 : WordOf .Arabic := [.Mim, .Alif]
def v0_63_w20 : WordOf .Arabic := [.Alif, .Nun, .Zay, .Lam]
def v0_63_w21 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Kaf]
def v0_63_w22 : WordOf .Arabic := [.Mim, .Nun]
def v0_63_w23 : WordOf .Arabic := [.Ra, .Ba, .Kaf]
def v0_63_w24 : WordOf .Arabic := [.Tta, .Ghain, .Ya, .Alif, .Nun, .Alif]
def v0_63_w25 : WordOf .Arabic := [.Waw, .Kaf, .Fa, .Ra, .Alif]
def v0_63_w26 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Qaf, .Ya, .Nun, .Alif]
def v0_63_w27 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Ha, .Mim]
def v0_63_w28 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Dal, .Alif, .Waw, .Ha]
def v0_63_w29 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ba, .Ghain, .Dad, .Alif, .Alif]
def v0_63_w30 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_63_w31 : WordOf .Arabic := [.Ya, .Waw, .Mim]
def v0_63_w32 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha]
def v0_63_w33 : WordOf .Arabic := [.Kaf, .Lam, .Mim, .Alif]
def v0_63_w34 : WordOf .Arabic := [.Alif, .Waw, .Qaf, .Dal, .Waw, .Alif]
def v0_63_w35 : WordOf .Arabic := [.Nun, .Alif, .Ra, .Alif]
def v0_63_w36 : WordOf .Arabic := [.Lam, .Lam, .Hha, .Ra, .Ba]
def v0_63_w37 : WordOf .Arabic := [.Alif, .Tta, .Fa, .Alif, .Ha, .Alif]
def v0_63_w38 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_63_w39 : WordOf .Arabic := [.Waw, .Ya, .Seen, .Ain, .Waw, .Nun]
def v0_63_w40 : WordOf .Arabic := [.Fa, .Ya]
def v0_63_w41 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ra, .Dad]
def v0_63_w42 : WordOf .Arabic := [.Fa, .Seen, .Alif, .Dal, .Alif]
def v0_63_w43 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_63_w44 : WordOf .Arabic := [.Lam, .Alif]
def v0_63_w45 : WordOf .Arabic := [.Ya, .Hha, .Ba]
def v0_63_w46 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
def v0_63 : VerseOf .Arabic := [v0_63_w0, v0_63_w1, v0_63_w2, v0_63_w3, v0_63_w4, v0_63_w5, v0_63_w6, v0_63_w7, v0_63_w8, v0_63_w9, v0_63_w10, v0_63_w11, v0_63_w12, v0_63_w13, v0_63_w14, v0_63_w15, v0_63_w16, v0_63_w17, v0_63_w18, v0_63_w19, v0_63_w20, v0_63_w21, v0_63_w22, v0_63_w23, v0_63_w24, v0_63_w25, v0_63_w26, v0_63_w27, v0_63_w28, v0_63_w29, v0_63_w30, v0_63_w31, v0_63_w32, v0_63_w33, v0_63_w34, v0_63_w35, v0_63_w36, v0_63_w37, v0_63_w38, v0_63_w39, v0_63_w40, v0_63_w41, v0_63_w42, v0_63_w43, v0_63_w44, v0_63_w45, v0_63_w46]
theorem v0_63_pair : verseCount .Arabic v0_63 = 218 ∧ verseTotal .Arabic v0_63 = 13082 := ⟨rfl, rfl⟩

/-- 5:65 (Pym 62, 3689). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Lam, .Kaf, .Fa, .Ra, .Nun, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Lam, .Alif, .Dal, .Kha, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 62 ∧ verseTotal .Arabic v0_64 = 3689 := ⟨rfl, rfl⟩

/-- 5:66 (Pym 104, 5211). -/
def v0_65 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ta, .Hha, .Ta],
    [.Alif, .Ra, .Jim, .Lam, .Ha, .Mim],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Ha],
    [.Mim, .Qaf, .Ta, .Sad, .Dal, .Ha],
    [.Waw, .Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 104 ∧ verseTotal .Arabic v0_65 = 5211 := ⟨rfl, rfl⟩

/-- 5:67 (Pym 94, 6125). -/
def v0_66 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ba, .Lam, .Ghain],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Fa, .Ain, .Lam],
    [.Fa, .Mim, .Alif],
    [.Ba, .Lam, .Ghain, .Ta],
    [.Ra, .Seen, .Alif, .Lam, .Ta, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Sad, .Mim, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 94 ∧ verseTotal .Arabic v0_66 = 6125 := ⟨rfl, rfl⟩

/-- 5:68 (Pym 129, 8033). -/
def v0_67 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Seen, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ta, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Lam, .Ya, .Zay, .Ya, .Dal, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Tta, .Ghain, .Ya, .Alif, .Nun, .Alif],
    [.Waw, .Kaf, .Fa, .Ra, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Alif, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 129 ∧ verseTotal .Arabic v0_67 = 8033 := ⟨rfl, rfl⟩

/-- 5:69 (Pym 92, 4953). -/
def v0_68 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Dal, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Ba, .Ya, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 92 ∧ verseTotal .Arabic v0_68 = 4953 := ⟨rfl, rfl⟩

/-- 5:70 (Pym 89, 6517). -/
def v0_69 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Ya, .Tha, .Alif, .Qaf],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Waw, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Alif],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Ba, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ha, .Waw, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Waw, .Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Ya, .Qaf, .Ta, .Lam, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 89 ∧ verseTotal .Arabic v0_69 = 6517 := ⟨rfl, rfl⟩

/-- 5:71 (Pym 78, 4918). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Hha, .Seen, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Fa, .Ta, .Nun, .Ha],
    [.Fa, .Ain, .Mim, .Waw, .Alif],
    [.Waw, .Sad, .Mim, .Waw, .Alif],
    [.Tha, .Mim],
    [.Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Tha, .Mim],
    [.Ain, .Mim, .Waw, .Alif],
    [.Waw, .Sad, .Mim, .Waw, .Alif],
    [.Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Sad, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 78 ∧ verseTotal .Arabic v0_70 = 4918 := ⟨rfl, rfl⟩

/-- 5:72 (Pym 139, 6641). -/
def v0_71 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Fa, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Ya],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Ra, .Kaf],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Hha, .Ra, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Mim, .Alif],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Nun, .Sad, .Alif, .Ra]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 139 ∧ verseTotal .Arabic v0_71 = 6641 := ⟨rfl, rfl⟩

/-- 5:73 (Pym 96, 6996). -/
def v0_72 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Fa, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Alif, .Lam, .Tha],
    [.Tha, .Lam, .Alif, .Tha, .Ha],
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Waw, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Nun, .Ta, .Ha, .Waw, .Alif],
    [.Ain, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Ya, .Mim, .Seen, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 96 ∧ verseTotal .Arabic v0_72 = 6996 := ⟨rfl, rfl⟩

/-- 5:74 (Pym 40, 4126). -/
def v0_73 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Ta, .Waw, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Nun, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 40 ∧ verseTotal .Arabic v0_73 = 4126 := ⟨rfl, rfl⟩

/-- 5:75 (Pym 98, 6954). -/
def v0_74 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ra, .Seen, .Waw, .Lam],
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Waw, .Alif, .Mim, .Ha],
    [.Sad, .Dal, .Ya, .Qaf, .Ha],
    [.Kaf, .Alif, .Nun, .Alif],
    [.Ya, .Alif, .Kaf, .Lam, .Alif, .Nun],
    [.Alif, .Lam, .Tta, .Ain, .Alif, .Mim],
    [.Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Nun, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Tha, .Mim],
    [.Alif, .Nun, .Zah, .Ra],
    [.Alif, .Nun, .Ya],
    [.Ya, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 98 ∧ verseTotal .Arabic v0_74 = 6954 := ⟨rfl, rfl⟩

/-- 5:76 (Pym 58, 2855). -/
def v0_75 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf],
    [.Lam, .Kaf, .Mim],
    [.Dad, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Fa, .Ain, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 58 ∧ verseTotal .Arabic v0_75 = 2855 := ⟨rfl, rfl⟩

/-- 5:77 (Pym 90, 8640). -/
def v0_76 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Alif],
    [.Ta, .Ghain, .Lam, .Waw, .Alif],
    [.Fa, .Ya],
    [.Dal, .Ya, .Nun, .Kaf, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Ha, .Waw, .Alif, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Qaf, .Dal],
    [.Dad, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Alif, .Dad, .Lam, .Waw, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Dad, .Lam, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 90 ∧ verseTotal .Arabic v0_76 = 8640 := ⟨rfl, rfl⟩

/-- 5:78 (Pym 71, 4067). -/
def v0_77 : VerseOf .Arabic := [
    [.Lam, .Ain, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Ain, .Lam, .Ya],
    [.Lam, .Seen, .Alif, .Nun],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Waw, .Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Mim, .Alif],
    [.Ain, .Sad, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 71 ∧ verseTotal .Arabic v0_77 = 4067 := ⟨rfl, rfl⟩

/-- 5:79 (Pym 42, 1719). -/
def v0_78 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ta, .Nun, .Alif, .Ha, .Waw, .Nun],
    [.Ain, .Nun],
    [.Mim, .Nun, .Kaf, .Ra],
    [.Fa, .Ain, .Lam, .Waw, .Ha],
    [.Lam, .Ba, .Ya, .Seen],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 42 ∧ verseTotal .Arabic v0_78 = 1719 := ⟨rfl, rfl⟩

/-- 5:80 (Pym 78, 6651). -/
def v0_79 : VerseOf .Arabic := [
    [.Ta, .Ra, .Ya],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ya, .Ta, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Ba, .Ya, .Seen],
    [.Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Nun],
    [.Seen, .Kha, .Tta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ha, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 78 ∧ verseTotal .Arabic v0_79 = 6651 := ⟨rfl, rfl⟩

/-- 5:81 (Pym 70, 3741). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Ba, .Ya],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Alif],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 70 ∧ verseTotal .Arabic v0_80 = 3741 := ⟨rfl, rfl⟩

/-- 5:82 (Pym 128, 8839). -/
def v0_81 : VerseOf .Arabic := [
    [.Lam, .Ta, .Jim, .Dal, .Nun],
    [.Alif, .Shin, .Dal],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Dal, .Alif, .Waw, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Waw, .Dal],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Waw, .Lam, .Ta, .Jim, .Dal, .Nun],
    [.Alif, .Qaf, .Ra, .Ba, .Ha, .Mim],
    [.Mim, .Waw, .Dal, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Nun, .Sad, .Alif, .Ra, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun],
    [.Mim, .Nun, .Ha, .Mim],
    [.Qaf, .Seen, .Ya, .Seen, .Ya, .Nun],
    [.Waw, .Ra, .Ha, .Ba, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 128 ∧ verseTotal .Arabic v0_81 = 8839 := ⟨rfl, rfl⟩

/-- 5:83 (Pym 89, 5972). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Seen, .Mim, .Ain, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ta, .Ra, .Ya],
    [.Alif, .Ain, .Ya, .Nun, .Ha, .Mim],
    [.Ta, .Fa, .Ya, .Dad],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dal, .Mim, .Ain],
    [.Mim, .Mim, .Alif],
    [.Ain, .Ra, .Fa, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Fa, .Alif, .Kaf, .Ta, .Ba, .Nun, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Shin, .Alif, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 89 ∧ verseTotal .Arabic v0_82 = 5972 := ⟨rfl, rfl⟩

/-- 5:84 (Pym 63, 2386). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Nun, .Alif],
    [.Lam, .Alif],
    [.Nun, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Nun, .Tta, .Mim, .Ain],
    [.Alif, .Nun],
    [.Ya, .Dal, .Kha, .Lam, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 63 ∧ verseTotal .Arabic v0_83 = 2386 := ⟨rfl, rfl⟩

/-- 5:85 (Pym 67, 4943). -/
def v0_84 : VerseOf .Arabic := [
    [.Fa, .Alif, .Tha, .Alif, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 67 ∧ verseTotal .Arabic v0_84 = 4943 := ⟨rfl, rfl⟩

/-- 5:86 (Pym 40, 2565). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 40 ∧ verseTotal .Arabic v0_85 = 2565 := ⟨rfl, rfl⟩

/-- 5:87 (Pym 69, 3952). -/
def v0_86 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Hha, .Ra, .Mim, .Waw, .Alif],
    [.Tta, .Ya, .Ba, .Alif, .Ta],
    [.Mim, .Alif],
    [.Alif, .Hha, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Ta, .Dal, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Ain, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 69 ∧ verseTotal .Arabic v0_86 = 3952 := ⟨rfl, rfl⟩

/-- 5:88 (Pym 52, 2680). -/
def v0_87 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Lam, .Alif, .Lam, .Alif],
    [.Tta, .Ya, .Ba, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 52 ∧ verseTotal .Arabic v0_87 = 2680 := ⟨rfl, rfl⟩

/-- 5:89 (Pym 205, 17078) — word-decomposed (long verse). -/
def v0_88_w0 : WordOf .Arabic := [.Lam, .Alif]
def v0_88_w1 : WordOf .Arabic := [.Ya, .Waw, .Alif, .Kha, .Dhal, .Kaf, .Mim]
def v0_88_w2 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_88_w3 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Lam, .Ghain, .Waw]
def v0_88_w4 : WordOf .Arabic := [.Fa, .Ya]
def v0_88_w5 : WordOf .Arabic := [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim]
def v0_88_w6 : WordOf .Arabic := [.Waw, .Lam, .Kaf, .Nun]
def v0_88_w7 : WordOf .Arabic := [.Ya, .Waw, .Alif, .Kha, .Dhal, .Kaf, .Mim]
def v0_88_w8 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_88_w9 : WordOf .Arabic := [.Ain, .Qaf, .Dal, .Ta, .Mim]
def v0_88_w10 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun]
def v0_88_w11 : WordOf .Arabic := [.Fa, .Kaf, .Fa, .Alif, .Ra, .Ta, .Ha]
def v0_88_w12 : WordOf .Arabic := [.Alif, .Tta, .Ain, .Alif, .Mim]
def v0_88_w13 : WordOf .Arabic := [.Ain, .Shin, .Ra, .Ha]
def v0_88_w14 : WordOf .Arabic := [.Mim, .Seen, .Alif, .Kaf, .Ya, .Nun]
def v0_88_w15 : WordOf .Arabic := [.Mim, .Nun]
def v0_88_w16 : WordOf .Arabic := [.Alif, .Waw, .Seen, .Tta]
def v0_88_w17 : WordOf .Arabic := [.Mim, .Alif]
def v0_88_w18 : WordOf .Arabic := [.Ta, .Tta, .Ain, .Mim, .Waw, .Nun]
def v0_88_w19 : WordOf .Arabic := [.Alif, .Ha, .Lam, .Ya, .Kaf, .Mim]
def v0_88_w20 : WordOf .Arabic := [.Alif, .Waw]
def v0_88_w21 : WordOf .Arabic := [.Kaf, .Seen, .Waw, .Ta, .Ha, .Mim]
def v0_88_w22 : WordOf .Arabic := [.Alif, .Waw]
def v0_88_w23 : WordOf .Arabic := [.Ta, .Hha, .Ra, .Ya, .Ra]
def v0_88_w24 : WordOf .Arabic := [.Ra, .Qaf, .Ba, .Ha]
def v0_88_w25 : WordOf .Arabic := [.Fa, .Mim, .Nun]
def v0_88_w26 : WordOf .Arabic := [.Lam, .Mim]
def v0_88_w27 : WordOf .Arabic := [.Ya, .Jim, .Dal]
def v0_88_w28 : WordOf .Arabic := [.Fa, .Sad, .Ya, .Alif, .Mim]
def v0_88_w29 : WordOf .Arabic := [.Tha, .Lam, .Alif, .Tha, .Ha]
def v0_88_w30 : WordOf .Arabic := [.Alif, .Ya, .Alif, .Mim]
def v0_88_w31 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_88_w32 : WordOf .Arabic := [.Kaf, .Fa, .Alif, .Ra, .Ha]
def v0_88_w33 : WordOf .Arabic := [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim]
def v0_88_w34 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_88_w35 : WordOf .Arabic := [.Hha, .Lam, .Fa, .Ta, .Mim]
def v0_88_w36 : WordOf .Arabic := [.Waw, .Alif, .Hha, .Fa, .Zah, .Waw, .Alif]
def v0_88_w37 : WordOf .Arabic := [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim]
def v0_88_w38 : WordOf .Arabic := [.Kaf, .Dhal, .Lam, .Kaf]
def v0_88_w39 : WordOf .Arabic := [.Ya, .Ba, .Ya, .Nun]
def v0_88_w40 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_88_w41 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_88_w42 : WordOf .Arabic := [.Alif, .Ya, .Alif, .Ta, .Ha]
def v0_88_w43 : WordOf .Arabic := [.Lam, .Ain, .Lam, .Kaf, .Mim]
def v0_88_w44 : WordOf .Arabic := [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
def v0_88 : VerseOf .Arabic := [v0_88_w0, v0_88_w1, v0_88_w2, v0_88_w3, v0_88_w4, v0_88_w5, v0_88_w6, v0_88_w7, v0_88_w8, v0_88_w9, v0_88_w10, v0_88_w11, v0_88_w12, v0_88_w13, v0_88_w14, v0_88_w15, v0_88_w16, v0_88_w17, v0_88_w18, v0_88_w19, v0_88_w20, v0_88_w21, v0_88_w22, v0_88_w23, v0_88_w24, v0_88_w25, v0_88_w26, v0_88_w27, v0_88_w28, v0_88_w29, v0_88_w30, v0_88_w31, v0_88_w32, v0_88_w33, v0_88_w34, v0_88_w35, v0_88_w36, v0_88_w37, v0_88_w38, v0_88_w39, v0_88_w40, v0_88_w41, v0_88_w42, v0_88_w43, v0_88_w44]
theorem v0_88_pair : verseCount .Arabic v0_88 = 205 ∧ verseTotal .Arabic v0_88 = 17078 := ⟨rfl, rfl⟩

/-- 5:90 (Pym 82, 4729). -/
def v0_89 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Kha, .Mim, .Ra],
    [.Waw, .Alif, .Lam, .Mim, .Ya, .Seen, .Ra],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Sad, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Alif, .Zay, .Lam, .Alif, .Mim],
    [.Ra, .Jim, .Seen],
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Fa, .Alif, .Jim, .Ta, .Nun, .Ba, .Waw, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 82 ∧ verseTotal .Arabic v0_89 = 4729 := ⟨rfl, rfl⟩

/-- 5:91 (Pym 92, 7058). -/
def v0_90 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun],
    [.Ya, .Waw, .Qaf, .Ain],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Ain, .Dal, .Alif, .Waw, .Ha],
    [.Waw, .Alif, .Lam, .Ba, .Ghain, .Dad, .Alif, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Mim, .Ra],
    [.Waw, .Alif, .Lam, .Mim, .Ya, .Seen, .Ra],
    [.Waw, .Ya, .Sad, .Dal, .Kaf, .Mim],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Fa, .Ha, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Nun, .Ta, .Ha, .Waw, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 92 ∧ verseTotal .Arabic v0_90 = 7058 := ⟨rfl, rfl⟩

/-- 5:92 (Pym 72, 4512). -/
def v0_91 : VerseOf .Arabic := [
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Alif, .Hha, .Dhal, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Ya, .Ta, .Mim],
    [.Fa, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Seen, .Waw, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 72 ∧ verseTotal .Arabic v0_91 = 4512 := ⟨rfl, rfl⟩

/-- 5:93 (Pym 116, 6874). -/
def v0_92 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Jim, .Nun, .Alif, .Hha],
    [.Fa, .Ya, .Mim, .Alif],
    [.Tta, .Ain, .Mim, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Waw, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Tha, .Mim],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Waw, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Tha, .Mim],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Waw, .Alif, .Hha, .Seen, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 116 ∧ verseTotal .Arabic v0_92 = 6874 := ⟨rfl, rfl⟩

/-- 5:94 (Pym 104, 7122). -/
def v0_93 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Ya, .Ba, .Lam, .Waw, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Shin, .Ya, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Ya, .Dal],
    [.Ta, .Nun, .Alif, .Lam, .Ha],
    [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Waw, .Ra, .Mim, .Alif, .Hha, .Kaf, .Mim],
    [.Lam, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ya, .Kha, .Alif, .Fa, .Ha],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Fa, .Mim, .Nun],
    [.Alif, .Ain, .Ta, .Dal, .Ya],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Lam, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 104 ∧ verseTotal .Arabic v0_93 = 7122 := ⟨rfl, rfl⟩

/-- 5:95 (Pym 196, 13564). -/
def v0_94 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Ya, .Dal],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Hha, .Ra, .Mim],
    [.Waw, .Mim, .Nun],
    [.Qaf, .Ta, .Lam, .Ha],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Ta, .Ain, .Mim, .Dal, .Alif],
    [.Fa, .Jim, .Zay, .Alif, .Alif],
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Qaf, .Ta, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Ain, .Mim],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Dhal, .Waw, .Alif],
    [.Ain, .Dal, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ha, .Dal, .Ya, .Alif],
    [.Ba, .Alif, .Lam, .Ghain],
    [.Alif, .Lam, .Kaf, .Ain, .Ba, .Ha],
    [.Alif, .Waw],
    [.Kaf, .Fa, .Alif, .Ra, .Ha],
    [.Tta, .Ain, .Alif, .Mim],
    [.Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Alif, .Waw],
    [.Ain, .Dal, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Sad, .Ya, .Alif, .Mim, .Alif],
    [.Lam, .Ya, .Dhal, .Waw, .Qaf],
    [.Waw, .Ba, .Alif, .Lam],
    [.Alif, .Mim, .Ra, .Ha],
    [.Ain, .Fa, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Mim, .Alif],
    [.Seen, .Lam, .Fa],
    [.Waw, .Mim, .Nun],
    [.Ain, .Alif, .Dal],
    [.Fa, .Ya, .Nun, .Ta, .Qaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Dhal, .Waw],
    [.Alif, .Nun, .Ta, .Qaf, .Alif, .Mim]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 196 ∧ verseTotal .Arabic v0_94 = 13564 := ⟨rfl, rfl⟩

/-- 5:96 (Pym 86, 5415). -/
def v0_95 : VerseOf .Arabic := [
    [.Alif, .Hha, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Sad, .Ya, .Dal],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Waw, .Tta, .Ain, .Alif, .Mim, .Ha],
    [.Mim, .Ta, .Alif, .Ain, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Lam, .Seen, .Ya, .Alif, .Ra, .Ha],
    [.Waw, .Hha, .Ra, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Sad, .Ya, .Dal],
    [.Alif, .Lam, .Ba, .Ra],
    [.Mim, .Alif],
    [.Dal, .Mim, .Ta, .Mim],
    [.Hha, .Ra, .Mim, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 86 ∧ verseTotal .Arabic v0_95 = 5415 := ⟨rfl, rfl⟩

/-- 5:97 (Pym 119, 6472). -/
def v0_96 : VerseOf .Arabic := [
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Ain, .Ba, .Ha],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Qaf, .Ya, .Alif, .Mim, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Ra],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Waw, .Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Alif, .Lam, .Qaf, .Lam, .Alif, .Ya, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Ta, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 119 ∧ verseTotal .Arabic v0_96 = 6472 := ⟨rfl, rfl⟩

/-- 5:98 (Pym 37, 2454). -/
def v0_97 : VerseOf .Arabic := [
    [.Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 37 ∧ verseTotal .Arabic v0_97 = 2454 := ⟨rfl, rfl⟩

/-- 5:99 (Pym 45, 3262). -/
def v0_98 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Ba, .Dal, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Kaf, .Ta, .Mim, .Waw, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 45 ∧ verseTotal .Arabic v0_98 = 3262 := ⟨rfl, rfl⟩

/-- 5:100 (Pym 73, 5397). -/
def v0_99 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Tha],
    [.Waw, .Alif, .Lam, .Tta, .Ya, .Ba],
    [.Waw, .Lam, .Waw],
    [.Alif, .Ain, .Jim, .Ba, .Kaf],
    [.Kaf, .Tha, .Ra, .Ha],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Tha],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 73 ∧ verseTotal .Arabic v0_99 = 5397 := ⟨rfl, rfl⟩

/-- 5:101 (Pym 100, 6465). -/
def v0_100 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Seen, .Alif, .Lam, .Waw, .Alif],
    [.Ain, .Nun],
    [.Alif, .Shin, .Ya, .Alif, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ba, .Dal],
    [.Lam, .Kaf, .Mim],
    [.Ta, .Seen, .Waw, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Seen, .Alif, .Lam, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Hha, .Ya, .Nun],
    [.Ya, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Ta, .Ba, .Dal],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Fa, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Hha, .Lam, .Ya, .Mim]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 100 ∧ verseTotal .Arabic v0_100 = 6465 := ⟨rfl, rfl⟩

/-- 5:102 (Pym 34, 1646). -/
def v0_101 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Seen, .Alif, .Lam, .Ha, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 34 ∧ verseTotal .Arabic v0_101 = 1646 := ⟨rfl, rfl⟩

/-- 5:103 (Pym 85, 4852). -/
def v0_102 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Hha, .Ya, .Ra, .Ha],
    [.Waw, .Lam, .Alif],
    [.Seen, .Alif, .Ya, .Ba, .Ha],
    [.Waw, .Lam, .Alif],
    [.Waw, .Sad, .Ya, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Hha, .Alif, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Waw, .Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 85 ∧ verseTotal .Arabic v0_102 = 4852 := ⟨rfl, rfl⟩

/-- 5:104 (Pym 100, 3815). -/
def v0_103 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Ta, .Ain, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Hha, .Seen, .Ba, .Nun, .Alif],
    [.Mim, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Ba, .Alif, .Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 100 ∧ verseTotal .Arabic v0_103 = 3815 := ⟨rfl, rfl⟩

/-- 5:105 (Pym 86, 6886). -/
def v0_104 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ya, .Dad, .Ra, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dad, .Lam],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Ha, .Ta, .Dal, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Fa, .Ya, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 86 ∧ verseTotal .Arabic v0_104 = 6886 := ⟨rfl, rfl⟩

/-- 5:106 (Pym 213, 19517) — word-decomposed (long verse). -/
def v0_105_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_105_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_105_w2 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_105_w3 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_105_w4 : WordOf .Arabic := [.Shin, .Ha, .Alif, .Dal, .Ha]
def v0_105_w5 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Kaf, .Mim]
def v0_105_w6 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_105_w7 : WordOf .Arabic := [.Hha, .Dad, .Ra]
def v0_105_w8 : WordOf .Arabic := [.Alif, .Hha, .Dal, .Kaf, .Mim]
def v0_105_w9 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Ta]
def v0_105_w10 : WordOf .Arabic := [.Hha, .Ya, .Nun]
def v0_105_w11 : WordOf .Arabic := [.Alif, .Lam, .Waw, .Sad, .Ya, .Ha]
def v0_105_w12 : WordOf .Arabic := [.Alif, .Tha, .Nun, .Alif, .Nun]
def v0_105_w13 : WordOf .Arabic := [.Dhal, .Waw, .Alif]
def v0_105_w14 : WordOf .Arabic := [.Ain, .Dal, .Lam]
def v0_105_w15 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_105_w16 : WordOf .Arabic := [.Alif, .Waw]
def v0_105_w17 : WordOf .Arabic := [.Alif, .Kha, .Ra, .Alif, .Nun]
def v0_105_w18 : WordOf .Arabic := [.Mim, .Nun]
def v0_105_w19 : WordOf .Arabic := [.Ghain, .Ya, .Ra, .Kaf, .Mim]
def v0_105_w20 : WordOf .Arabic := [.Alif, .Nun]
def v0_105_w21 : WordOf .Arabic := [.Alif, .Nun, .Ta, .Mim]
def v0_105_w22 : WordOf .Arabic := [.Dad, .Ra, .Ba, .Ta, .Mim]
def v0_105_w23 : WordOf .Arabic := [.Fa, .Ya]
def v0_105_w24 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ra, .Dad]
def v0_105_w25 : WordOf .Arabic := [.Fa, .Alif, .Sad, .Alif, .Ba, .Ta, .Kaf, .Mim]
def v0_105_w26 : WordOf .Arabic := [.Mim, .Sad, .Ya, .Ba, .Ha]
def v0_105_w27 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Ta]
def v0_105_w28 : WordOf .Arabic := [.Ta, .Hha, .Ba, .Seen, .Waw, .Nun, .Ha, .Mim, .Alif]
def v0_105_w29 : WordOf .Arabic := [.Mim, .Nun]
def v0_105_w30 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_105_w31 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha]
def v0_105_w32 : WordOf .Arabic := [.Fa, .Ya, .Qaf, .Seen, .Mim, .Alif, .Nun]
def v0_105_w33 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Lam, .Ha]
def v0_105_w34 : WordOf .Arabic := [.Alif, .Nun]
def v0_105_w35 : WordOf .Arabic := [.Alif, .Ra, .Ta, .Ba, .Ta, .Mim]
def v0_105_w36 : WordOf .Arabic := [.Lam, .Alif]
def v0_105_w37 : WordOf .Arabic := [.Nun, .Shin, .Ta, .Ra, .Ya]
def v0_105_w38 : WordOf .Arabic := [.Ba, .Ha]
def v0_105_w39 : WordOf .Arabic := [.Tha, .Mim, .Nun, .Alif]
def v0_105_w40 : WordOf .Arabic := [.Waw, .Lam, .Waw]
def v0_105_w41 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_105_w42 : WordOf .Arabic := [.Dhal, .Alif]
def v0_105_w43 : WordOf .Arabic := [.Qaf, .Ra, .Ba, .Ya]
def v0_105_w44 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_105_w45 : WordOf .Arabic := [.Nun, .Kaf, .Ta, .Mim]
def v0_105_w46 : WordOf .Arabic := [.Shin, .Ha, .Alif, .Dal, .Ha]
def v0_105_w47 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_105_w48 : WordOf .Arabic := [.Alif, .Nun, .Alif]
def v0_105_w49 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_105_w50 : WordOf .Arabic := [.Lam, .Mim, .Nun]
def v0_105_w51 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Tha, .Mim, .Ya, .Nun]
def v0_105 : VerseOf .Arabic := [v0_105_w0, v0_105_w1, v0_105_w2, v0_105_w3, v0_105_w4, v0_105_w5, v0_105_w6, v0_105_w7, v0_105_w8, v0_105_w9, v0_105_w10, v0_105_w11, v0_105_w12, v0_105_w13, v0_105_w14, v0_105_w15, v0_105_w16, v0_105_w17, v0_105_w18, v0_105_w19, v0_105_w20, v0_105_w21, v0_105_w22, v0_105_w23, v0_105_w24, v0_105_w25, v0_105_w26, v0_105_w27, v0_105_w28, v0_105_w29, v0_105_w30, v0_105_w31, v0_105_w32, v0_105_w33, v0_105_w34, v0_105_w35, v0_105_w36, v0_105_w37, v0_105_w38, v0_105_w39, v0_105_w40, v0_105_w41, v0_105_w42, v0_105_w43, v0_105_w44, v0_105_w45, v0_105_w46, v0_105_w47, v0_105_w48, v0_105_w49, v0_105_w50, v0_105_w51]
theorem v0_105_pair : verseCount .Arabic v0_105 = 213 ∧ verseTotal .Arabic v0_105 = 19517 := ⟨rfl, rfl⟩

/-- 5:107 (Pym 128, 9994). -/
def v0_106 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ain, .Tha, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Hha, .Qaf, .Alif],
    [.Alif, .Tha, .Mim, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Mim, .Alif, .Nun],
    [.Mim, .Qaf, .Alif, .Mim, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Hha, .Qaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Alif, .Nun],
    [.Fa, .Ya, .Qaf, .Seen, .Mim, .Alif, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Shin, .Ha, .Alif, .Dal, .Ta, .Nun, .Alif],
    [.Alif, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Shin, .Ha, .Alif, .Dal, .Ta, .Ha, .Mim, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ain, .Ta, .Dal, .Ya, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 128 ∧ verseTotal .Arabic v0_106 = 9994 := ⟨rfl, rfl⟩

/-- 5:108 (Pym 99, 4852). -/
def v0_107 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Dal, .Nun, .Ya],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Ain, .Lam, .Ya],
    [.Waw, .Jim, .Ha, .Ha, .Alif],
    [.Alif, .Waw],
    [.Ya, .Kha, .Alif, .Fa, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ra, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Mim, .Ain, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 99 ∧ verseTotal .Arabic v0_107 = 4852 := ⟨rfl, rfl⟩

/-- 5:109 (Pym 59, 4082). -/
def v0_108 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Jim, .Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Alif, .Jim, .Ba, .Ta, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ain, .Lam, .Mim],
    [.Lam, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Ain, .Lam, .Alif, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Waw, .Ba]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 59 ∧ verseTotal .Arabic v0_108 = 4082 := ⟨rfl, rfl⟩

/-- 5:110 (Pym 280, 25584) — word-decomposed (long verse). -/
def v0_109_w0 : WordOf .Arabic := [.Alif, .Dhal]
def v0_109_w1 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_109_w2 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_109_w3 : WordOf .Arabic := [.Ya, .Alif]
def v0_109_w4 : WordOf .Arabic := [.Ain, .Ya, .Seen, .Ya]
def v0_109_w5 : WordOf .Arabic := [.Alif, .Ba, .Nun]
def v0_109_w6 : WordOf .Arabic := [.Mim, .Ra, .Ya, .Mim]
def v0_109_w7 : WordOf .Arabic := [.Alif, .Dhal, .Kaf, .Ra]
def v0_109_w8 : WordOf .Arabic := [.Nun, .Ain, .Mim, .Ta, .Ya]
def v0_109_w9 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf]
def v0_109_w10 : WordOf .Arabic := [.Waw, .Ain, .Lam, .Ya]
def v0_109_w11 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dal, .Ta, .Kaf]
def v0_109_w12 : WordOf .Arabic := [.Alif, .Dhal]
def v0_109_w13 : WordOf .Arabic := [.Alif, .Ya, .Dal, .Ta, .Kaf]
def v0_109_w14 : WordOf .Arabic := [.Ba, .Ra, .Waw, .Hha]
def v0_109_w15 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Dal, .Seen]
def v0_109_w16 : WordOf .Arabic := [.Ta, .Kaf, .Lam, .Mim]
def v0_109_w17 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Alif, .Seen]
def v0_109_w18 : WordOf .Arabic := [.Fa, .Ya]
def v0_109_w19 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Ha, .Dal]
def v0_109_w20 : WordOf .Arabic := [.Waw, .Kaf, .Ha, .Lam, .Alif]
def v0_109_w21 : WordOf .Arabic := [.Waw, .Alif, .Dhal]
def v0_109_w22 : WordOf .Arabic := [.Ain, .Lam, .Mim, .Ta, .Kaf]
def v0_109_w23 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_109_w24 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha]
def v0_109_w25 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ta, .Waw, .Ra, .Alif, .Ha]
def v0_109_w26 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam]
def v0_109_w27 : WordOf .Arabic := [.Waw, .Alif, .Dhal]
def v0_109_w28 : WordOf .Arabic := [.Ta, .Kha, .Lam, .Qaf]
def v0_109_w29 : WordOf .Arabic := [.Mim, .Nun]
def v0_109_w30 : WordOf .Arabic := [.Alif, .Lam, .Tta, .Ya, .Nun]
def v0_109_w31 : WordOf .Arabic := [.Kaf, .Ha, .Ya, .Ya, .Ha]
def v0_109_w32 : WordOf .Arabic := [.Alif, .Lam, .Tta, .Ya, .Ra]
def v0_109_w33 : WordOf .Arabic := [.Ba, .Alif, .Dhal, .Nun, .Ya]
def v0_109_w34 : WordOf .Arabic := [.Fa, .Ta, .Nun, .Fa, .Kha]
def v0_109_w35 : WordOf .Arabic := [.Fa, .Ya, .Ha, .Alif]
def v0_109_w36 : WordOf .Arabic := [.Fa, .Ta, .Kaf, .Waw, .Nun]
def v0_109_w37 : WordOf .Arabic := [.Tta, .Ya, .Ra, .Alif]
def v0_109_w38 : WordOf .Arabic := [.Ba, .Alif, .Dhal, .Nun, .Ya]
def v0_109_w39 : WordOf .Arabic := [.Waw, .Ta, .Ba, .Ra, .Ya]
def v0_109_w40 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kaf, .Mim, .Ha]
def v0_109_w41 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Alif, .Ba, .Ra, .Sad]
def v0_109_w42 : WordOf .Arabic := [.Ba, .Alif, .Dhal, .Nun, .Ya]
def v0_109_w43 : WordOf .Arabic := [.Waw, .Alif, .Dhal]
def v0_109_w44 : WordOf .Arabic := [.Ta, .Kha, .Ra, .Jim]
def v0_109_w45 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya]
def v0_109_w46 : WordOf .Arabic := [.Ba, .Alif, .Dhal, .Nun, .Ya]
def v0_109_w47 : WordOf .Arabic := [.Waw, .Alif, .Dhal]
def v0_109_w48 : WordOf .Arabic := [.Kaf, .Fa, .Fa, .Ta]
def v0_109_w49 : WordOf .Arabic := [.Ba, .Nun, .Ya]
def v0_109_w50 : WordOf .Arabic := [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
def v0_109_w51 : WordOf .Arabic := [.Ain, .Nun, .Kaf]
def v0_109_w52 : WordOf .Arabic := [.Alif, .Dhal]
def v0_109_w53 : WordOf .Arabic := [.Jim, .Ya, .Ta, .Ha, .Mim]
def v0_109_w54 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta]
def v0_109_w55 : WordOf .Arabic := [.Fa, .Qaf, .Alif, .Lam]
def v0_109_w56 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_109_w57 : WordOf .Arabic := [.Kaf, .Fa, .Ra, .Waw, .Alif]
def v0_109_w58 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim]
def v0_109_w59 : WordOf .Arabic := [.Alif, .Nun]
def v0_109_w60 : WordOf .Arabic := [.Ha, .Dhal, .Alif]
def v0_109_w61 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_109_w62 : WordOf .Arabic := [.Seen, .Hha, .Ra]
def v0_109_w63 : WordOf .Arabic := [.Mim, .Ba, .Ya, .Nun]
def v0_109 : VerseOf .Arabic := [v0_109_w0, v0_109_w1, v0_109_w2, v0_109_w3, v0_109_w4, v0_109_w5, v0_109_w6, v0_109_w7, v0_109_w8, v0_109_w9, v0_109_w10, v0_109_w11, v0_109_w12, v0_109_w13, v0_109_w14, v0_109_w15, v0_109_w16, v0_109_w17, v0_109_w18, v0_109_w19, v0_109_w20, v0_109_w21, v0_109_w22, v0_109_w23, v0_109_w24, v0_109_w25, v0_109_w26, v0_109_w27, v0_109_w28, v0_109_w29, v0_109_w30, v0_109_w31, v0_109_w32, v0_109_w33, v0_109_w34, v0_109_w35, v0_109_w36, v0_109_w37, v0_109_w38, v0_109_w39, v0_109_w40, v0_109_w41, v0_109_w42, v0_109_w43, v0_109_w44, v0_109_w45, v0_109_w46, v0_109_w47, v0_109_w48, v0_109_w49, v0_109_w50, v0_109_w51, v0_109_w52, v0_109_w53, v0_109_w54, v0_109_w55, v0_109_w56, v0_109_w57, v0_109_w58, v0_109_w59, v0_109_w60, v0_109_w61, v0_109_w62, v0_109_w63]
theorem v0_109_pair : verseCount .Arabic v0_109 = 280 ∧ verseTotal .Arabic v0_109 = 25584 := ⟨rfl, rfl⟩

/-- 5:111 (Pym 61, 2840). -/
def v0_110 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Waw, .Hha, .Ya, .Ta],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Waw, .Alif, .Ra, .Ya, .Ya, .Nun],
    [.Alif, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ya],
    [.Waw, .Ba, .Ra, .Seen, .Waw, .Lam, .Ya],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Shin, .Ha, .Dal],
    [.Ba, .Alif, .Nun, .Nun, .Alif],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 61 ∧ verseTotal .Arabic v0_110 = 2840 := ⟨rfl, rfl⟩

/-- 5:112 (Pym 86, 4518). -/
def v0_111 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Hha, .Waw, .Alif, .Ra, .Ya, .Waw, .Nun],
    [.Ya, .Alif],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Ha, .Lam],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Nun],
    [.Ya, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Alif, .Ya, .Dal, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 86 ∧ verseTotal .Arabic v0_111 = 4518 := ⟨rfl, rfl⟩

/-- 5:113 (Pym 66, 3089). -/
def v0_112 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Nun, .Alif, .Kaf, .Lam],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Ta, .Tta, .Mim, .Ya, .Nun],
    [.Qaf, .Lam, .Waw, .Ba, .Nun, .Alif],
    [.Waw, .Nun, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Qaf, .Dal],
    [.Sad, .Dal, .Qaf, .Ta, .Nun, .Alif],
    [.Waw, .Nun, .Kaf, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Alif, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 66 ∧ verseTotal .Arabic v0_112 = 3089 := ⟨rfl, rfl⟩

/-- 5:114 (Pym 97, 5296). -/
def v0_113 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Alif, .Lam, .Lam, .Ha, .Mim],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Alif, .Ya, .Dal, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Nun, .Alif],
    [.Ain, .Ya, .Dal, .Alif],
    [.Lam, .Alif, .Waw, .Lam, .Nun, .Alif],
    [.Waw, .Alif, .Kha, .Ra, .Nun, .Alif],
    [.Waw, .Alif, .Ya, .Ha],
    [.Mim, .Nun, .Kaf],
    [.Waw, .Alif, .Ra, .Zay, .Qaf, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Ta],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Ra, .Alif, .Zay, .Qaf, .Ya, .Nun]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 97 ∧ verseTotal .Arabic v0_113 = 5296 := ⟨rfl, rfl⟩

/-- 5:115 (Pym 70, 4105). -/
def v0_114 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Mim, .Nun, .Zay, .Lam, .Ha, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Mim, .Nun],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Ain, .Dal],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Fa, .Alif, .Nun, .Ya],
    [.Alif, .Ain, .Dhal, .Ba, .Ha],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Lam, .Alif],
    [.Alif, .Ain, .Dhal, .Ba, .Ha],
    [.Alif, .Hha, .Dal, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 70 ∧ verseTotal .Arabic v0_114 = 4105 := ⟨rfl, rfl⟩

/-- 5:116 (Pym 153, 10502). -/
def v0_115 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Alif, .Alif, .Nun, .Ta],
    [.Qaf, .Lam, .Ta],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Nun, .Ya],
    [.Waw, .Alif, .Mim, .Ya],
    [.Alif, .Lam, .Ha, .Ya, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Kaf],
    [.Mim, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ya],
    [.Alif, .Nun],
    [.Alif, .Qaf, .Waw, .Lam],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ya],
    [.Ba, .Hha, .Qaf],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Qaf, .Lam, .Ta, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Ta, .Ha],
    [.Ta, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Nun, .Fa, .Seen, .Ya],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Nun, .Fa, .Seen, .Kaf],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Ain, .Lam, .Alif, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Waw, .Ba]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 153 ∧ verseTotal .Arabic v0_115 = 10502 := ⟨rfl, rfl⟩

/-- 5:117 (Pym 108, 7452). -/
def v0_116 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Qaf, .Lam, .Ta],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ta, .Nun, .Ya],
    [.Ba, .Ha],
    [.Alif, .Nun],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Ya],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Kaf, .Nun, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Mim, .Alif],
    [.Dal, .Mim, .Ta],
    [.Fa, .Ya, .Ha, .Mim],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ta, .Waw, .Fa, .Ya, .Ta, .Nun, .Ya],
    [.Kaf, .Nun, .Ta],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Ra, .Qaf, .Ya, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ta],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 108 ∧ verseTotal .Arabic v0_116 = 7452 := ⟨rfl, rfl⟩

/-- 5:118 (Pym 47, 4189). -/
def v0_117 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Ain, .Ba, .Alif, .Dal, .Kaf],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 47 ∧ verseTotal .Arabic v0_117 = 4189 := ⟨rfl, rfl⟩

/-- 5:119 (Pym 102, 9131). -/
def v0_118 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Dhal, .Alif],
    [.Ya, .Waw, .Mim],
    [.Ya, .Nun, .Fa, .Ain],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun],
    [.Sad, .Dal, .Qaf, .Ha, .Mim],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Ra, .Dad, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 102 ∧ verseTotal .Arabic v0_118 = 9131 := ⟨rfl, rfl⟩

/-- 5:120 (Pym 42, 2726). -/
def v0_119 : VerseOf .Arabic := [
    [.Lam, .Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya, .Ha, .Nun],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 42 ∧ verseTotal .Arabic v0_119 = 2726 := ⟨rfl, rfl⟩
