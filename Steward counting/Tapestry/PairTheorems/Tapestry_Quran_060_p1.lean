/-!
# The Tapestry — Quran 060, part 1 of 1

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


/-- 60:1 (Pym 239, 17237) — word-decomposed (long verse). -/
def v0_0_w0 : WordOf .Arabic := [.Ba, .Seen, .Mim]
def v0_0_w1 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_0_w2 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun]
def v0_0_w3 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
def v0_0_w4 : WordOf .Arabic := [.Ya, .Alif]
def v0_0_w5 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_0_w6 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_0_w7 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_0_w8 : WordOf .Arabic := [.Lam, .Alif]
def v0_0_w9 : WordOf .Arabic := [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif]
def v0_0_w10 : WordOf .Arabic := [.Ain, .Dal, .Waw, .Ya]
def v0_0_w11 : WordOf .Arabic := [.Waw, .Ain, .Dal, .Waw, .Kaf, .Mim]
def v0_0_w12 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif]
def v0_0_w13 : WordOf .Arabic := [.Ta, .Lam, .Qaf, .Waw, .Nun]
def v0_0_w14 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Ha, .Mim]
def v0_0_w15 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Mim, .Waw, .Dal, .Ha]
def v0_0_w16 : WordOf .Arabic := [.Waw, .Qaf, .Dal]
def v0_0_w17 : WordOf .Arabic := [.Kaf, .Fa, .Ra, .Waw, .Alif]
def v0_0_w18 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_0_w19 : WordOf .Arabic := [.Jim, .Alif, .Alif, .Kaf, .Mim]
def v0_0_w20 : WordOf .Arabic := [.Mim, .Nun]
def v0_0_w21 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_0_w22 : WordOf .Arabic := [.Ya, .Kha, .Ra, .Jim, .Waw, .Nun]
def v0_0_w23 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam]
def v0_0_w24 : WordOf .Arabic := [.Waw, .Alif, .Ya, .Alif, .Kaf, .Mim]
def v0_0_w25 : WordOf .Arabic := [.Alif, .Nun]
def v0_0_w26 : WordOf .Arabic := [.Ta, .Waw, .Mim, .Nun, .Waw, .Alif]
def v0_0_w27 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Lam, .Ha]
def v0_0_w28 : WordOf .Arabic := [.Ra, .Ba, .Kaf, .Mim]
def v0_0_w29 : WordOf .Arabic := [.Alif, .Nun]
def v0_0_w30 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_0_w31 : WordOf .Arabic := [.Kha, .Ra, .Jim, .Ta, .Mim]
def v0_0_w32 : WordOf .Arabic := [.Jim, .Ha, .Alif, .Dal, .Alif]
def v0_0_w33 : WordOf .Arabic := [.Fa, .Ya]
def v0_0_w34 : WordOf .Arabic := [.Seen, .Ba, .Ya, .Lam, .Ya]
def v0_0_w35 : WordOf .Arabic := [.Waw, .Alif, .Ba, .Ta, .Ghain, .Alif, .Alif]
def v0_0_w36 : WordOf .Arabic := [.Mim, .Ra, .Dad, .Alif, .Ta, .Ya]
def v0_0_w37 : WordOf .Arabic := [.Ta, .Seen, .Ra, .Waw, .Nun]
def v0_0_w38 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Ha, .Mim]
def v0_0_w39 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Mim, .Waw, .Dal, .Ha]
def v0_0_w40 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Alif]
def v0_0_w41 : WordOf .Arabic := [.Alif, .Ain, .Lam, .Mim]
def v0_0_w42 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_0_w43 : WordOf .Arabic := [.Alif, .Kha, .Fa, .Ya, .Ta, .Mim]
def v0_0_w44 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_0_w45 : WordOf .Arabic := [.Alif, .Ain, .Lam, .Nun, .Ta, .Mim]
def v0_0_w46 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_0_w47 : WordOf .Arabic := [.Ya, .Fa, .Ain, .Lam, .Ha]
def v0_0_w48 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_0_w49 : WordOf .Arabic := [.Fa, .Qaf, .Dal]
def v0_0_w50 : WordOf .Arabic := [.Dad, .Lam]
def v0_0_w51 : WordOf .Arabic := [.Seen, .Waw, .Alif, .Alif]
def v0_0_w52 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
def v0_0 : VerseOf .Arabic := [v0_0_w0, v0_0_w1, v0_0_w2, v0_0_w3, v0_0_w4, v0_0_w5, v0_0_w6, v0_0_w7, v0_0_w8, v0_0_w9, v0_0_w10, v0_0_w11, v0_0_w12, v0_0_w13, v0_0_w14, v0_0_w15, v0_0_w16, v0_0_w17, v0_0_w18, v0_0_w19, v0_0_w20, v0_0_w21, v0_0_w22, v0_0_w23, v0_0_w24, v0_0_w25, v0_0_w26, v0_0_w27, v0_0_w28, v0_0_w29, v0_0_w30, v0_0_w31, v0_0_w32, v0_0_w33, v0_0_w34, v0_0_w35, v0_0_w36, v0_0_w37, v0_0_w38, v0_0_w39, v0_0_w40, v0_0_w41, v0_0_w42, v0_0_w43, v0_0_w44, v0_0_w45, v0_0_w46, v0_0_w47, v0_0_w48, v0_0_w49, v0_0_w50, v0_0_w51, v0_0_w52]
theorem v0_0_pair : verseCount .Arabic v0_0 = 239 ∧ verseTotal .Arabic v0_0 = 17237 := ⟨rfl, rfl⟩

/-- 60:2 (Pym 68, 2839). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Tha, .Qaf, .Fa, .Waw, .Kaf, .Mim],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ain, .Dal, .Alif, .Alif],
    [.Waw, .Ya, .Ba, .Seen, .Tta, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Seen, .Nun, .Ta, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Waw, .Dal, .Waw, .Alif],
    [.Lam, .Waw],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 68 ∧ verseTotal .Arabic v0_1 = 2839 := ⟨rfl, rfl⟩

/-- 60:3 (Pym 62, 2777). -/
def v0_2 : VerseOf .Arabic := [
    [.Lam, .Nun],
    [.Ta, .Nun, .Fa, .Ain, .Kaf, .Mim],
    [.Alif, .Ra, .Hha, .Alif, .Mim, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ya, .Fa, .Sad, .Lam],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 62 ∧ verseTotal .Arabic v0_2 = 2777 := ⟨rfl, rfl⟩

/-- 60:4 (Pym 221, 12657) — word-decomposed (long verse). -/
def v0_3_w0 : WordOf .Arabic := [.Qaf, .Dal]
def v0_3_w1 : WordOf .Arabic := [.Kaf, .Alif, .Nun, .Ta]
def v0_3_w2 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_3_w3 : WordOf .Arabic := [.Alif, .Seen, .Waw, .Ha]
def v0_3_w4 : WordOf .Arabic := [.Hha, .Seen, .Nun, .Ha]
def v0_3_w5 : WordOf .Arabic := [.Fa, .Ya]
def v0_3_w6 : WordOf .Arabic := [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
def v0_3_w7 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_3_w8 : WordOf .Arabic := [.Mim, .Ain, .Ha]
def v0_3_w9 : WordOf .Arabic := [.Alif, .Dhal]
def v0_3_w10 : WordOf .Arabic := [.Qaf, .Alif, .Lam, .Waw, .Alif]
def v0_3_w11 : WordOf .Arabic := [.Lam, .Qaf, .Waw, .Mim, .Ha, .Mim]
def v0_3_w12 : WordOf .Arabic := [.Alif, .Nun, .Alif]
def v0_3_w13 : WordOf .Arabic := [.Ba, .Ra, .Alif, .Alif]
def v0_3_w14 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_3_w15 : WordOf .Arabic := [.Waw, .Mim, .Mim, .Alif]
def v0_3_w16 : WordOf .Arabic := [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
def v0_3_w17 : WordOf .Arabic := [.Mim, .Nun]
def v0_3_w18 : WordOf .Arabic := [.Dal, .Waw, .Nun]
def v0_3_w19 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_3_w20 : WordOf .Arabic := [.Kaf, .Fa, .Ra, .Nun, .Alif]
def v0_3_w21 : WordOf .Arabic := [.Ba, .Kaf, .Mim]
def v0_3_w22 : WordOf .Arabic := [.Waw, .Ba, .Dal, .Alif]
def v0_3_w23 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Nun, .Alif]
def v0_3_w24 : WordOf .Arabic := [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim]
def v0_3_w25 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Dal, .Alif, .Waw, .Ha]
def v0_3_w26 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ba, .Ghain, .Dad, .Alif, .Alif]
def v0_3_w27 : WordOf .Arabic := [.Alif, .Ba, .Dal, .Alif]
def v0_3_w28 : WordOf .Arabic := [.Hha, .Ta, .Ya]
def v0_3_w29 : WordOf .Arabic := [.Ta, .Waw, .Mim, .Nun, .Waw, .Alif]
def v0_3_w30 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Lam, .Ha]
def v0_3_w31 : WordOf .Arabic := [.Waw, .Hha, .Dal, .Ha]
def v0_3_w32 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_3_w33 : WordOf .Arabic := [.Qaf, .Waw, .Lam]
def v0_3_w34 : WordOf .Arabic := [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
def v0_3_w35 : WordOf .Arabic := [.Lam, .Alif, .Ba, .Ya, .Ha]
def v0_3_w36 : WordOf .Arabic := [.Lam, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Nun]
def v0_3_w37 : WordOf .Arabic := [.Lam, .Kaf]
def v0_3_w38 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_3_w39 : WordOf .Arabic := [.Alif, .Mim, .Lam, .Kaf]
def v0_3_w40 : WordOf .Arabic := [.Lam, .Kaf]
def v0_3_w41 : WordOf .Arabic := [.Mim, .Nun]
def v0_3_w42 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_3_w43 : WordOf .Arabic := [.Mim, .Nun]
def v0_3_w44 : WordOf .Arabic := [.Shin, .Ya, .Alif]
def v0_3_w45 : WordOf .Arabic := [.Ra, .Ba, .Nun, .Alif]
def v0_3_w46 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf]
def v0_3_w47 : WordOf .Arabic := [.Ta, .Waw, .Kaf, .Lam, .Nun, .Alif]
def v0_3_w48 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ya, .Kaf]
def v0_3_w49 : WordOf .Arabic := [.Alif, .Nun, .Ba, .Nun, .Alif]
def v0_3_w50 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ya, .Kaf]
def v0_3_w51 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
def v0_3 : VerseOf .Arabic := [v0_3_w0, v0_3_w1, v0_3_w2, v0_3_w3, v0_3_w4, v0_3_w5, v0_3_w6, v0_3_w7, v0_3_w8, v0_3_w9, v0_3_w10, v0_3_w11, v0_3_w12, v0_3_w13, v0_3_w14, v0_3_w15, v0_3_w16, v0_3_w17, v0_3_w18, v0_3_w19, v0_3_w20, v0_3_w21, v0_3_w22, v0_3_w23, v0_3_w24, v0_3_w25, v0_3_w26, v0_3_w27, v0_3_w28, v0_3_w29, v0_3_w30, v0_3_w31, v0_3_w32, v0_3_w33, v0_3_w34, v0_3_w35, v0_3_w36, v0_3_w37, v0_3_w38, v0_3_w39, v0_3_w40, v0_3_w41, v0_3_w42, v0_3_w43, v0_3_w44, v0_3_w45, v0_3_w46, v0_3_w47, v0_3_w48, v0_3_w49, v0_3_w50, v0_3_w51]
theorem v0_3_pair : verseCount .Arabic v0_3 = 221 ∧ verseTotal .Arabic v0_3 = 12657 := ⟨rfl, rfl⟩

/-- 60:5 (Pym 56, 4877). -/
def v0_4 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ta, .Nun, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 56 ∧ verseTotal .Arabic v0_4 = 4877 := ⟨rfl, rfl⟩

/-- 60:6 (Pym 73, 3960). -/
def v0_5 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Mim],
    [.Alif, .Seen, .Waw, .Ha],
    [.Hha, .Seen, .Nun, .Ha],
    [.Lam, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Jim, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Waw, .Lam],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Nun, .Ya],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 73 ∧ verseTotal .Arabic v0_5 = 3960 := ⟨rfl, rfl⟩

/-- 60:7 (Pym 63, 4068). -/
def v0_6 : VerseOf .Arabic := [
    [.Ain, .Seen, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Jim, .Ain, .Lam],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Alif, .Dal, .Ya, .Ta, .Mim],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Waw, .Dal, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Dal, .Ya, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 63 ∧ verseTotal .Arabic v0_6 = 4068 := ⟨rfl, rfl⟩

/-- 60:8 (Pym 91, 5125). -/
def v0_7 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Nun, .Ha, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Mim],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Lam, .Mim],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Ba, .Ra, .Waw, .Ha, .Mim],
    [.Waw, .Ta, .Qaf, .Seen, .Tta, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Qaf, .Seen, .Tta, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 91 ∧ verseTotal .Arabic v0_7 = 5125 := ⟨rfl, rfl⟩

/-- 60:9 (Pym 101, 7687). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Nun, .Ha, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Ta, .Lam, .Waw, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Alif, .Kha, .Ra, .Jim, .Waw, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Kaf, .Mim],
    [.Waw, .Zah, .Alif, .Ha, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Kha, .Ra, .Alif, .Jim, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Waw, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 101 ∧ verseTotal .Arabic v0_8 = 7687 := ⟨rfl, rfl⟩

/-- 60:10 (Pym 258, 14148) — word-decomposed (long verse). -/
def v0_9_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_9_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_9_w2 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_9_w3 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_9_w4 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_9_w5 : WordOf .Arabic := [.Jim, .Alif, .Alif, .Kaf, .Mim]
def v0_9_w6 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta]
def v0_9_w7 : WordOf .Arabic := [.Mim, .Ha, .Alif, .Jim, .Ra, .Alif, .Ta]
def v0_9_w8 : WordOf .Arabic := [.Fa, .Alif, .Mim, .Ta, .Hha, .Nun, .Waw, .Ha, .Nun]
def v0_9_w9 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_9_w10 : WordOf .Arabic := [.Alif, .Ain, .Lam, .Mim]
def v0_9_w11 : WordOf .Arabic := [.Ba, .Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Nun]
def v0_9_w12 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_9_w13 : WordOf .Arabic := [.Ain, .Lam, .Mim, .Ta, .Mim, .Waw, .Ha, .Nun]
def v0_9_w14 : WordOf .Arabic := [.Mim, .Waw, .Mim, .Nun, .Alif, .Ta]
def v0_9_w15 : WordOf .Arabic := [.Fa, .Lam, .Alif]
def v0_9_w16 : WordOf .Arabic := [.Ta, .Ra, .Jim, .Ain, .Waw, .Ha, .Nun]
def v0_9_w17 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_9_w18 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra]
def v0_9_w19 : WordOf .Arabic := [.Lam, .Alif]
def v0_9_w20 : WordOf .Arabic := [.Ha, .Nun]
def v0_9_w21 : WordOf .Arabic := [.Hha, .Lam]
def v0_9_w22 : WordOf .Arabic := [.Lam, .Ha, .Mim]
def v0_9_w23 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_9_w24 : WordOf .Arabic := [.Ha, .Mim]
def v0_9_w25 : WordOf .Arabic := [.Ya, .Hha, .Lam, .Waw, .Nun]
def v0_9_w26 : WordOf .Arabic := [.Lam, .Ha, .Nun]
def v0_9_w27 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Waw, .Ha, .Mim]
def v0_9_w28 : WordOf .Arabic := [.Mim, .Alif]
def v0_9_w29 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif]
def v0_9_w30 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_9_w31 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Hha]
def v0_9_w32 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_9_w33 : WordOf .Arabic := [.Alif, .Nun]
def v0_9_w34 : WordOf .Arabic := [.Ta, .Nun, .Kaf, .Hha, .Waw, .Ha, .Nun]
def v0_9_w35 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_9_w36 : WordOf .Arabic := [.Alif, .Ta, .Ya, .Ta, .Mim, .Waw, .Ha, .Nun]
def v0_9_w37 : WordOf .Arabic := [.Alif, .Jim, .Waw, .Ra, .Ha, .Nun]
def v0_9_w38 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_9_w39 : WordOf .Arabic := [.Ta, .Mim, .Seen, .Kaf, .Waw, .Alif]
def v0_9_w40 : WordOf .Arabic := [.Ba, .Ain, .Sad, .Mim]
def v0_9_w41 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Waw, .Alif, .Fa, .Ra]
def v0_9_w42 : WordOf .Arabic := [.Waw, .Alif, .Seen, .Alif, .Lam, .Waw, .Alif]
def v0_9_w43 : WordOf .Arabic := [.Mim, .Alif]
def v0_9_w44 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Qaf, .Ta, .Mim]
def v0_9_w45 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Seen, .Alif, .Lam, .Waw, .Alif]
def v0_9_w46 : WordOf .Arabic := [.Mim, .Alif]
def v0_9_w47 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif]
def v0_9_w48 : WordOf .Arabic := [.Dhal, .Lam, .Kaf, .Mim]
def v0_9_w49 : WordOf .Arabic := [.Hha, .Kaf, .Mim]
def v0_9_w50 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_9_w51 : WordOf .Arabic := [.Ya, .Hha, .Kaf, .Mim]
def v0_9_w52 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Kaf, .Mim]
def v0_9_w53 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_9_w54 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim]
def v0_9_w55 : WordOf .Arabic := [.Hha, .Kaf, .Ya, .Mim]
def v0_9 : VerseOf .Arabic := [v0_9_w0, v0_9_w1, v0_9_w2, v0_9_w3, v0_9_w4, v0_9_w5, v0_9_w6, v0_9_w7, v0_9_w8, v0_9_w9, v0_9_w10, v0_9_w11, v0_9_w12, v0_9_w13, v0_9_w14, v0_9_w15, v0_9_w16, v0_9_w17, v0_9_w18, v0_9_w19, v0_9_w20, v0_9_w21, v0_9_w22, v0_9_w23, v0_9_w24, v0_9_w25, v0_9_w26, v0_9_w27, v0_9_w28, v0_9_w29, v0_9_w30, v0_9_w31, v0_9_w32, v0_9_w33, v0_9_w34, v0_9_w35, v0_9_w36, v0_9_w37, v0_9_w38, v0_9_w39, v0_9_w40, v0_9_w41, v0_9_w42, v0_9_w43, v0_9_w44, v0_9_w45, v0_9_w46, v0_9_w47, v0_9_w48, v0_9_w49, v0_9_w50, v0_9_w51, v0_9_w52, v0_9_w53, v0_9_w54, v0_9_w55]
theorem v0_9_pair : verseCount .Arabic v0_9 = 258 ∧ verseTotal .Arabic v0_9 = 14148 := ⟨rfl, rfl⟩

/-- 60:11 (Pym 94, 7452). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Fa, .Alif, .Ta, .Kaf, .Mim],
    [.Shin, .Ya, .Alif],
    [.Mim, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Fa, .Ain, .Alif, .Qaf, .Ba, .Ta, .Mim],
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Dhal, .Ha, .Ba, .Ta],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim],
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 94 ∧ verseTotal .Arabic v0_10 = 7452 := ⟨rfl, rfl⟩

/-- 60:12 (Pym 173, 10795). -/
def v0_11 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Ya, .Ba, .Alif, .Ya, .Ain, .Nun, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ra, .Qaf, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Nun, .Ya, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Qaf, .Ta, .Lam, .Nun],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Nun],
    [.Ba, .Ba, .Ha, .Ta, .Alif, .Nun],
    [.Ya, .Fa, .Ta, .Ra, .Ya, .Nun, .Ha],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Nun],
    [.Waw, .Alif, .Ra, .Jim, .Lam, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ain, .Sad, .Ya, .Nun, .Kaf],
    [.Fa, .Ya],
    [.Mim, .Ain, .Ra, .Waw, .Fa],
    [.Fa, .Ba, .Alif, .Ya, .Ain, .Ha, .Nun],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 173 ∧ verseTotal .Arabic v0_11 = 10795 := ⟨rfl, rfl⟩

/-- 60:13 (Pym 80, 6083). -/
def v0_12 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ghain, .Dad, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Qaf, .Dal],
    [.Ya, .Ya, .Seen, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Ya, .Ya, .Seen],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Mim, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Qaf, .Ba, .Waw, .Ra]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 80 ∧ verseTotal .Arabic v0_12 = 6083 := ⟨rfl, rfl⟩
