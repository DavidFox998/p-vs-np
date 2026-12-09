/-!
# The Tapestry — Quran 073, part 1 of 1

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


/-- 73:1 (Pym 31, 962). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Zay, .Mim, .Lam]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 31 ∧ verseTotal .Arabic v0_0 = 962 := ⟨rfl, rfl⟩

/-- 73:2 (Pym 15, 444). -/
def v0_1 : VerseOf .Arabic := [
    [.Qaf, .Mim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 15 ∧ verseTotal .Arabic v0_1 = 444 := ⟨rfl, rfl⟩

/-- 73:3 (Pym 18, 739). -/
def v0_2 : VerseOf .Arabic := [
    [.Nun, .Sad, .Fa, .Ha],
    [.Alif, .Waw],
    [.Alif, .Nun, .Qaf, .Sad],
    [.Mim, .Nun, .Ha],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 18 ∧ verseTotal .Arabic v0_2 = 739 := ⟨rfl, rfl⟩

/-- 73:4 (Pym 24, 2192). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Zay, .Dal],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Ra, .Ta, .Lam],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Ta, .Ra, .Ta, .Ya, .Lam, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 24 ∧ verseTotal .Arabic v0_3 = 2192 := ⟨rfl, rfl⟩

/-- 73:5 (Pym 21, 1210). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Seen, .Nun, .Lam, .Qaf, .Ya],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Tha, .Qaf, .Ya, .Lam, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 21 ∧ verseTotal .Arabic v0_4 = 1210 := ⟨rfl, rfl⟩

/-- 73:6 (Pym 30, 1158). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Nun, .Alif, .Shin, .Ya, .Ha],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Ha, .Ya],
    [.Alif, .Shin, .Dal],
    [.Waw, .Tta, .Ya, .Alif],
    [.Waw, .Alif, .Qaf, .Waw, .Mim],
    [.Qaf, .Ya, .Lam, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 30 ∧ verseTotal .Arabic v0_5 = 1158 := ⟨rfl, rfl⟩

/-- 73:7 (Pym 21, 605). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Lam, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Seen, .Ba, .Hha, .Alif],
    [.Tta, .Waw, .Ya, .Lam, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 21 ∧ verseTotal .Arabic v0_6 = 605 := ⟨rfl, rfl⟩

/-- 73:8 (Pym 26, 2977). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Alif, .Seen, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Ta, .Ba, .Ta, .Lam],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ba, .Ta, .Ya, .Lam, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 26 ∧ verseTotal .Arabic v0_7 = 2977 := ⟨rfl, rfl⟩

/-- 73:9 (Pym 36, 4115). -/
def v0_8 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Qaf],
    [.Waw, .Alif, .Lam, .Mim, .Ghain, .Ra, .Ba],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Fa, .Alif, .Ta, .Kha, .Dhal, .Ha],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 36 ∧ verseTotal .Arabic v0_8 = 4115 := ⟨rfl, rfl⟩

/-- 73:10 (Pym 32, 1205). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Ba, .Ra],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Waw, .Alif, .Ha, .Jim, .Ra, .Ha, .Mim],
    [.Ha, .Jim, .Ra, .Alif],
    [.Jim, .Mim, .Ya, .Lam, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 32 ∧ verseTotal .Arabic v0_9 = 1205 := ⟨rfl, rfl⟩

/-- 73:11 (Pym 35, 2365). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Dhal, .Ra, .Nun, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Ain, .Mim, .Ha],
    [.Waw, .Mim, .Ha, .Lam, .Ha, .Mim],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 35 ∧ verseTotal .Arabic v0_10 = 2365 := ⟨rfl, rfl⟩

/-- 73:12 (Pym 19, 317). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Lam, .Dal, .Ya, .Nun, .Alif],
    [.Alif, .Nun, .Kaf, .Alif, .Lam, .Alif],
    [.Waw, .Jim, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 19 ∧ verseTotal .Arabic v0_11 = 317 := ⟨rfl, rfl⟩

/-- 73:13 (Pym 22, 2785). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Tta, .Ain, .Alif, .Mim, .Alif],
    [.Dhal, .Alif],
    [.Ghain, .Sad, .Ha],
    [.Waw, .Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 22 ∧ verseTotal .Arabic v0_12 = 2785 := ⟨rfl, rfl⟩

/-- 73:14 (Pym 40, 3007). -/
def v0_13 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Ra, .Jim, .Fa],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Waw, .Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Kaf, .Tha, .Ya, .Ba, .Alif],
    [.Mim, .Ha, .Ya, .Lam, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 40 ∧ verseTotal .Arabic v0_13 = 3007 := ⟨rfl, rfl⟩

/-- 73:15 (Pym 51, 2420). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Shin, .Alif, .Ha, .Dal, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ra, .Seen, .Waw, .Lam, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 51 ∧ verseTotal .Arabic v0_14 = 2420 := ⟨rfl, rfl⟩

/-- 73:16 (Pym 31, 3771). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Ain, .Sad, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Kha, .Dhal, .Nun, .Alif, .Ha],
    [.Alif, .Kha, .Dhal, .Alif],
    [.Waw, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 31 ∧ verseTotal .Arabic v0_15 = 3771 := ⟨rfl, rfl⟩

/-- 73:17 (Pym 35, 2542). -/
def v0_16 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Ya, .Fa],
    [.Ta, .Ta, .Qaf, .Waw, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Fa, .Ra, .Ta, .Mim],
    [.Ya, .Waw, .Mim, .Alif],
    [.Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Waw, .Lam, .Dal, .Alif, .Nun],
    [.Shin, .Ya, .Ba, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 35 ∧ verseTotal .Arabic v0_16 = 2542 := ⟨rfl, rfl⟩

/-- 73:18 (Pym 26, 902). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Nun, .Fa, .Tta, .Ra],
    [.Ba, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Waw, .Ain, .Dal, .Ha],
    [.Mim, .Fa, .Ain, .Waw, .Lam, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 26 ∧ verseTotal .Arabic v0_17 = 902 := ⟨rfl, rfl⟩

/-- 73:19 (Pym 31, 4610). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Ha],
    [.Ta, .Dhal, .Kaf, .Ra, .Ha],
    [.Fa, .Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 31 ∧ verseTotal .Arabic v0_18 = 4610 := ⟨rfl, rfl⟩

/-- 73:20 (Pym 329, 29663) — word-decomposed (long verse). -/
def v0_19_w0 : WordOf .Arabic := [.Alif, .Nun]
def v0_19_w1 : WordOf .Arabic := [.Ra, .Ba, .Kaf]
def v0_19_w2 : WordOf .Arabic := [.Ya, .Ain, .Lam, .Mim]
def v0_19_w3 : WordOf .Arabic := [.Alif, .Nun, .Kaf]
def v0_19_w4 : WordOf .Arabic := [.Ta, .Qaf, .Waw, .Mim]
def v0_19_w5 : WordOf .Arabic := [.Alif, .Dal, .Nun, .Ya]
def v0_19_w6 : WordOf .Arabic := [.Mim, .Nun]
def v0_19_w7 : WordOf .Arabic := [.Tha, .Lam, .Tha, .Ya]
def v0_19_w8 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ya, .Lam]
def v0_19_w9 : WordOf .Arabic := [.Waw, .Nun, .Sad, .Fa, .Ha]
def v0_19_w10 : WordOf .Arabic := [.Waw, .Tha, .Lam, .Tha, .Ha]
def v0_19_w11 : WordOf .Arabic := [.Waw, .Tta, .Alif, .Ya, .Fa, .Ha]
def v0_19_w12 : WordOf .Arabic := [.Mim, .Nun]
def v0_19_w13 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_19_w14 : WordOf .Arabic := [.Mim, .Ain, .Kaf]
def v0_19_w15 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_19_w16 : WordOf .Arabic := [.Ya, .Qaf, .Dal, .Ra]
def v0_19_w17 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ya, .Lam]
def v0_19_w18 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra]
def v0_19_w19 : WordOf .Arabic := [.Ain, .Lam, .Mim]
def v0_19_w20 : WordOf .Arabic := [.Alif, .Nun]
def v0_19_w21 : WordOf .Arabic := [.Lam, .Nun]
def v0_19_w22 : WordOf .Arabic := [.Ta, .Hha, .Sad, .Waw, .Ha]
def v0_19_w23 : WordOf .Arabic := [.Fa, .Ta, .Alif, .Ba]
def v0_19_w24 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_19_w25 : WordOf .Arabic := [.Fa, .Alif, .Qaf, .Ra, .Alif, .Waw, .Alif]
def v0_19_w26 : WordOf .Arabic := [.Mim, .Alif]
def v0_19_w27 : WordOf .Arabic := [.Ta, .Ya, .Seen, .Ra]
def v0_19_w28 : WordOf .Arabic := [.Mim, .Nun]
def v0_19_w29 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun]
def v0_19_w30 : WordOf .Arabic := [.Ain, .Lam, .Mim]
def v0_19_w31 : WordOf .Arabic := [.Alif, .Nun]
def v0_19_w32 : WordOf .Arabic := [.Seen, .Ya, .Kaf, .Waw, .Nun]
def v0_19_w33 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_19_w34 : WordOf .Arabic := [.Mim, .Ra, .Dad, .Ya]
def v0_19_w35 : WordOf .Arabic := [.Waw, .Alif, .Kha, .Ra, .Waw, .Nun]
def v0_19_w36 : WordOf .Arabic := [.Ya, .Dad, .Ra, .Ba, .Waw, .Nun]
def v0_19_w37 : WordOf .Arabic := [.Fa, .Ya]
def v0_19_w38 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ra, .Dad]
def v0_19_w39 : WordOf .Arabic := [.Ya, .Ba, .Ta, .Ghain, .Waw, .Nun]
def v0_19_w40 : WordOf .Arabic := [.Mim, .Nun]
def v0_19_w41 : WordOf .Arabic := [.Fa, .Dad, .Lam]
def v0_19_w42 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_19_w43 : WordOf .Arabic := [.Waw, .Alif, .Kha, .Ra, .Waw, .Nun]
def v0_19_w44 : WordOf .Arabic := [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun]
def v0_19_w45 : WordOf .Arabic := [.Fa, .Ya]
def v0_19_w46 : WordOf .Arabic := [.Seen, .Ba, .Ya, .Lam]
def v0_19_w47 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_19_w48 : WordOf .Arabic := [.Fa, .Alif, .Qaf, .Ra, .Alif, .Waw, .Alif]
def v0_19_w49 : WordOf .Arabic := [.Mim, .Alif]
def v0_19_w50 : WordOf .Arabic := [.Ta, .Ya, .Seen, .Ra]
def v0_19_w51 : WordOf .Arabic := [.Mim, .Nun, .Ha]
def v0_19_w52 : WordOf .Arabic := [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif]
def v0_19_w53 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha]
def v0_19_w54 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Waw, .Alif]
def v0_19_w55 : WordOf .Arabic := [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha]
def v0_19_w56 : WordOf .Arabic := [.Waw, .Alif, .Qaf, .Ra, .Dad, .Waw, .Alif]
def v0_19_w57 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_19_w58 : WordOf .Arabic := [.Qaf, .Ra, .Dad, .Alif]
def v0_19_w59 : WordOf .Arabic := [.Hha, .Seen, .Nun, .Alif]
def v0_19_w60 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_19_w61 : WordOf .Arabic := [.Ta, .Qaf, .Dal, .Mim, .Waw, .Alif]
def v0_19_w62 : WordOf .Arabic := [.Lam, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim]
def v0_19_w63 : WordOf .Arabic := [.Mim, .Nun]
def v0_19_w64 : WordOf .Arabic := [.Kha, .Ya, .Ra]
def v0_19_w65 : WordOf .Arabic := [.Ta, .Jim, .Dal, .Waw, .Ha]
def v0_19_w66 : WordOf .Arabic := [.Ain, .Nun, .Dal]
def v0_19_w67 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_19_w68 : WordOf .Arabic := [.Ha, .Waw]
def v0_19_w69 : WordOf .Arabic := [.Kha, .Ya, .Ra, .Alif]
def v0_19_w70 : WordOf .Arabic := [.Waw, .Alif, .Ain, .Zah, .Mim]
def v0_19_w71 : WordOf .Arabic := [.Alif, .Jim, .Ra, .Alif]
def v0_19_w72 : WordOf .Arabic := [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif]
def v0_19_w73 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_19_w74 : WordOf .Arabic := [.Alif, .Nun]
def v0_19_w75 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_19_w76 : WordOf .Arabic := [.Ghain, .Fa, .Waw, .Ra]
def v0_19_w77 : WordOf .Arabic := [.Ra, .Hha, .Ya, .Mim]
def v0_19 : VerseOf .Arabic := [v0_19_w0, v0_19_w1, v0_19_w2, v0_19_w3, v0_19_w4, v0_19_w5, v0_19_w6, v0_19_w7, v0_19_w8, v0_19_w9, v0_19_w10, v0_19_w11, v0_19_w12, v0_19_w13, v0_19_w14, v0_19_w15, v0_19_w16, v0_19_w17, v0_19_w18, v0_19_w19, v0_19_w20, v0_19_w21, v0_19_w22, v0_19_w23, v0_19_w24, v0_19_w25, v0_19_w26, v0_19_w27, v0_19_w28, v0_19_w29, v0_19_w30, v0_19_w31, v0_19_w32, v0_19_w33, v0_19_w34, v0_19_w35, v0_19_w36, v0_19_w37, v0_19_w38, v0_19_w39, v0_19_w40, v0_19_w41, v0_19_w42, v0_19_w43, v0_19_w44, v0_19_w45, v0_19_w46, v0_19_w47, v0_19_w48, v0_19_w49, v0_19_w50, v0_19_w51, v0_19_w52, v0_19_w53, v0_19_w54, v0_19_w55, v0_19_w56, v0_19_w57, v0_19_w58, v0_19_w59, v0_19_w60, v0_19_w61, v0_19_w62, v0_19_w63, v0_19_w64, v0_19_w65, v0_19_w66, v0_19_w67, v0_19_w68, v0_19_w69, v0_19_w70, v0_19_w71, v0_19_w72, v0_19_w73, v0_19_w74, v0_19_w75, v0_19_w76, v0_19_w77]
theorem v0_19_pair : verseCount .Arabic v0_19 = 329 ∧ verseTotal .Arabic v0_19 = 29663 := ⟨rfl, rfl⟩
