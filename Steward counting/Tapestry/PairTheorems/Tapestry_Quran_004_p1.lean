/-!
# The Tapestry — Quran 004, part 1 of 1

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


/-- 4:1 (Pym 144, 8977). -/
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
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Nun, .Fa, .Seen],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Waw, .Kha, .Lam, .Qaf],
    [.Mim, .Nun, .Ha, .Alif],
    [.Zay, .Waw, .Jim, .Ha, .Alif],
    [.Waw, .Ba, .Tha],
    [.Mim, .Nun, .Ha, .Mim, .Alif],
    [.Ra, .Jim, .Alif, .Lam, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Nun, .Seen, .Alif, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ta, .Seen, .Alif, .Alif, .Lam, .Waw, .Nun],
    [.Ba, .Ha],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Hha, .Alif, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ra, .Qaf, .Ya, .Ba, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 144 ∧ verseTotal .Arabic v0_0 = 8977 := ⟨rfl, rfl⟩

/-- 4:2 (Pym 82, 4280). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Dal, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Tha],
    [.Ba, .Alif, .Lam, .Tta, .Ya, .Ba],
    [.Waw, .Lam, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Hha, .Waw, .Ba, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 82 ∧ verseTotal .Arabic v0_1 = 4280 := ⟨rfl, rfl⟩

/-- 4:3 (Pym 115, 8783). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kha, .Fa, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ta, .Qaf, .Seen, .Tta, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Fa, .Alif, .Nun, .Kaf, .Hha, .Waw, .Alif],
    [.Mim, .Alif],
    [.Tta, .Alif, .Ba],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Mim, .Tha, .Nun, .Ya],
    [.Waw, .Tha, .Lam, .Alif, .Tha],
    [.Waw, .Ra, .Ba, .Alif, .Ain],
    [.Fa, .Alif, .Nun],
    [.Kha, .Fa, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ain, .Dal, .Lam, .Waw, .Alif],
    [.Fa, .Waw, .Alif, .Hha, .Dal, .Ha],
    [.Alif, .Waw],
    [.Mim, .Alif],
    [.Mim, .Lam, .Kaf, .Ta],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Dal, .Nun, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ain, .Waw, .Lam, .Waw, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 115 ∧ verseTotal .Arabic v0_2 = 8783 := ⟨rfl, rfl⟩

/-- 4:4 (Pym 58, 2777). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Sad, .Dal, .Qaf, .Alif, .Ta, .Ha, .Nun],
    [.Nun, .Hha, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Tta, .Ba, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Nun],
    [.Shin, .Ya, .Alif],
    [.Mim, .Nun, .Ha],
    [.Nun, .Fa, .Seen, .Alif],
    [.Fa, .Kaf, .Lam, .Waw, .Ha],
    [.Ha, .Nun, .Ya, .Ya, .Alif],
    [.Mim, .Ra, .Ya, .Ya, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 58 ∧ verseTotal .Arabic v0_3 = 2777 := ⟨rfl, rfl⟩

/-- 4:5 (Pym 79, 3375). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Fa, .Ha, .Alif, .Alif],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Ta, .Ya],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Qaf, .Ya, .Alif, .Mim, .Alif],
    [.Waw, .Alif, .Ra, .Zay, .Qaf, .Waw, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Alif, .Kaf, .Seen, .Waw, .Ha, .Mim],
    [.Waw, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Mim, .Ain, .Ra, .Waw, .Fa, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 79 ∧ verseTotal .Arabic v0_4 = 3375 := ⟨rfl, rfl⟩

/-- 4:6 (Pym 186, 11925). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ba, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Kaf, .Alif, .Hha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Nun, .Seen, .Ta, .Mim],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ra, .Shin, .Dal, .Alif],
    [.Fa, .Alif, .Dal, .Fa, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Ha, .Alif],
    [.Alif, .Seen, .Ra, .Alif, .Fa, .Alif],
    [.Waw, .Ba, .Dal, .Alif, .Ra, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ghain, .Nun, .Ya, .Alif],
    [.Fa, .Lam, .Ya, .Seen, .Ta, .Ain, .Fa, .Fa],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Qaf, .Ya, .Ra, .Alif],
    [.Fa, .Lam, .Ya, .Alif, .Kaf, .Lam],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Dal, .Fa, .Ain, .Ta, .Mim],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Hha, .Seen, .Ya, .Ba, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 186 ∧ verseTotal .Arabic v0_5 = 11925 := ⟨rfl, rfl⟩

/-- 4:7 (Pym 91, 5529). -/
def v0_6 : VerseOf .Arabic := [
    [.Lam, .Lam, .Ra, .Jim, .Alif, .Lam],
    [.Nun, .Sad, .Ya, .Ba],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ra, .Kaf],
    [.Alif, .Lam, .Waw, .Alif, .Lam, .Dal, .Alif, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Qaf, .Ra, .Ba, .Waw, .Nun],
    [.Waw, .Lam, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Nun, .Sad, .Ya, .Ba],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ra, .Kaf],
    [.Alif, .Lam, .Waw, .Alif, .Lam, .Dal, .Alif, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Qaf, .Ra, .Ba, .Waw, .Nun],
    [.Mim, .Mim, .Alif],
    [.Qaf, .Lam],
    [.Mim, .Nun, .Ha],
    [.Alif, .Waw],
    [.Kaf, .Tha, .Ra],
    [.Nun, .Sad, .Ya, .Ba, .Alif],
    [.Mim, .Fa, .Ra, .Waw, .Dad, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 91 ∧ verseTotal .Arabic v0_6 = 5529 := ⟨rfl, rfl⟩

/-- 4:8 (Pym 70, 4346). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Hha, .Dad, .Ra],
    [.Alif, .Lam, .Qaf, .Seen, .Mim, .Ha],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Fa, .Alif, .Ra, .Zay, .Qaf, .Waw, .Ha, .Mim],
    [.Mim, .Nun, .Ha],
    [.Waw, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Mim, .Ain, .Ra, .Waw, .Fa, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 70 ∧ verseTotal .Arabic v0_7 = 4346 := ⟨rfl, rfl⟩

/-- 4:9 (Pym 71, 7053). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Kha, .Shin],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Waw],
    [.Ta, .Ra, .Kaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Dhal, .Ra, .Ya, .Ha],
    [.Dad, .Ain, .Alif, .Fa, .Alif],
    [.Kha, .Alif, .Fa, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Fa, .Lam, .Ya, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Seen, .Dal, .Ya, .Dal, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 71 ∧ verseTotal .Arabic v0_8 = 7053 := ⟨rfl, rfl⟩

/-- 4:10 (Pym 63, 3756). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam],
    [.Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Zah, .Lam, .Mim, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Ba, .Tta, .Waw, .Nun, .Ha, .Mim],
    [.Nun, .Alif, .Ra, .Alif],
    [.Waw, .Seen, .Ya, .Sad, .Lam, .Waw, .Nun],
    [.Seen, .Ain, .Ya, .Ra, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 63 ∧ verseTotal .Arabic v0_9 = 3756 := ⟨rfl, rfl⟩

/-- 4:11 (Pym 271, 16321) — word-decomposed (long verse). -/
def v0_10_w0 : WordOf .Arabic := [.Ya, .Waw, .Sad, .Ya, .Kaf, .Mim]
def v0_10_w1 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_10_w2 : WordOf .Arabic := [.Fa, .Ya]
def v0_10_w3 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim]
def v0_10_w4 : WordOf .Arabic := [.Lam, .Lam, .Dhal, .Kaf, .Ra]
def v0_10_w5 : WordOf .Arabic := [.Mim, .Tha, .Lam]
def v0_10_w6 : WordOf .Arabic := [.Hha, .Zah]
def v0_10_w7 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Nun, .Tha, .Ya, .Ya, .Nun]
def v0_10_w8 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_10_w9 : WordOf .Arabic := [.Kaf, .Nun]
def v0_10_w10 : WordOf .Arabic := [.Nun, .Seen, .Alif, .Alif]
def v0_10_w11 : WordOf .Arabic := [.Fa, .Waw, .Qaf]
def v0_10_w12 : WordOf .Arabic := [.Alif, .Tha, .Nun, .Ta, .Ya, .Nun]
def v0_10_w13 : WordOf .Arabic := [.Fa, .Lam, .Ha, .Nun]
def v0_10_w14 : WordOf .Arabic := [.Tha, .Lam, .Tha, .Alif]
def v0_10_w15 : WordOf .Arabic := [.Mim, .Alif]
def v0_10_w16 : WordOf .Arabic := [.Ta, .Ra, .Kaf]
def v0_10_w17 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_10_w18 : WordOf .Arabic := [.Kaf, .Alif, .Nun, .Ta]
def v0_10_w19 : WordOf .Arabic := [.Waw, .Alif, .Hha, .Dal, .Ha]
def v0_10_w20 : WordOf .Arabic := [.Fa, .Lam, .Ha, .Alif]
def v0_10_w21 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Sad, .Fa]
def v0_10_w22 : WordOf .Arabic := [.Waw, .Lam, .Alif, .Ba, .Waw, .Ya, .Ha]
def v0_10_w23 : WordOf .Arabic := [.Lam, .Kaf, .Lam]
def v0_10_w24 : WordOf .Arabic := [.Waw, .Alif, .Hha, .Dal]
def v0_10_w25 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim, .Alif]
def v0_10_w26 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Dal, .Seen]
def v0_10_w27 : WordOf .Arabic := [.Mim, .Mim, .Alif]
def v0_10_w28 : WordOf .Arabic := [.Ta, .Ra, .Kaf]
def v0_10_w29 : WordOf .Arabic := [.Alif, .Nun]
def v0_10_w30 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_10_w31 : WordOf .Arabic := [.Lam, .Ha]
def v0_10_w32 : WordOf .Arabic := [.Waw, .Lam, .Dal]
def v0_10_w33 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_10_w34 : WordOf .Arabic := [.Lam, .Mim]
def v0_10_w35 : WordOf .Arabic := [.Ya, .Kaf, .Nun]
def v0_10_w36 : WordOf .Arabic := [.Lam, .Ha]
def v0_10_w37 : WordOf .Arabic := [.Waw, .Lam, .Dal]
def v0_10_w38 : WordOf .Arabic := [.Waw, .Waw, .Ra, .Tha, .Ha]
def v0_10_w39 : WordOf .Arabic := [.Alif, .Ba, .Waw, .Alif, .Ha]
def v0_10_w40 : WordOf .Arabic := [.Fa, .Lam, .Alif, .Mim, .Ha]
def v0_10_w41 : WordOf .Arabic := [.Alif, .Lam, .Tha, .Lam, .Tha]
def v0_10_w42 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_10_w43 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_10_w44 : WordOf .Arabic := [.Lam, .Ha]
def v0_10_w45 : WordOf .Arabic := [.Alif, .Kha, .Waw, .Ha]
def v0_10_w46 : WordOf .Arabic := [.Fa, .Lam, .Alif, .Mim, .Ha]
def v0_10_w47 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Dal, .Seen]
def v0_10_w48 : WordOf .Arabic := [.Mim, .Nun]
def v0_10_w49 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_10_w50 : WordOf .Arabic := [.Waw, .Sad, .Ya, .Ha]
def v0_10_w51 : WordOf .Arabic := [.Ya, .Waw, .Sad, .Ya]
def v0_10_w52 : WordOf .Arabic := [.Ba, .Ha, .Alif]
def v0_10_w53 : WordOf .Arabic := [.Alif, .Waw]
def v0_10_w54 : WordOf .Arabic := [.Dal, .Ya, .Nun]
def v0_10_w55 : WordOf .Arabic := [.Alif, .Ba, .Alif, .Waw, .Kaf, .Mim]
def v0_10_w56 : WordOf .Arabic := [.Waw, .Alif, .Ba, .Nun, .Alif, .Waw, .Kaf, .Mim]
def v0_10_w57 : WordOf .Arabic := [.Lam, .Alif]
def v0_10_w58 : WordOf .Arabic := [.Ta, .Dal, .Ra, .Waw, .Nun]
def v0_10_w59 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Mim]
def v0_10_w60 : WordOf .Arabic := [.Alif, .Qaf, .Ra, .Ba]
def v0_10_w61 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_10_w62 : WordOf .Arabic := [.Nun, .Fa, .Ain, .Alif]
def v0_10_w63 : WordOf .Arabic := [.Fa, .Ra, .Ya, .Dad, .Ha]
def v0_10_w64 : WordOf .Arabic := [.Mim, .Nun]
def v0_10_w65 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_10_w66 : WordOf .Arabic := [.Alif, .Nun]
def v0_10_w67 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_10_w68 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_10_w69 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim, .Alif]
def v0_10_w70 : WordOf .Arabic := [.Hha, .Kaf, .Ya, .Mim, .Alif]
def v0_10 : VerseOf .Arabic := [v0_10_w0, v0_10_w1, v0_10_w2, v0_10_w3, v0_10_w4, v0_10_w5, v0_10_w6, v0_10_w7, v0_10_w8, v0_10_w9, v0_10_w10, v0_10_w11, v0_10_w12, v0_10_w13, v0_10_w14, v0_10_w15, v0_10_w16, v0_10_w17, v0_10_w18, v0_10_w19, v0_10_w20, v0_10_w21, v0_10_w22, v0_10_w23, v0_10_w24, v0_10_w25, v0_10_w26, v0_10_w27, v0_10_w28, v0_10_w29, v0_10_w30, v0_10_w31, v0_10_w32, v0_10_w33, v0_10_w34, v0_10_w35, v0_10_w36, v0_10_w37, v0_10_w38, v0_10_w39, v0_10_w40, v0_10_w41, v0_10_w42, v0_10_w43, v0_10_w44, v0_10_w45, v0_10_w46, v0_10_w47, v0_10_w48, v0_10_w49, v0_10_w50, v0_10_w51, v0_10_w52, v0_10_w53, v0_10_w54, v0_10_w55, v0_10_w56, v0_10_w57, v0_10_w58, v0_10_w59, v0_10_w60, v0_10_w61, v0_10_w62, v0_10_w63, v0_10_w64, v0_10_w65, v0_10_w66, v0_10_w67, v0_10_w68, v0_10_w69, v0_10_w70]
theorem v0_10_pair : verseCount .Arabic v0_10 = 271 ∧ verseTotal .Arabic v0_10 = 16321 := ⟨rfl, rfl⟩

/-- 4:12 (Pym 299, 18892) — word-decomposed (long verse). -/
def v0_11_w0 : WordOf .Arabic := [.Waw, .Lam, .Kaf, .Mim]
def v0_11_w1 : WordOf .Arabic := [.Nun, .Sad, .Fa]
def v0_11_w2 : WordOf .Arabic := [.Mim, .Alif]
def v0_11_w3 : WordOf .Arabic := [.Ta, .Ra, .Kaf]
def v0_11_w4 : WordOf .Arabic := [.Alif, .Zay, .Waw, .Alif, .Jim, .Kaf, .Mim]
def v0_11_w5 : WordOf .Arabic := [.Alif, .Nun]
def v0_11_w6 : WordOf .Arabic := [.Lam, .Mim]
def v0_11_w7 : WordOf .Arabic := [.Ya, .Kaf, .Nun]
def v0_11_w8 : WordOf .Arabic := [.Lam, .Ha, .Nun]
def v0_11_w9 : WordOf .Arabic := [.Waw, .Lam, .Dal]
def v0_11_w10 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_11_w11 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_11_w12 : WordOf .Arabic := [.Lam, .Ha, .Nun]
def v0_11_w13 : WordOf .Arabic := [.Waw, .Lam, .Dal]
def v0_11_w14 : WordOf .Arabic := [.Fa, .Lam, .Kaf, .Mim]
def v0_11_w15 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Ba, .Ain]
def v0_11_w16 : WordOf .Arabic := [.Mim, .Mim, .Alif]
def v0_11_w17 : WordOf .Arabic := [.Ta, .Ra, .Kaf, .Nun]
def v0_11_w18 : WordOf .Arabic := [.Mim, .Nun]
def v0_11_w19 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_11_w20 : WordOf .Arabic := [.Waw, .Sad, .Ya, .Ha]
def v0_11_w21 : WordOf .Arabic := [.Ya, .Waw, .Sad, .Ya, .Nun]
def v0_11_w22 : WordOf .Arabic := [.Ba, .Ha, .Alif]
def v0_11_w23 : WordOf .Arabic := [.Alif, .Waw]
def v0_11_w24 : WordOf .Arabic := [.Dal, .Ya, .Nun]
def v0_11_w25 : WordOf .Arabic := [.Waw, .Lam, .Ha, .Nun]
def v0_11_w26 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Ba, .Ain]
def v0_11_w27 : WordOf .Arabic := [.Mim, .Mim, .Alif]
def v0_11_w28 : WordOf .Arabic := [.Ta, .Ra, .Kaf, .Ta, .Mim]
def v0_11_w29 : WordOf .Arabic := [.Alif, .Nun]
def v0_11_w30 : WordOf .Arabic := [.Lam, .Mim]
def v0_11_w31 : WordOf .Arabic := [.Ya, .Kaf, .Nun]
def v0_11_w32 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_11_w33 : WordOf .Arabic := [.Waw, .Lam, .Dal]
def v0_11_w34 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_11_w35 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_11_w36 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_11_w37 : WordOf .Arabic := [.Waw, .Lam, .Dal]
def v0_11_w38 : WordOf .Arabic := [.Fa, .Lam, .Ha, .Nun]
def v0_11_w39 : WordOf .Arabic := [.Alif, .Lam, .Tha, .Mim, .Nun]
def v0_11_w40 : WordOf .Arabic := [.Mim, .Mim, .Alif]
def v0_11_w41 : WordOf .Arabic := [.Ta, .Ra, .Kaf, .Ta, .Mim]
def v0_11_w42 : WordOf .Arabic := [.Mim, .Nun]
def v0_11_w43 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_11_w44 : WordOf .Arabic := [.Waw, .Sad, .Ya, .Ha]
def v0_11_w45 : WordOf .Arabic := [.Ta, .Waw, .Sad, .Waw, .Nun]
def v0_11_w46 : WordOf .Arabic := [.Ba, .Ha, .Alif]
def v0_11_w47 : WordOf .Arabic := [.Alif, .Waw]
def v0_11_w48 : WordOf .Arabic := [.Dal, .Ya, .Nun]
def v0_11_w49 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_11_w50 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_11_w51 : WordOf .Arabic := [.Ra, .Jim, .Lam]
def v0_11_w52 : WordOf .Arabic := [.Ya, .Waw, .Ra, .Tha]
def v0_11_w53 : WordOf .Arabic := [.Kaf, .Lam, .Alif, .Lam, .Ha]
def v0_11_w54 : WordOf .Arabic := [.Alif, .Waw]
def v0_11_w55 : WordOf .Arabic := [.Alif, .Mim, .Ra, .Alif, .Ha]
def v0_11_w56 : WordOf .Arabic := [.Waw, .Lam, .Ha]
def v0_11_w57 : WordOf .Arabic := [.Alif, .Kha]
def v0_11_w58 : WordOf .Arabic := [.Alif, .Waw]
def v0_11_w59 : WordOf .Arabic := [.Alif, .Kha, .Ta]
def v0_11_w60 : WordOf .Arabic := [.Fa, .Lam, .Kaf, .Lam]
def v0_11_w61 : WordOf .Arabic := [.Waw, .Alif, .Hha, .Dal]
def v0_11_w62 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim, .Alif]
def v0_11_w63 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Dal, .Seen]
def v0_11_w64 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_11_w65 : WordOf .Arabic := [.Kaf, .Alif, .Nun, .Waw, .Alif]
def v0_11_w66 : WordOf .Arabic := [.Alif, .Kaf, .Tha, .Ra]
def v0_11_w67 : WordOf .Arabic := [.Mim, .Nun]
def v0_11_w68 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_11_w69 : WordOf .Arabic := [.Fa, .Ha, .Mim]
def v0_11_w70 : WordOf .Arabic := [.Shin, .Ra, .Kaf, .Alif, .Alif]
def v0_11_w71 : WordOf .Arabic := [.Fa, .Ya]
def v0_11_w72 : WordOf .Arabic := [.Alif, .Lam, .Tha, .Lam, .Tha]
def v0_11_w73 : WordOf .Arabic := [.Mim, .Nun]
def v0_11_w74 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_11_w75 : WordOf .Arabic := [.Waw, .Sad, .Ya, .Ha]
def v0_11_w76 : WordOf .Arabic := [.Ya, .Waw, .Sad, .Ya]
def v0_11_w77 : WordOf .Arabic := [.Ba, .Ha, .Alif]
def v0_11_w78 : WordOf .Arabic := [.Alif, .Waw]
def v0_11_w79 : WordOf .Arabic := [.Dal, .Ya, .Nun]
def v0_11_w80 : WordOf .Arabic := [.Ghain, .Ya, .Ra]
def v0_11_w81 : WordOf .Arabic := [.Mim, .Dad, .Alif, .Ra]
def v0_11_w82 : WordOf .Arabic := [.Waw, .Sad, .Ya, .Ha]
def v0_11_w83 : WordOf .Arabic := [.Mim, .Nun]
def v0_11_w84 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_11_w85 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_11_w86 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim]
def v0_11_w87 : WordOf .Arabic := [.Hha, .Lam, .Ya, .Mim]
def v0_11 : VerseOf .Arabic := [v0_11_w0, v0_11_w1, v0_11_w2, v0_11_w3, v0_11_w4, v0_11_w5, v0_11_w6, v0_11_w7, v0_11_w8, v0_11_w9, v0_11_w10, v0_11_w11, v0_11_w12, v0_11_w13, v0_11_w14, v0_11_w15, v0_11_w16, v0_11_w17, v0_11_w18, v0_11_w19, v0_11_w20, v0_11_w21, v0_11_w22, v0_11_w23, v0_11_w24, v0_11_w25, v0_11_w26, v0_11_w27, v0_11_w28, v0_11_w29, v0_11_w30, v0_11_w31, v0_11_w32, v0_11_w33, v0_11_w34, v0_11_w35, v0_11_w36, v0_11_w37, v0_11_w38, v0_11_w39, v0_11_w40, v0_11_w41, v0_11_w42, v0_11_w43, v0_11_w44, v0_11_w45, v0_11_w46, v0_11_w47, v0_11_w48, v0_11_w49, v0_11_w50, v0_11_w51, v0_11_w52, v0_11_w53, v0_11_w54, v0_11_w55, v0_11_w56, v0_11_w57, v0_11_w58, v0_11_w59, v0_11_w60, v0_11_w61, v0_11_w62, v0_11_w63, v0_11_w64, v0_11_w65, v0_11_w66, v0_11_w67, v0_11_w68, v0_11_w69, v0_11_w70, v0_11_w71, v0_11_w72, v0_11_w73, v0_11_w74, v0_11_w75, v0_11_w76, v0_11_w77, v0_11_w78, v0_11_w79, v0_11_w80, v0_11_w81, v0_11_w82, v0_11_w83, v0_11_w84, v0_11_w85, v0_11_w86, v0_11_w87]
theorem v0_11_pair : verseCount .Arabic v0_11 = 299 ∧ verseTotal .Arabic v0_11 = 18892 := ⟨rfl, rfl⟩

/-- 4:13 (Pym 79, 6726). -/
def v0_12 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Tta, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Ya, .Dal, .Kha, .Lam, .Ha],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 79 ∧ verseTotal .Arabic v0_12 = 6726 := ⟨rfl, rfl⟩

/-- 4:14 (Pym 55, 3708). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Sad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Ya, .Ta, .Ain, .Dal],
    [.Hha, .Dal, .Waw, .Dal, .Ha],
    [.Ya, .Dal, .Kha, .Lam, .Ha],
    [.Nun, .Alif, .Ra, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 55 ∧ verseTotal .Arabic v0_13 = 3708 := ⟨rfl, rfl⟩

/-- 4:15 (Pym 107, 6164). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Alif, .Ta, .Ya],
    [.Ya, .Alif, .Ta, .Ya, .Nun],
    [.Alif, .Lam, .Fa, .Alif, .Hha, .Shin, .Ha],
    [.Mim, .Nun],
    [.Nun, .Seen, .Alif, .Ya, .Kaf, .Mim],
    [.Fa, .Alif, .Seen, .Ta, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Alif, .Ra, .Ba, .Ain, .Ha],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Fa, .Alif, .Nun],
    [.Shin, .Ha, .Dal, .Waw, .Alif],
    [.Fa, .Alif, .Mim, .Seen, .Kaf, .Waw, .Ha, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Ya, .Waw, .Ta],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ta, .Waw, .Fa, .Alif, .Ha, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Waw],
    [.Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 107 ∧ verseTotal .Arabic v0_14 = 6164 := ⟨rfl, rfl⟩

/-- 4:16 (Pym 70, 5131). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Dhal, .Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Alif, .Nun, .Ha, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Fa, .Alif, .Dhal, .Waw, .Ha, .Mim, .Alif],
    [.Fa, .Alif, .Nun],
    [.Ta, .Alif, .Ba, .Alif],
    [.Waw, .Alif, .Sad, .Lam, .Hha, .Alif],
    [.Fa, .Alif, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ta, .Waw, .Alif, .Ba, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 70 ∧ verseTotal .Arabic v0_15 = 5131 := ⟨rfl, rfl⟩

/-- 4:17 (Pym 90, 4457). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Ta, .Waw, .Ba, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Waw, .Alif],
    [.Ba, .Jim, .Ha, .Alif, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ya, .Ta, .Waw, .Ba, .Waw, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ba],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Ta, .Waw, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 90 ∧ verseTotal .Arabic v0_16 = 4457 := ⟨rfl, rfl⟩

/-- 4:18 (Pym 106, 9443). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Seen, .Ta],
    [.Alif, .Lam, .Ta, .Waw, .Ba, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Hha, .Dad, .Ra],
    [.Alif, .Hha, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Ta, .Ba, .Ta],
    [.Alif, .Lam, .Alif, .Nun],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Mim, .Waw, .Ta, .Waw, .Nun],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Fa, .Alif, .Ra],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 106 ∧ verseTotal .Arabic v0_17 = 9443 := ⟨rfl, rfl⟩

/-- 4:19 (Pym 157, 13009). -/
def v0_18 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Hha, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Ra, .Tha, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Kaf, .Ra, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Dad, .Lam, .Waw, .Ha, .Nun],
    [.Lam, .Ta, .Dhal, .Ha, .Ba, .Waw, .Alif],
    [.Ba, .Ba, .Ain, .Dad],
    [.Mim, .Alif],
    [.Alif, .Ta, .Ya, .Ta, .Mim, .Waw, .Ha, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Nun],
    [.Ba, .Fa, .Alif, .Hha, .Shin, .Ha],
    [.Mim, .Ba, .Ya, .Nun, .Ha],
    [.Waw, .Ain, .Alif, .Shin, .Ra, .Waw, .Ha, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Fa, .Alif, .Nun],
    [.Kaf, .Ra, .Ha, .Ta, .Mim, .Waw, .Ha, .Nun],
    [.Fa, .Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Ra, .Ha, .Waw, .Alif],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya, .Ha],
    [.Kha, .Ya, .Ra, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 157 ∧ verseTotal .Arabic v0_18 = 13009 := ⟨rfl, rfl⟩

/-- 4:20 (Pym 83, 7738). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Ra, .Dal, .Ta, .Mim],
    [.Alif, .Seen, .Ta, .Ba, .Dal, .Alif, .Lam],
    [.Zay, .Waw, .Jim],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Zay, .Waw, .Jim],
    [.Waw, .Alif, .Ta, .Ya, .Ta, .Mim],
    [.Alif, .Hha, .Dal, .Alif, .Ha, .Nun],
    [.Qaf, .Nun, .Tta, .Alif, .Ra, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Alif, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Ta, .Alif, .Kha, .Dhal, .Waw, .Nun, .Ha],
    [.Ba, .Ha, .Ta, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Tha, .Mim, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 83 ∧ verseTotal .Arabic v0_19 = 7738 := ⟨rfl, rfl⟩

/-- 4:21 (Pym 49, 8824). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Ya, .Fa],
    [.Ta, .Alif, .Kha, .Dhal, .Waw, .Nun, .Ha],
    [.Waw, .Qaf, .Dal],
    [.Alif, .Fa, .Dad, .Ya],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Waw, .Alif, .Kha, .Dhal, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Alif],
    [.Ghain, .Lam, .Ya, .Zah, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 49 ∧ verseTotal .Arabic v0_20 = 8824 := ⟨rfl, rfl⟩

/-- 4:22 (Pym 63, 2530). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Kaf, .Hha, .Waw, .Alif],
    [.Mim, .Alif],
    [.Nun, .Kaf, .Hha],
    [.Alif, .Ba, .Alif, .Waw, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Qaf, .Dal],
    [.Seen, .Lam, .Fa],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Alif, .Hha, .Shin, .Ha],
    [.Waw, .Mim, .Qaf, .Ta, .Alif],
    [.Waw, .Seen, .Alif, .Alif],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 63 ∧ verseTotal .Arabic v0_21 = 2530 := ⟨rfl, rfl⟩

/-- 4:23 (Pym 265, 22484) — word-decomposed (long verse). -/
def v0_22_w0 : WordOf .Arabic := [.Hha, .Ra, .Mim, .Ta]
def v0_22_w1 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_22_w2 : WordOf .Arabic := [.Alif, .Mim, .Ha, .Alif, .Ta, .Kaf, .Mim]
def v0_22_w3 : WordOf .Arabic := [.Waw, .Ba, .Nun, .Alif, .Ta, .Kaf, .Mim]
def v0_22_w4 : WordOf .Arabic := [.Waw, .Alif, .Kha, .Waw, .Alif, .Ta, .Kaf, .Mim]
def v0_22_w5 : WordOf .Arabic := [.Waw, .Ain, .Mim, .Alif, .Ta, .Kaf, .Mim]
def v0_22_w6 : WordOf .Arabic := [.Waw, .Kha, .Alif, .Lam, .Alif, .Ta, .Kaf, .Mim]
def v0_22_w7 : WordOf .Arabic := [.Waw, .Ba, .Nun, .Alif, .Ta]
def v0_22_w8 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kha]
def v0_22_w9 : WordOf .Arabic := [.Waw, .Ba, .Nun, .Alif, .Ta]
def v0_22_w10 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kha, .Ta]
def v0_22_w11 : WordOf .Arabic := [.Waw, .Alif, .Mim, .Ha, .Alif, .Ta, .Kaf, .Mim]
def v0_22_w12 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Alif, .Ta, .Ya]
def v0_22_w13 : WordOf .Arabic := [.Alif, .Ra, .Dad, .Ain, .Nun, .Kaf, .Mim]
def v0_22_w14 : WordOf .Arabic := [.Waw, .Alif, .Kha, .Waw, .Alif, .Ta, .Kaf, .Mim]
def v0_22_w15 : WordOf .Arabic := [.Mim, .Nun]
def v0_22_w16 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Dad, .Alif, .Ain, .Ha]
def v0_22_w17 : WordOf .Arabic := [.Waw, .Alif, .Mim, .Ha, .Alif, .Ta]
def v0_22_w18 : WordOf .Arabic := [.Nun, .Seen, .Alif, .Ya, .Kaf, .Mim]
def v0_22_w19 : WordOf .Arabic := [.Waw, .Ra, .Ba, .Alif, .Ya, .Ba, .Kaf, .Mim]
def v0_22_w20 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Alif, .Ta, .Ya]
def v0_22_w21 : WordOf .Arabic := [.Fa, .Ya]
def v0_22_w22 : WordOf .Arabic := [.Hha, .Jim, .Waw, .Ra, .Kaf, .Mim]
def v0_22_w23 : WordOf .Arabic := [.Mim, .Nun]
def v0_22_w24 : WordOf .Arabic := [.Nun, .Seen, .Alif, .Ya, .Kaf, .Mim]
def v0_22_w25 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Alif, .Ta, .Ya]
def v0_22_w26 : WordOf .Arabic := [.Dal, .Kha, .Lam, .Ta, .Mim]
def v0_22_w27 : WordOf .Arabic := [.Ba, .Ha, .Nun]
def v0_22_w28 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_22_w29 : WordOf .Arabic := [.Lam, .Mim]
def v0_22_w30 : WordOf .Arabic := [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif]
def v0_22_w31 : WordOf .Arabic := [.Dal, .Kha, .Lam, .Ta, .Mim]
def v0_22_w32 : WordOf .Arabic := [.Ba, .Ha, .Nun]
def v0_22_w33 : WordOf .Arabic := [.Fa, .Lam, .Alif]
def v0_22_w34 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Hha]
def v0_22_w35 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_22_w36 : WordOf .Arabic := [.Waw, .Hha, .Lam, .Alif, .Ya, .Lam]
def v0_22_w37 : WordOf .Arabic := [.Alif, .Ba, .Nun, .Alif, .Ya, .Kaf, .Mim]
def v0_22_w38 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_22_w39 : WordOf .Arabic := [.Mim, .Nun]
def v0_22_w40 : WordOf .Arabic := [.Alif, .Sad, .Lam, .Alif, .Ba, .Kaf, .Mim]
def v0_22_w41 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_22_w42 : WordOf .Arabic := [.Ta, .Jim, .Mim, .Ain, .Waw, .Alif]
def v0_22_w43 : WordOf .Arabic := [.Ba, .Ya, .Nun]
def v0_22_w44 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kha, .Ta, .Ya, .Nun]
def v0_22_w45 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_22_w46 : WordOf .Arabic := [.Mim, .Alif]
def v0_22_w47 : WordOf .Arabic := [.Qaf, .Dal]
def v0_22_w48 : WordOf .Arabic := [.Seen, .Lam, .Fa]
def v0_22_w49 : WordOf .Arabic := [.Alif, .Nun]
def v0_22_w50 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_22_w51 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_22_w52 : WordOf .Arabic := [.Ghain, .Fa, .Waw, .Ra, .Alif]
def v0_22_w53 : WordOf .Arabic := [.Ra, .Hha, .Ya, .Mim, .Alif]
def v0_22 : VerseOf .Arabic := [v0_22_w0, v0_22_w1, v0_22_w2, v0_22_w3, v0_22_w4, v0_22_w5, v0_22_w6, v0_22_w7, v0_22_w8, v0_22_w9, v0_22_w10, v0_22_w11, v0_22_w12, v0_22_w13, v0_22_w14, v0_22_w15, v0_22_w16, v0_22_w17, v0_22_w18, v0_22_w19, v0_22_w20, v0_22_w21, v0_22_w22, v0_22_w23, v0_22_w24, v0_22_w25, v0_22_w26, v0_22_w27, v0_22_w28, v0_22_w29, v0_22_w30, v0_22_w31, v0_22_w32, v0_22_w33, v0_22_w34, v0_22_w35, v0_22_w36, v0_22_w37, v0_22_w38, v0_22_w39, v0_22_w40, v0_22_w41, v0_22_w42, v0_22_w43, v0_22_w44, v0_22_w45, v0_22_w46, v0_22_w47, v0_22_w48, v0_22_w49, v0_22_w50, v0_22_w51, v0_22_w52, v0_22_w53]
theorem v0_22_pair : verseCount .Arabic v0_22 = 265 ∧ verseTotal .Arabic v0_22 = 22484 := ⟨rfl, rfl⟩

/-- 4:24 (Pym 185, 14678). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Mim, .Hha, .Sad, .Nun, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Mim, .Lam, .Kaf, .Ta],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Hha, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Waw, .Ra, .Alif, .Alif],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Mim, .Hha, .Sad, .Nun, .Ya, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Seen, .Alif, .Fa, .Hha, .Ya, .Nun],
    [.Fa, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Mim, .Ta, .Ain, .Ta, .Mim],
    [.Ba, .Ha],
    [.Mim, .Nun, .Ha, .Nun],
    [.Fa, .Alif, .Ta, .Waw, .Ha, .Nun],
    [.Alif, .Jim, .Waw, .Ra, .Ha, .Nun],
    [.Fa, .Ra, .Ya, .Dad, .Ha],
    [.Waw, .Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Ya, .Mim, .Alif],
    [.Ta, .Ra, .Alif, .Dad, .Ya, .Ta, .Mim],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Fa, .Ra, .Ya, .Dad, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 185 ∧ verseTotal .Arabic v0_23 = 14678 := ⟨rfl, rfl⟩

/-- 4:25 (Pym 264, 24232) — word-decomposed (long verse). -/
def v0_24_w0 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_24_w1 : WordOf .Arabic := [.Lam, .Mim]
def v0_24_w2 : WordOf .Arabic := [.Ya, .Seen, .Ta, .Tta, .Ain]
def v0_24_w3 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_24_w4 : WordOf .Arabic := [.Tta, .Waw, .Lam, .Alif]
def v0_24_w5 : WordOf .Arabic := [.Alif, .Nun]
def v0_24_w6 : WordOf .Arabic := [.Ya, .Nun, .Kaf, .Hha]
def v0_24_w7 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Hha, .Sad, .Nun, .Alif, .Ta]
def v0_24_w8 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta]
def v0_24_w9 : WordOf .Arabic := [.Fa, .Mim, .Nun]
def v0_24_w10 : WordOf .Arabic := [.Mim, .Alif]
def v0_24_w11 : WordOf .Arabic := [.Mim, .Lam, .Kaf, .Ta]
def v0_24_w12 : WordOf .Arabic := [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim]
def v0_24_w13 : WordOf .Arabic := [.Mim, .Nun]
def v0_24_w14 : WordOf .Arabic := [.Fa, .Ta, .Ya, .Alif, .Ta, .Kaf, .Mim]
def v0_24_w15 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta]
def v0_24_w16 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_24_w17 : WordOf .Arabic := [.Alif, .Ain, .Lam, .Mim]
def v0_24_w18 : WordOf .Arabic := [.Ba, .Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim]
def v0_24_w19 : WordOf .Arabic := [.Ba, .Ain, .Dad, .Kaf, .Mim]
def v0_24_w20 : WordOf .Arabic := [.Mim, .Nun]
def v0_24_w21 : WordOf .Arabic := [.Ba, .Ain, .Dad]
def v0_24_w22 : WordOf .Arabic := [.Fa, .Alif, .Nun, .Kaf, .Hha, .Waw, .Ha, .Nun]
def v0_24_w23 : WordOf .Arabic := [.Ba, .Alif, .Dhal, .Nun]
def v0_24_w24 : WordOf .Arabic := [.Alif, .Ha, .Lam, .Ha, .Nun]
def v0_24_w25 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Waw, .Ha, .Nun]
def v0_24_w26 : WordOf .Arabic := [.Alif, .Jim, .Waw, .Ra, .Ha, .Nun]
def v0_24_w27 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa]
def v0_24_w28 : WordOf .Arabic := [.Mim, .Hha, .Sad, .Nun, .Alif, .Ta]
def v0_24_w29 : WordOf .Arabic := [.Ghain, .Ya, .Ra]
def v0_24_w30 : WordOf .Arabic := [.Mim, .Seen, .Alif, .Fa, .Hha, .Alif, .Ta]
def v0_24_w31 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_24_w32 : WordOf .Arabic := [.Mim, .Ta, .Kha, .Dhal, .Alif, .Ta]
def v0_24_w33 : WordOf .Arabic := [.Alif, .Kha, .Dal, .Alif, .Nun]
def v0_24_w34 : WordOf .Arabic := [.Fa, .Alif, .Dhal, .Alif]
def v0_24_w35 : WordOf .Arabic := [.Alif, .Hha, .Sad, .Nun]
def v0_24_w36 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_24_w37 : WordOf .Arabic := [.Alif, .Ta, .Ya, .Nun]
def v0_24_w38 : WordOf .Arabic := [.Ba, .Fa, .Alif, .Hha, .Shin, .Ha]
def v0_24_w39 : WordOf .Arabic := [.Fa, .Ain, .Lam, .Ya, .Ha, .Nun]
def v0_24_w40 : WordOf .Arabic := [.Nun, .Sad, .Fa]
def v0_24_w41 : WordOf .Arabic := [.Mim, .Alif]
def v0_24_w42 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_24_w43 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Hha, .Sad, .Nun, .Alif, .Ta]
def v0_24_w44 : WordOf .Arabic := [.Mim, .Nun]
def v0_24_w45 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba]
def v0_24_w46 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_24_w47 : WordOf .Arabic := [.Lam, .Mim, .Nun]
def v0_24_w48 : WordOf .Arabic := [.Kha, .Shin, .Ya]
def v0_24_w49 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Nun, .Ta]
def v0_24_w50 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_24_w51 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_24_w52 : WordOf .Arabic := [.Ta, .Sad, .Ba, .Ra, .Waw, .Alif]
def v0_24_w53 : WordOf .Arabic := [.Kha, .Ya, .Ra]
def v0_24_w54 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_24_w55 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_24_w56 : WordOf .Arabic := [.Ghain, .Fa, .Waw, .Ra]
def v0_24_w57 : WordOf .Arabic := [.Ra, .Hha, .Ya, .Mim]
def v0_24 : VerseOf .Arabic := [v0_24_w0, v0_24_w1, v0_24_w2, v0_24_w3, v0_24_w4, v0_24_w5, v0_24_w6, v0_24_w7, v0_24_w8, v0_24_w9, v0_24_w10, v0_24_w11, v0_24_w12, v0_24_w13, v0_24_w14, v0_24_w15, v0_24_w16, v0_24_w17, v0_24_w18, v0_24_w19, v0_24_w20, v0_24_w21, v0_24_w22, v0_24_w23, v0_24_w24, v0_24_w25, v0_24_w26, v0_24_w27, v0_24_w28, v0_24_w29, v0_24_w30, v0_24_w31, v0_24_w32, v0_24_w33, v0_24_w34, v0_24_w35, v0_24_w36, v0_24_w37, v0_24_w38, v0_24_w39, v0_24_w40, v0_24_w41, v0_24_w42, v0_24_w43, v0_24_w44, v0_24_w45, v0_24_w46, v0_24_w47, v0_24_w48, v0_24_w49, v0_24_w50, v0_24_w51, v0_24_w52, v0_24_w53, v0_24_w54, v0_24_w55, v0_24_w56, v0_24_w57]
theorem v0_24_pair : verseCount .Arabic v0_24 = 264 ∧ verseTotal .Arabic v0_24 = 24232 := ⟨rfl, rfl⟩

/-- 4:26 (Pym 61, 2704). -/
def v0_25 : VerseOf .Arabic := [
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Ba, .Ya, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ya, .Ha, .Dal, .Ya, .Kaf, .Mim],
    [.Seen, .Nun, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Waw, .Ya, .Ta, .Waw, .Ba],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 61 ∧ verseTotal .Arabic v0_25 = 2704 := ⟨rfl, rfl⟩

/-- 4:27 (Pym 60, 4877). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ya, .Ta, .Waw, .Ba],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Shin, .Ha, .Waw, .Alif, .Ta],
    [.Alif, .Nun],
    [.Ta, .Mim, .Ya, .Lam, .Waw, .Alif],
    [.Mim, .Ya, .Lam, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 60 ∧ verseTotal .Arabic v0_26 = 4877 := ⟨rfl, rfl⟩

/-- 4:28 (Pym 34, 3181). -/
def v0_27 : VerseOf .Arabic := [
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Kha, .Fa, .Fa],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Waw, .Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Dad, .Ain, .Ya, .Fa, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 34 ∧ verseTotal .Arabic v0_27 = 3181 := ⟨rfl, rfl⟩

/-- 4:29 (Pym 99, 6314). -/
def v0_28 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Ta, .Jim, .Alif, .Ra, .Ha],
    [.Ain, .Nun],
    [.Ta, .Ra, .Alif, .Dad],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Kaf, .Mim],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 99 ∧ verseTotal .Arabic v0_28 = 6314 := ⟨rfl, rfl⟩

/-- 4:30 (Pym 53, 4092). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Fa, .Ain, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Dal, .Waw, .Alif, .Nun, .Alif],
    [.Waw, .Zah, .Lam, .Mim, .Alif],
    [.Fa, .Seen, .Waw, .Fa],
    [.Nun, .Sad, .Lam, .Ya, .Ha],
    [.Nun, .Alif, .Ra, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 53 ∧ verseTotal .Arabic v0_29 = 4092 := ⟨rfl, rfl⟩

/-- 4:31 (Pym 56, 4590). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Jim, .Ta, .Nun, .Ba, .Waw, .Alif],
    [.Kaf, .Ba, .Alif, .Ya, .Ra],
    [.Mim, .Alif],
    [.Ta, .Nun, .Ha, .Waw, .Nun],
    [.Ain, .Nun, .Ha],
    [.Nun, .Kaf, .Fa, .Ra],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Waw, .Nun, .Dal, .Kha, .Lam, .Kaf, .Mim],
    [.Mim, .Dal, .Kha, .Lam, .Alif],
    [.Kaf, .Ra, .Ya, .Mim, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 56 ∧ verseTotal .Arabic v0_30 = 4590 := ⟨rfl, rfl⟩

/-- 4:32 (Pym 108, 7711). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Alif],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Lam, .Lam, .Ra, .Jim, .Alif, .Lam],
    [.Nun, .Sad, .Ya, .Ba],
    [.Mim, .Mim, .Alif],
    [.Alif, .Kaf, .Ta, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Lam, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Nun, .Sad, .Ya, .Ba],
    [.Mim, .Mim, .Alif],
    [.Alif, .Kaf, .Ta, .Seen, .Ba, .Nun],
    [.Waw, .Alif, .Seen, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 108 ∧ verseTotal .Arabic v0_31 = 7711 := ⟨rfl, rfl⟩

/-- 4:33 (Pym 88, 4788). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Lam],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Waw, .Alif, .Lam, .Ya],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ra, .Kaf],
    [.Alif, .Lam, .Waw, .Alif, .Lam, .Dal, .Alif, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Qaf, .Ra, .Ba, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Qaf, .Dal, .Ta],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Fa, .Alif, .Ta, .Waw, .Ha, .Mim],
    [.Nun, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Shin, .Ha, .Ya, .Dal, .Alif]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 88 ∧ verseTotal .Arabic v0_32 = 4788 := ⟨rfl, rfl⟩

/-- 4:34 (Pym 192, 17457). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ra, .Jim, .Alif, .Lam],
    [.Qaf, .Waw, .Alif, .Mim, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Waw, .Ba, .Mim, .Alif],
    [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Qaf, .Alif, .Nun, .Ta, .Alif, .Ta],
    [.Hha, .Alif, .Fa, .Zah, .Alif, .Ta],
    [.Lam, .Lam, .Ghain, .Ya, .Ba],
    [.Ba, .Mim, .Alif],
    [.Hha, .Fa, .Zah],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Alif, .Ta, .Ya],
    [.Ta, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Nun, .Shin, .Waw, .Zay, .Ha, .Nun],
    [.Fa, .Ain, .Zah, .Waw, .Ha, .Nun],
    [.Waw, .Alif, .Ha, .Jim, .Ra, .Waw, .Ha, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dad, .Alif, .Jim, .Ain],
    [.Waw, .Alif, .Dad, .Ra, .Ba, .Waw, .Ha, .Nun],
    [.Fa, .Alif, .Nun],
    [.Alif, .Tta, .Ain, .Nun, .Kaf, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Ba, .Ghain, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 192 ∧ verseTotal .Arabic v0_33 = 17457 := ⟨rfl, rfl⟩

/-- 4:35 (Pym 92, 4782). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kha, .Fa, .Ta, .Mim],
    [.Shin, .Qaf, .Alif, .Qaf],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Fa, .Alif, .Ba, .Ain, .Tha, .Waw, .Alif],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam, .Ha],
    [.Waw, .Hha, .Kaf, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal, .Alif],
    [.Alif, .Sad, .Lam, .Alif, .Hha, .Alif],
    [.Ya, .Waw, .Fa, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Kha, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 92 ∧ verseTotal .Arabic v0_34 = 4782 := ⟨rfl, rfl⟩

/-- 4:36 (Pym 158, 8512). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Ba, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Ba, .Alif, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Hha, .Seen, .Alif, .Nun, .Alif],
    [.Waw, .Ba, .Dhal, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Jim, .Alif, .Ra],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Jim, .Alif, .Ra],
    [.Alif, .Lam, .Jim, .Nun, .Ba],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Hha, .Ba],
    [.Ba, .Alif, .Lam, .Jim, .Nun, .Ba],
    [.Waw, .Alif, .Ba, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Waw, .Mim, .Alif],
    [.Mim, .Lam, .Kaf, .Ta],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Kha, .Ta, .Alif, .Lam, .Alif],
    [.Fa, .Kha, .Waw, .Ra, .Alif]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 158 ∧ verseTotal .Arabic v0_35 = 8512 := ⟨rfl, rfl⟩

/-- 4:37 (Pym 78, 6533). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ba, .Kha, .Lam, .Waw, .Nun],
    [.Waw, .Ya, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Ba, .Kha, .Lam],
    [.Waw, .Ya, .Kaf, .Ta, .Mim, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Mim, .Ha, .Ya, .Nun, .Alif]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 78 ∧ verseTotal .Arabic v0_36 = 6533 := ⟨rfl, rfl⟩

/-- 4:38 (Pym 85, 4271). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Ra, .Ya, .Alif, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Mim, .Nun],
    [.Ya, .Kaf, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Lam, .Ha],
    [.Qaf, .Ra, .Ya, .Nun, .Alif],
    [.Fa, .Seen, .Alif, .Alif],
    [.Qaf, .Ra, .Ya, .Nun, .Alif]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 85 ∧ verseTotal .Arabic v0_37 = 4271 := ⟨rfl, rfl⟩

/-- 4:39 (Pym 68, 3114). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif, .Dhal, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Waw],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha, .Mim],
    [.Ain, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 68 ∧ verseTotal .Arabic v0_38 = 3114 := ⟨rfl, rfl⟩

/-- 4:40 (Pym 55, 6098). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim],
    [.Mim, .Tha, .Qaf, .Alif, .Lam],
    [.Dhal, .Ra, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Kaf],
    [.Hha, .Seen, .Nun, .Ha],
    [.Ya, .Dad, .Alif, .Ain, .Fa, .Ha, .Alif],
    [.Waw, .Ya, .Waw, .Ta],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Ha],
    [.Alif, .Jim, .Ra, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 55 ∧ verseTotal .Arabic v0_39 = 6098 := ⟨rfl, rfl⟩

/-- 4:41 (Pym 43, 2028). -/
def v0_40 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Ya, .Fa],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Ba, .Shin, .Ha, .Ya, .Dal],
    [.Waw, .Jim, .Ya, .Nun, .Alif],
    [.Ba, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Shin, .Ha, .Ya, .Dal, .Alif]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 43 ∧ verseTotal .Arabic v0_40 = 2028 := ⟨rfl, rfl⟩

/-- 4:42 (Pym 61, 5127). -/
def v0_41 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Waw, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Ain, .Sad, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Lam, .Waw],
    [.Ta, .Seen, .Waw, .Ya],
    [.Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kaf, .Ta, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Dal, .Ya, .Tha, .Alif]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 61 ∧ verseTotal .Arabic v0_41 = 5127 := ⟨rfl, rfl⟩

/-- 4:43 (Pym 205, 14517) — word-decomposed (long verse). -/
def v0_42_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_42_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_42_w2 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_42_w3 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_42_w4 : WordOf .Arabic := [.Lam, .Alif]
def v0_42_w5 : WordOf .Arabic := [.Ta, .Qaf, .Ra, .Ba, .Waw, .Alif]
def v0_42_w6 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha]
def v0_42_w7 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Ta, .Mim]
def v0_42_w8 : WordOf .Arabic := [.Seen, .Kaf, .Alif, .Ra, .Ya]
def v0_42_w9 : WordOf .Arabic := [.Hha, .Ta, .Ya]
def v0_42_w10 : WordOf .Arabic := [.Ta, .Ain, .Lam, .Mim, .Waw, .Alif]
def v0_42_w11 : WordOf .Arabic := [.Mim, .Alif]
def v0_42_w12 : WordOf .Arabic := [.Ta, .Qaf, .Waw, .Lam, .Waw, .Nun]
def v0_42_w13 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_42_w14 : WordOf .Arabic := [.Jim, .Nun, .Ba, .Alif]
def v0_42_w15 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_42_w16 : WordOf .Arabic := [.Ain, .Alif, .Ba, .Ra, .Ya]
def v0_42_w17 : WordOf .Arabic := [.Seen, .Ba, .Ya, .Lam]
def v0_42_w18 : WordOf .Arabic := [.Hha, .Ta, .Ya]
def v0_42_w19 : WordOf .Arabic := [.Ta, .Ghain, .Ta, .Seen, .Lam, .Waw, .Alif]
def v0_42_w20 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_42_w21 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_42_w22 : WordOf .Arabic := [.Mim, .Ra, .Dad, .Ya]
def v0_42_w23 : WordOf .Arabic := [.Alif, .Waw]
def v0_42_w24 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_42_w25 : WordOf .Arabic := [.Seen, .Fa, .Ra]
def v0_42_w26 : WordOf .Arabic := [.Alif, .Waw]
def v0_42_w27 : WordOf .Arabic := [.Jim, .Alif, .Alif]
def v0_42_w28 : WordOf .Arabic := [.Alif, .Hha, .Dal]
def v0_42_w29 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_42_w30 : WordOf .Arabic := [.Mim, .Nun]
def v0_42_w31 : WordOf .Arabic := [.Alif, .Lam, .Ghain, .Alif, .Ya, .Tta]
def v0_42_w32 : WordOf .Arabic := [.Alif, .Waw]
def v0_42_w33 : WordOf .Arabic := [.Lam, .Alif, .Mim, .Seen, .Ta, .Mim]
def v0_42_w34 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif]
def v0_42_w35 : WordOf .Arabic := [.Fa, .Lam, .Mim]
def v0_42_w36 : WordOf .Arabic := [.Ta, .Jim, .Dal, .Waw, .Alif]
def v0_42_w37 : WordOf .Arabic := [.Mim, .Alif, .Alif]
def v0_42_w38 : WordOf .Arabic := [.Fa, .Ta, .Ya, .Mim, .Mim, .Waw, .Alif]
def v0_42_w39 : WordOf .Arabic := [.Sad, .Ain, .Ya, .Dal, .Alif]
def v0_42_w40 : WordOf .Arabic := [.Tta, .Ya, .Ba, .Alif]
def v0_42_w41 : WordOf .Arabic := [.Fa, .Alif, .Mim, .Seen, .Hha, .Waw, .Alif]
def v0_42_w42 : WordOf .Arabic := [.Ba, .Waw, .Jim, .Waw, .Ha, .Kaf, .Mim]
def v0_42_w43 : WordOf .Arabic := [.Waw, .Alif, .Ya, .Dal, .Ya, .Kaf, .Mim]
def v0_42_w44 : WordOf .Arabic := [.Alif, .Nun]
def v0_42_w45 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_42_w46 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_42_w47 : WordOf .Arabic := [.Ain, .Fa, .Waw, .Alif]
def v0_42_w48 : WordOf .Arabic := [.Ghain, .Fa, .Waw, .Ra, .Alif]
def v0_42 : VerseOf .Arabic := [v0_42_w0, v0_42_w1, v0_42_w2, v0_42_w3, v0_42_w4, v0_42_w5, v0_42_w6, v0_42_w7, v0_42_w8, v0_42_w9, v0_42_w10, v0_42_w11, v0_42_w12, v0_42_w13, v0_42_w14, v0_42_w15, v0_42_w16, v0_42_w17, v0_42_w18, v0_42_w19, v0_42_w20, v0_42_w21, v0_42_w22, v0_42_w23, v0_42_w24, v0_42_w25, v0_42_w26, v0_42_w27, v0_42_w28, v0_42_w29, v0_42_w30, v0_42_w31, v0_42_w32, v0_42_w33, v0_42_w34, v0_42_w35, v0_42_w36, v0_42_w37, v0_42_w38, v0_42_w39, v0_42_w40, v0_42_w41, v0_42_w42, v0_42_w43, v0_42_w44, v0_42_w45, v0_42_w46, v0_42_w47, v0_42_w48]
theorem v0_42_pair : verseCount .Arabic v0_42 = 205 ∧ verseTotal .Arabic v0_42 = 14517 := ⟨rfl, rfl⟩

/-- 4:44 (Pym 64, 6184). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Nun, .Sad, .Ya, .Ba, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Shin, .Ta, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Dad, .Lam, .Alif, .Lam, .Ha],
    [.Waw, .Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Dad, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 64 ∧ verseTotal .Arabic v0_43 = 6184 := ⟨rfl, rfl⟩

/-- 4:45 (Pym 44, 1127). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Ain, .Dal, .Alif, .Ya, .Kaf, .Mim],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Alif],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 44 ∧ verseTotal .Arabic v0_44 = 1127 := ⟨rfl, rfl⟩

/-- 4:46 (Pym 177, 10295). -/
def v0_45 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Dal, .Waw, .Alif],
    [.Ya, .Hha, .Ra, .Fa, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Lam, .Mim],
    [.Ain, .Nun],
    [.Mim, .Waw, .Alif, .Dad, .Ain, .Ha],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Waw, .Ain, .Sad, .Ya, .Nun, .Alif],
    [.Waw, .Alif, .Seen, .Mim, .Ain],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Seen, .Mim, .Ain],
    [.Waw, .Ra, .Alif, .Ain, .Nun, .Alif],
    [.Lam, .Ya, .Alif],
    [.Ba, .Alif, .Lam, .Seen, .Nun, .Ta, .Ha, .Mim],
    [.Waw, .Tta, .Ain, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Waw, .Alif, .Tta, .Ain, .Nun, .Alif],
    [.Waw, .Alif, .Seen, .Mim, .Ain],
    [.Waw, .Alif, .Nun, .Zah, .Ra, .Nun, .Alif],
    [.Lam, .Kaf, .Alif, .Nun],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Qaf, .Waw, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Fa, .Ra, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 177 ∧ verseTotal .Arabic v0_45 = 10295 := ⟨rfl, rfl⟩

/-- 4:47 (Pym 121, 5229). -/
def v0_46 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Nun, .Tta, .Mim, .Seen],
    [.Waw, .Jim, .Waw, .Ha, .Alif],
    [.Fa, .Nun, .Ra, .Dal, .Ha, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Dal, .Ba, .Alif, .Ra, .Ha, .Alif],
    [.Alif, .Waw],
    [.Nun, .Lam, .Ain, .Nun, .Ha, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Lam, .Ain, .Nun, .Alif],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Ba, .Ta],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Fa, .Ain, .Waw, .Lam, .Alif]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 121 ∧ verseTotal .Arabic v0_46 = 5229 := ⟨rfl, rfl⟩

/-- 4:48 (Pym 69, 7737). -/
def v0_47 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Alif, .Nun],
    [.Ya, .Shin, .Ra, .Kaf],
    [.Ba, .Ha],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Mim, .Alif],
    [.Dal, .Waw, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Shin, .Ra, .Kaf],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Alif, .Tha, .Mim, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 69 ∧ verseTotal .Arabic v0_47 = 7737 := ⟨rfl, rfl⟩

/-- 4:49 (Pym 54, 3973). -/
def v0_48 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Zay, .Kaf, .Waw, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ba, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Zay, .Kaf, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun],
    [.Fa, .Ta, .Ya, .Lam, .Alif]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 54 ∧ verseTotal .Arabic v0_48 = 3973 := ⟨rfl, rfl⟩

/-- 4:50 (Pym 40, 3704). -/
def v0_49 : VerseOf .Arabic := [
    [.Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Ha],
    [.Alif, .Tha, .Mim, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 40 ∧ verseTotal .Arabic v0_49 = 3704 := ⟨rfl, rfl⟩

/-- 4:51 (Pym 94, 7147). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Nun, .Sad, .Ya, .Ba, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Jim, .Ba, .Ta],
    [.Waw, .Alif, .Lam, .Tta, .Alif, .Ghain, .Waw, .Ta],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 94 ∧ verseTotal .Arabic v0_50 = 7147 := ⟨rfl, rfl⟩

/-- 4:52 (Pym 43, 2394). -/
def v0_51 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Lam, .Ain, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Ha],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 43 ∧ verseTotal .Arabic v0_51 = 2394 := ⟨rfl, rfl⟩

/-- 4:53 (Pym 37, 2267). -/
def v0_52 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Nun, .Sad, .Ya, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Lam, .Alif],
    [.Ya, .Waw, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Nun, .Qaf, .Ya, .Ra, .Alif]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 37 ∧ verseTotal .Arabic v0_52 = 2267 := ⟨rfl, rfl⟩

/-- 4:54 (Pym 80, 5115). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Hha, .Seen, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Alif, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Lam, .Kaf, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 80 ∧ verseTotal .Arabic v0_53 = 5115 := ⟨rfl, rfl⟩

/-- 4:55 (Pym 38, 1410). -/
def v0_54 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Ba, .Ha],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Sad, .Dal],
    [.Ain, .Nun, .Ha],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Jim, .Ha, .Nun, .Mim],
    [.Seen, .Ain, .Ya, .Ra, .Alif]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 38 ∧ verseTotal .Arabic v0_54 = 1410 := ⟨rfl, rfl⟩

/-- 4:56 (Pym 95, 7080). -/
def v0_55 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Seen, .Waw, .Fa],
    [.Nun, .Sad, .Lam, .Ya, .Ha, .Mim],
    [.Nun, .Alif, .Ra, .Alif],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Nun, .Dad, .Jim, .Ta],
    [.Jim, .Lam, .Waw, .Dal, .Ha, .Mim],
    [.Ba, .Dal, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Jim, .Lam, .Waw, .Dal, .Alif],
    [.Ghain, .Ya, .Ra, .Ha, .Alif],
    [.Lam, .Ya, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Zay, .Ya, .Zay, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 95 ∧ verseTotal .Arabic v0_55 = 7080 := ⟨rfl, rfl⟩

/-- 4:57 (Pym 100, 8541). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Seen, .Nun, .Dal, .Kha, .Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Zay, .Waw, .Alif, .Jim],
    [.Mim, .Tta, .Ha, .Ra, .Ha],
    [.Waw, .Nun, .Dal, .Kha, .Lam, .Ha, .Mim],
    [.Zah, .Lam, .Alif],
    [.Zah, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 100 ∧ verseTotal .Arabic v0_56 = 8541 := ⟨rfl, rfl⟩

/-- 4:58 (Pym 102, 5583). -/
def v0_57 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Waw, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Mim, .Alif, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Hha, .Kaf, .Mim, .Ta, .Mim],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Ta, .Hha, .Kaf, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ain, .Dal, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Ain, .Mim, .Alif],
    [.Ya, .Ain, .Zah, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Seen, .Mim, .Ya, .Ain, .Alif],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 102 ∧ verseTotal .Arabic v0_57 = 5583 := ⟨rfl, rfl⟩

/-- 4:59 (Pym 132, 8459). -/
def v0_58 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Fa, .Alif, .Nun],
    [.Ta, .Nun, .Alif, .Zay, .Ain, .Ta, .Mim],
    [.Fa, .Ya],
    [.Shin, .Ya, .Alif],
    [.Fa, .Ra, .Dal, .Waw, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Dhal, .Lam, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Waw, .Alif, .Hha, .Seen, .Nun],
    [.Ta, .Alif, .Waw, .Ya, .Lam, .Alif]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 132 ∧ verseTotal .Arabic v0_58 = 8459 := ⟨rfl, rfl⟩

/-- 4:60 (Pym 125, 8003). -/
def v0_59 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Zay, .Ain, .Mim, .Waw, .Nun],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ta, .Hha, .Alif, .Kaf, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Tta, .Alif, .Ghain, .Waw, .Ta],
    [.Waw, .Qaf, .Dal],
    [.Alif, .Mim, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Waw, .Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun],
    [.Ya, .Dad, .Lam, .Ha, .Mim],
    [.Dad, .Lam, .Alif, .Lam, .Alif],
    [.Ba, .Ain, .Ya, .Dal, .Alif]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 125 ∧ verseTotal .Arabic v0_59 = 8003 := ⟨rfl, rfl⟩

/-- 4:61 (Pym 65, 3419). -/
def v0_60 : VerseOf .Arabic := [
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
    [.Ra, .Alif, .Ya, .Ta],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Ya, .Sad, .Dal, .Waw, .Nun],
    [.Ain, .Nun, .Kaf],
    [.Sad, .Dal, .Waw, .Dal, .Alif]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 65 ∧ verseTotal .Arabic v0_60 = 3419 := ⟨rfl, rfl⟩

/-- 4:62 (Pym 73, 4121). -/
def v0_61 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Ya, .Fa],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Ta, .Ha, .Mim],
    [.Mim, .Sad, .Ya, .Ba, .Ha],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Tha, .Mim],
    [.Jim, .Alif, .Alif, .Waw, .Kaf],
    [.Ya, .Hha, .Lam, .Fa, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Ra, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Hha, .Seen, .Alif, .Nun, .Alif],
    [.Waw, .Ta, .Waw, .Fa, .Ya, .Qaf, .Alif]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 73 ∧ verseTotal .Arabic v0_61 = 4121 := ⟨rfl, rfl⟩

/-- 4:63 (Pym 65, 5442). -/
def v0_62 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Fa, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Ain, .Zah, .Ha, .Mim],
    [.Waw, .Qaf, .Lam],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Ba, .Lam, .Ya, .Ghain, .Alif]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 65 ∧ verseTotal .Arabic v0_62 = 5442 := ⟨rfl, rfl⟩

/-- 4:64 (Pym 105, 8657). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ya, .Tta, .Alif, .Ain],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Dhal],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Jim, .Alif, .Alif, .Waw, .Kaf],
    [.Fa, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Lam, .Waw, .Jim, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Waw, .Alif, .Ba, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 105 ∧ verseTotal .Arabic v0_63 = 8657 := ⟨rfl, rfl⟩

/-- 4:65 (Pym 77, 5013). -/
def v0_64 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Waw, .Ra, .Ba, .Kaf],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Hha, .Ta, .Ya],
    [.Ya, .Hha, .Kaf, .Mim, .Waw, .Kaf],
    [.Fa, .Ya, .Mim, .Alif],
    [.Shin, .Jim, .Ra],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Hha, .Ra, .Jim, .Alif],
    [.Mim, .Mim, .Alif],
    [.Qaf, .Dad, .Ya, .Ta],
    [.Waw, .Ya, .Seen, .Lam, .Mim, .Waw, .Alif],
    [.Ta, .Seen, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 77 ∧ verseTotal .Arabic v0_64 = 5013 := ⟨rfl, rfl⟩

/-- 4:66 (Pym 107, 7340). -/
def v0_65 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Ta, .Ba, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Alif, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ain, .Lam, .Waw, .Ha],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Ha, .Mim],
    [.Fa, .Ain, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ya, .Waw, .Ain, .Zah, .Waw, .Nun],
    [.Ba, .Ha],
    [.Lam, .Kaf, .Alif, .Nun],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Shin, .Dal],
    [.Ta, .Tha, .Ba, .Ya, .Ta, .Alif]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 107 ∧ verseTotal .Arabic v0_65 = 7340 := ⟨rfl, rfl⟩

/-- 4:67 (Pym 27, 2646). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Lam, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Alif],
    [.Alif, .Jim, .Ra, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 27 ∧ verseTotal .Arabic v0_66 = 2646 := ⟨rfl, rfl⟩

/-- 4:68 (Pym 21, 1103). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha, .Dal, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Sad, .Ra, .Alif, .Tta, .Alif],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim, .Alif]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 21 ∧ verseTotal .Arabic v0_67 = 1103 := ⟨rfl, rfl⟩

/-- 4:69 (Pym 92, 3714). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Tta, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Ain],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Sad, .Dal, .Ya, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Dal, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun],
    [.Waw, .Hha, .Seen, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ra, .Fa, .Ya, .Qaf, .Alif]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 92 ∧ verseTotal .Arabic v0_68 = 3714 := ⟨rfl, rfl⟩

/-- 4:70 (Pym 28, 2182). -/
def v0_69 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 28 ∧ verseTotal .Arabic v0_69 = 2182 := ⟨rfl, rfl⟩

/-- 4:71 (Pym 49, 4982). -/
def v0_70 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kha, .Dhal, .Waw, .Alif],
    [.Hha, .Dhal, .Ra, .Kaf, .Mim],
    [.Fa, .Alif, .Nun, .Fa, .Ra, .Waw, .Alif],
    [.Tha, .Ba, .Alif, .Ta],
    [.Alif, .Waw],
    [.Alif, .Nun, .Fa, .Ra, .Waw, .Alif],
    [.Jim, .Mim, .Ya, .Ain, .Alif]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 49 ∧ verseTotal .Arabic v0_70 = 4982 := ⟨rfl, rfl⟩

/-- 4:72 (Pym 63, 3159). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Lam, .Mim, .Nun],
    [.Lam, .Ya, .Ba, .Tta, .Ya, .Nun],
    [.Fa, .Alif, .Nun],
    [.Alif, .Sad, .Alif, .Ba, .Ta, .Kaf, .Mim],
    [.Mim, .Sad, .Ya, .Ba, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Qaf, .Dal],
    [.Alif, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Dhal],
    [.Lam, .Mim],
    [.Alif, .Kaf, .Nun],
    [.Mim, .Ain, .Ha, .Mim],
    [.Shin, .Ha, .Ya, .Dal, .Alif]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 63 ∧ verseTotal .Arabic v0_71 = 3159 := ⟨rfl, rfl⟩

/-- 4:73 (Pym 75, 4828). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Sad, .Alif, .Ba, .Kaf, .Mim],
    [.Fa, .Dad, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Ba, .Ya, .Nun, .Ha],
    [.Mim, .Waw, .Dal, .Ha],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Nun, .Ya],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Ain, .Ha, .Mim],
    [.Fa, .Alif, .Fa, .Waw, .Zay],
    [.Fa, .Waw, .Zay, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 75 ∧ verseTotal .Arabic v0_72 = 4828 := ⟨rfl, rfl⟩

/-- 4:74 (Pym 93, 7743). -/
def v0_73 : VerseOf .Arabic := [
    [.Fa, .Lam, .Ya, .Qaf, .Alif, .Ta, .Lam],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Shin, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Qaf, .Alif, .Ta, .Lam],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya, .Qaf, .Ta, .Lam],
    [.Alif, .Waw],
    [.Ya, .Ghain, .Lam, .Ba],
    [.Fa, .Seen, .Waw, .Fa],
    [.Nun, .Waw, .Ta, .Ya, .Ha],
    [.Alif, .Jim, .Ra, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 93 ∧ verseTotal .Arabic v0_73 = 7743 := ⟨rfl, rfl⟩

/-- 4:75 (Pym 139, 9051). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Ta, .Dad, .Ain, .Fa, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Jim, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Waw, .Lam, .Dal, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Jim, .Ain, .Lam],
    [.Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Kaf],
    [.Waw, .Lam, .Ya, .Alif],
    [.Waw, .Alif, .Jim, .Ain, .Lam],
    [.Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Kaf],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 139 ∧ verseTotal .Arabic v0_74 = 9051 := ⟨rfl, rfl⟩

/-- 4:76 (Pym 98, 7670). -/
def v0_75 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Tta, .Alif, .Ghain, .Waw, .Ta],
    [.Fa, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Ya, .Dal],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Dad, .Ain, .Ya, .Fa, .Alif]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 98 ∧ verseTotal .Arabic v0_75 = 7670 := ⟨rfl, rfl⟩

/-- 4:77 (Pym 204, 17455) — word-decomposed (long verse). -/
def v0_76_w0 : WordOf .Arabic := [.Alif, .Lam, .Mim]
def v0_76_w1 : WordOf .Arabic := [.Ta, .Ra]
def v0_76_w2 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_76_w3 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_76_w4 : WordOf .Arabic := [.Qaf, .Ya, .Lam]
def v0_76_w5 : WordOf .Arabic := [.Lam, .Ha, .Mim]
def v0_76_w6 : WordOf .Arabic := [.Kaf, .Fa, .Waw, .Alif]
def v0_76_w7 : WordOf .Arabic := [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim]
def v0_76_w8 : WordOf .Arabic := [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif]
def v0_76_w9 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha]
def v0_76_w10 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Waw, .Alif]
def v0_76_w11 : WordOf .Arabic := [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha]
def v0_76_w12 : WordOf .Arabic := [.Fa, .Lam, .Mim, .Alif]
def v0_76_w13 : WordOf .Arabic := [.Kaf, .Ta, .Ba]
def v0_76_w14 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim]
def v0_76_w15 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ta, .Alif, .Lam]
def v0_76_w16 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_76_w17 : WordOf .Arabic := [.Fa, .Ra, .Ya, .Qaf]
def v0_76_w18 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim]
def v0_76_w19 : WordOf .Arabic := [.Ya, .Kha, .Shin, .Waw, .Nun]
def v0_76_w20 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Alif, .Seen]
def v0_76_w21 : WordOf .Arabic := [.Kaf, .Kha, .Shin, .Ya, .Ha]
def v0_76_w22 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_76_w23 : WordOf .Arabic := [.Alif, .Waw]
def v0_76_w24 : WordOf .Arabic := [.Alif, .Shin, .Dal]
def v0_76_w25 : WordOf .Arabic := [.Kha, .Shin, .Ya, .Ha]
def v0_76_w26 : WordOf .Arabic := [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif]
def v0_76_w27 : WordOf .Arabic := [.Ra, .Ba, .Nun, .Alif]
def v0_76_w28 : WordOf .Arabic := [.Lam, .Mim]
def v0_76_w29 : WordOf .Arabic := [.Kaf, .Ta, .Ba, .Ta]
def v0_76_w30 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Nun, .Alif]
def v0_76_w31 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ta, .Alif, .Lam]
def v0_76_w32 : WordOf .Arabic := [.Lam, .Waw, .Lam, .Alif]
def v0_76_w33 : WordOf .Arabic := [.Alif, .Kha, .Ra, .Ta, .Nun, .Alif]
def v0_76_w34 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_76_w35 : WordOf .Arabic := [.Alif, .Jim, .Lam]
def v0_76_w36 : WordOf .Arabic := [.Qaf, .Ra, .Ya, .Ba]
def v0_76_w37 : WordOf .Arabic := [.Qaf, .Lam]
def v0_76_w38 : WordOf .Arabic := [.Mim, .Ta, .Alif, .Ain]
def v0_76_w39 : WordOf .Arabic := [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif]
def v0_76_w40 : WordOf .Arabic := [.Qaf, .Lam, .Ya, .Lam]
def v0_76_w41 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha]
def v0_76_w42 : WordOf .Arabic := [.Kha, .Ya, .Ra]
def v0_76_w43 : WordOf .Arabic := [.Lam, .Mim, .Nun]
def v0_76_w44 : WordOf .Arabic := [.Alif, .Ta, .Qaf, .Ya]
def v0_76_w45 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_76_w46 : WordOf .Arabic := [.Ta, .Zah, .Lam, .Mim, .Waw, .Nun]
def v0_76_w47 : WordOf .Arabic := [.Fa, .Ta, .Ya, .Lam, .Alif]
def v0_76 : VerseOf .Arabic := [v0_76_w0, v0_76_w1, v0_76_w2, v0_76_w3, v0_76_w4, v0_76_w5, v0_76_w6, v0_76_w7, v0_76_w8, v0_76_w9, v0_76_w10, v0_76_w11, v0_76_w12, v0_76_w13, v0_76_w14, v0_76_w15, v0_76_w16, v0_76_w17, v0_76_w18, v0_76_w19, v0_76_w20, v0_76_w21, v0_76_w22, v0_76_w23, v0_76_w24, v0_76_w25, v0_76_w26, v0_76_w27, v0_76_w28, v0_76_w29, v0_76_w30, v0_76_w31, v0_76_w32, v0_76_w33, v0_76_w34, v0_76_w35, v0_76_w36, v0_76_w37, v0_76_w38, v0_76_w39, v0_76_w40, v0_76_w41, v0_76_w42, v0_76_w43, v0_76_w44, v0_76_w45, v0_76_w46, v0_76_w47]
theorem v0_76_pair : verseCount .Arabic v0_76 = 204 ∧ verseTotal .Arabic v0_76 = 17455 := ⟨rfl, rfl⟩

/-- 4:78 (Pym 143, 7931). -/
def v0_77 : VerseOf .Arabic := [
    [.Alif, .Ya, .Nun, .Mim, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ya, .Dal, .Ra, .Kaf, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Ya],
    [.Ba, .Ra, .Waw, .Jim],
    [.Mim, .Shin, .Ya, .Dal, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Ba, .Ha, .Mim],
    [.Hha, .Seen, .Nun, .Ha],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Ba, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Ha],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Kaf],
    [.Qaf, .Lam],
    [.Kaf, .Lam],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif, .Lam],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Alif, .Dal, .Waw, .Nun],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun],
    [.Hha, .Dal, .Ya, .Tha, .Alif]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 143 ∧ verseTotal .Arabic v0_77 = 7931 := ⟨rfl, rfl⟩

/-- 4:79 (Pym 73, 2660). -/
def v0_78 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Hha, .Seen, .Nun, .Ha],
    [.Fa, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Seen, .Ya, .Ya, .Ha],
    [.Fa, .Mim, .Nun],
    [.Nun, .Fa, .Seen, .Kaf],
    [.Waw, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 73 ∧ verseTotal .Arabic v0_78 = 2660 := ⟨rfl, rfl⟩

/-- 4:80 (Pym 49, 3016). -/
def v0_79 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ya, .Tta, .Ain],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Tta, .Alif, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ta, .Waw, .Lam, .Ya],
    [.Fa, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Hha, .Fa, .Ya, .Zah, .Alif]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 49 ∧ verseTotal .Arabic v0_79 = 3016 := ⟨rfl, rfl⟩

/-- 4:81 (Pym 101, 7892). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Tta, .Alif, .Ain, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ba, .Ra, .Zay, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Kaf],
    [.Ba, .Ya, .Ta],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ta, .Qaf, .Waw, .Lam],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Kaf, .Ta, .Ba],
    [.Mim, .Alif],
    [.Ya, .Ba, .Ya, .Ta, .Waw, .Nun],
    [.Fa, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 101 ∧ verseTotal .Arabic v0_80 = 7892 := ⟨rfl, rfl⟩

/-- 4:82 (Pym 56, 4758). -/
def v0_81 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Ta, .Dal, .Ba, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Waw, .Jim, .Dal, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Alif, .Kha, .Ta, .Lam, .Alif, .Fa, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 56 ∧ verseTotal .Arabic v0_81 = 4758 := ⟨rfl, rfl⟩

/-- 4:83 (Pym 135, 8965). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Mim, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Mim, .Nun],
    [.Alif, .Waw],
    [.Alif, .Lam, .Kha, .Waw, .Fa],
    [.Alif, .Dhal, .Alif, .Ain, .Waw, .Alif],
    [.Ba, .Ha],
    [.Waw, .Lam, .Waw],
    [.Ra, .Dal, .Waw, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Lam, .Ain, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Seen, .Ta, .Nun, .Ba, .Tta, .Waw, .Nun, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Lam, .Alif, .Ta, .Ba, .Ain, .Ta, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 135 ∧ verseTotal .Arabic v0_82 = 8965 := ⟨rfl, rfl⟩

/-- 4:84 (Pym 87, 5704). -/
def v0_83 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Ta, .Lam],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ta, .Kaf, .Lam, .Fa],
    [.Alif, .Lam, .Alif],
    [.Nun, .Fa, .Seen, .Kaf],
    [.Waw, .Hha, .Ra, .Dad],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ain, .Seen, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Fa],
    [.Ba, .Alif, .Seen],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Shin, .Dal],
    [.Ba, .Alif, .Seen, .Alif],
    [.Waw, .Alif, .Shin, .Dal],
    [.Ta, .Nun, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 87 ∧ verseTotal .Arabic v0_83 = 5704 := ⟨rfl, rfl⟩

/-- 4:85 (Pym 77, 4095). -/
def v0_84 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ya, .Shin, .Fa, .Ain],
    [.Shin, .Fa, .Alif, .Ain, .Ha],
    [.Hha, .Seen, .Nun, .Ha],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha],
    [.Nun, .Sad, .Ya, .Ba],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Shin, .Fa, .Ain],
    [.Shin, .Fa, .Alif, .Ain, .Ha],
    [.Seen, .Ya, .Ya, .Ha],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha],
    [.Kaf, .Fa, .Lam],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Mim, .Qaf, .Ya, .Ta, .Alif]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 77 ∧ verseTotal .Arabic v0_84 = 4095 := ⟨rfl, rfl⟩

/-- 4:86 (Pym 57, 2886). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Hha, .Ya, .Ya, .Ta, .Mim],
    [.Ba, .Ta, .Hha, .Ya, .Ha],
    [.Fa, .Hha, .Ya, .Waw, .Alif],
    [.Ba, .Alif, .Hha, .Seen, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Waw],
    [.Ra, .Dal, .Waw, .Ha, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Hha, .Seen, .Ya, .Ba, .Alif]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 57 ∧ verseTotal .Arabic v0_85 = 2886 := ⟨rfl, rfl⟩

/-- 4:87 (Pym 61, 2031). -/
def v0_86 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Lam, .Ya, .Jim, .Mim, .Ain, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Sad, .Dal, .Qaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Dal, .Ya, .Tha, .Alif]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 61 ∧ verseTotal .Arabic v0_86 = 2031 := ⟨rfl, rfl⟩

/-- 4:88 (Pym 88, 5605). -/
def v0_87 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Fa, .Ya, .Ta, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ra, .Kaf, .Seen, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Alif, .Ta, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Ha, .Dal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Ha],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 88 ∧ verseTotal .Arabic v0_87 = 5605 := ⟨rfl, rfl⟩

/-- 4:89 (Pym 128, 11490). -/
def v0_88 : VerseOf .Arabic := [
    [.Waw, .Dal, .Waw, .Alif],
    [.Lam, .Waw],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Kaf, .Mim, .Alif],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ta, .Kaf, .Waw, .Nun, .Waw, .Nun],
    [.Seen, .Waw, .Alif, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Kha, .Dhal, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Qaf, .Ta, .Lam, .Waw, .Ha, .Mim],
    [.Hha, .Ya, .Tha],
    [.Waw, .Jim, .Dal, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 128 ∧ verseTotal .Arabic v0_88 = 11490 := ⟨rfl, rfl⟩

/-- 4:90 (Pym 168, 8574). -/
def v0_89 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Sad, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Ba, .Ya, .Nun, .Ha, .Mim],
    [.Mim, .Ya, .Tha, .Alif, .Qaf],
    [.Alif, .Waw],
    [.Jim, .Alif, .Alif, .Waw, .Kaf, .Mim],
    [.Hha, .Sad, .Ra, .Ta],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Ha, .Mim],
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Seen, .Lam, .Tta, .Ha, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Lam, .Qaf, .Alif, .Ta, .Lam, .Waw, .Kaf, .Mim],
    [.Fa, .Alif, .Nun],
    [.Alif, .Ain, .Ta, .Zay, .Lam, .Waw, .Kaf, .Mim],
    [.Fa, .Lam, .Mim],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Seen, .Lam, .Mim],
    [.Fa, .Mim, .Alif],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 168 ∧ verseTotal .Arabic v0_89 = 8574 := ⟨rfl, rfl⟩

/-- 4:91 (Pym 162, 9346). -/
def v0_90 : VerseOf .Arabic := [
    [.Seen, .Ta, .Jim, .Dal, .Waw, .Nun],
    [.Alif, .Kha, .Ra, .Ya, .Nun],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Alif, .Mim, .Nun, .Waw, .Kaf, .Mim],
    [.Waw, .Ya, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Ha, .Mim],
    [.Kaf, .Lam],
    [.Mim, .Alif],
    [.Ra, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Fa, .Ta, .Nun, .Ha],
    [.Alif, .Ra, .Kaf, .Seen, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ain, .Ta, .Zay, .Lam, .Waw, .Kaf, .Mim],
    [.Waw, .Ya, .Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Seen, .Lam, .Mim],
    [.Waw, .Ya, .Kaf, .Fa, .Waw, .Alif],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Kha, .Dhal, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Qaf, .Ta, .Lam, .Waw, .Ha, .Mim],
    [.Hha, .Ya, .Tha],
    [.Tha, .Qaf, .Fa, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf, .Mim],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 162 ∧ verseTotal .Arabic v0_90 = 9346 := ⟨rfl, rfl⟩

/-- 4:92 (Pym 235, 12892) — word-decomposed (long verse). -/
def v0_91_w0 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_91_w1 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_91_w2 : WordOf .Arabic := [.Lam, .Mim, .Waw, .Mim, .Nun]
def v0_91_w3 : WordOf .Arabic := [.Alif, .Nun]
def v0_91_w4 : WordOf .Arabic := [.Ya, .Qaf, .Ta, .Lam]
def v0_91_w5 : WordOf .Arabic := [.Mim, .Waw, .Mim, .Nun, .Alif]
def v0_91_w6 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_91_w7 : WordOf .Arabic := [.Kha, .Tta, .Alif]
def v0_91_w8 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_91_w9 : WordOf .Arabic := [.Qaf, .Ta, .Lam]
def v0_91_w10 : WordOf .Arabic := [.Mim, .Waw, .Mim, .Nun, .Alif]
def v0_91_w11 : WordOf .Arabic := [.Kha, .Tta, .Alif]
def v0_91_w12 : WordOf .Arabic := [.Fa, .Ta, .Hha, .Ra, .Ya, .Ra]
def v0_91_w13 : WordOf .Arabic := [.Ra, .Qaf, .Ba, .Ha]
def v0_91_w14 : WordOf .Arabic := [.Mim, .Waw, .Mim, .Nun, .Ha]
def v0_91_w15 : WordOf .Arabic := [.Waw, .Dal, .Ya, .Ha]
def v0_91_w16 : WordOf .Arabic := [.Mim, .Seen, .Lam, .Mim, .Ha]
def v0_91_w17 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_91_w18 : WordOf .Arabic := [.Alif, .Ha, .Lam, .Ha]
def v0_91_w19 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_91_w20 : WordOf .Arabic := [.Alif, .Nun]
def v0_91_w21 : WordOf .Arabic := [.Ya, .Sad, .Dal, .Qaf, .Waw, .Alif]
def v0_91_w22 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_91_w23 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_91_w24 : WordOf .Arabic := [.Mim, .Nun]
def v0_91_w25 : WordOf .Arabic := [.Qaf, .Waw, .Mim]
def v0_91_w26 : WordOf .Arabic := [.Ain, .Dal, .Waw]
def v0_91_w27 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_91_w28 : WordOf .Arabic := [.Waw, .Ha, .Waw]
def v0_91_w29 : WordOf .Arabic := [.Mim, .Waw, .Mim, .Nun]
def v0_91_w30 : WordOf .Arabic := [.Fa, .Ta, .Hha, .Ra, .Ya, .Ra]
def v0_91_w31 : WordOf .Arabic := [.Ra, .Qaf, .Ba, .Ha]
def v0_91_w32 : WordOf .Arabic := [.Mim, .Waw, .Mim, .Nun, .Ha]
def v0_91_w33 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_91_w34 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_91_w35 : WordOf .Arabic := [.Mim, .Nun]
def v0_91_w36 : WordOf .Arabic := [.Qaf, .Waw, .Mim]
def v0_91_w37 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Kaf, .Mim]
def v0_91_w38 : WordOf .Arabic := [.Waw, .Ba, .Ya, .Nun, .Ha, .Mim]
def v0_91_w39 : WordOf .Arabic := [.Mim, .Ya, .Tha, .Alif, .Qaf]
def v0_91_w40 : WordOf .Arabic := [.Fa, .Dal, .Ya, .Ha]
def v0_91_w41 : WordOf .Arabic := [.Mim, .Seen, .Lam, .Mim, .Ha]
def v0_91_w42 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_91_w43 : WordOf .Arabic := [.Alif, .Ha, .Lam, .Ha]
def v0_91_w44 : WordOf .Arabic := [.Waw, .Ta, .Hha, .Ra, .Ya, .Ra]
def v0_91_w45 : WordOf .Arabic := [.Ra, .Qaf, .Ba, .Ha]
def v0_91_w46 : WordOf .Arabic := [.Mim, .Waw, .Mim, .Nun, .Ha]
def v0_91_w47 : WordOf .Arabic := [.Fa, .Mim, .Nun]
def v0_91_w48 : WordOf .Arabic := [.Lam, .Mim]
def v0_91_w49 : WordOf .Arabic := [.Ya, .Jim, .Dal]
def v0_91_w50 : WordOf .Arabic := [.Fa, .Sad, .Ya, .Alif, .Mim]
def v0_91_w51 : WordOf .Arabic := [.Shin, .Ha, .Ra, .Ya, .Nun]
def v0_91_w52 : WordOf .Arabic := [.Mim, .Ta, .Ta, .Alif, .Ba, .Ain, .Ya, .Nun]
def v0_91_w53 : WordOf .Arabic := [.Ta, .Waw, .Ba, .Ha]
def v0_91_w54 : WordOf .Arabic := [.Mim, .Nun]
def v0_91_w55 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_91_w56 : WordOf .Arabic := [.Waw, .Kaf, .Alif, .Nun]
def v0_91_w57 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_91_w58 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim, .Alif]
def v0_91_w59 : WordOf .Arabic := [.Hha, .Kaf, .Ya, .Mim, .Alif]
def v0_91 : VerseOf .Arabic := [v0_91_w0, v0_91_w1, v0_91_w2, v0_91_w3, v0_91_w4, v0_91_w5, v0_91_w6, v0_91_w7, v0_91_w8, v0_91_w9, v0_91_w10, v0_91_w11, v0_91_w12, v0_91_w13, v0_91_w14, v0_91_w15, v0_91_w16, v0_91_w17, v0_91_w18, v0_91_w19, v0_91_w20, v0_91_w21, v0_91_w22, v0_91_w23, v0_91_w24, v0_91_w25, v0_91_w26, v0_91_w27, v0_91_w28, v0_91_w29, v0_91_w30, v0_91_w31, v0_91_w32, v0_91_w33, v0_91_w34, v0_91_w35, v0_91_w36, v0_91_w37, v0_91_w38, v0_91_w39, v0_91_w40, v0_91_w41, v0_91_w42, v0_91_w43, v0_91_w44, v0_91_w45, v0_91_w46, v0_91_w47, v0_91_w48, v0_91_w49, v0_91_w50, v0_91_w51, v0_91_w52, v0_91_w53, v0_91_w54, v0_91_w55, v0_91_w56, v0_91_w57, v0_91_w58, v0_91_w59]
theorem v0_91_pair : verseCount .Arabic v0_91 = 235 ∧ verseTotal .Arabic v0_91 = 12892 := ⟨rfl, rfl⟩

/-- 4:93 (Pym 70, 6321). -/
def v0_92 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Qaf, .Ta, .Lam],
    [.Mim, .Waw, .Mim, .Nun, .Alif],
    [.Mim, .Ta, .Ain, .Mim, .Dal, .Alif],
    [.Fa, .Jim, .Zay, .Alif, .Waw, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ghain, .Dad, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Lam, .Ain, .Nun, .Ha],
    [.Waw, .Alif, .Ain, .Dal],
    [.Lam, .Ha],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 70 ∧ verseTotal .Arabic v0_92 = 6321 := ⟨rfl, rfl⟩

/-- 4:94 (Pym 170, 14911). -/
def v0_93 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Dad, .Ra, .Ba, .Ta, .Mim],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ta, .Ba, .Ya, .Nun, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Seen, .Lam, .Alif, .Mim],
    [.Lam, .Seen, .Ta],
    [.Mim, .Waw, .Mim, .Nun, .Alif],
    [.Ta, .Ba, .Ta, .Ghain, .Waw, .Nun],
    [.Ain, .Ra, .Dad],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Fa, .Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ghain, .Alif, .Nun, .Mim],
    [.Kaf, .Tha, .Ya, .Ra, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Ta, .Ba, .Ya, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 170 ∧ verseTotal .Arabic v0_93 = 14911 := ⟨rfl, rfl⟩

/-- 4:95 (Pym 172, 9520). -/
def v0_94 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Qaf, .Alif, .Ain, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Dad, .Ra, .Ra],
    [.Waw, .Alif, .Lam, .Mim, .Jim, .Alif, .Ha, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Jim, .Alif, .Ha, .Dal, .Ya, .Nun],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Alif, .Ain, .Dal, .Ya, .Nun],
    [.Dal, .Ra, .Jim, .Ha],
    [.Waw, .Kaf, .Lam, .Alif],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Waw, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Jim, .Alif, .Ha, .Dal, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Alif, .Ain, .Dal, .Ya, .Nun],
    [.Alif, .Jim, .Ra, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 172 ∧ verseTotal .Arabic v0_94 = 9520 := ⟨rfl, rfl⟩

/-- 4:96 (Pym 37, 3982). -/
def v0_95 : VerseOf .Arabic := [
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Mim, .Nun, .Ha],
    [.Waw, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 37 ∧ verseTotal .Arabic v0_95 = 3982 := ⟨rfl, rfl⟩

/-- 4:97 (Pym 128, 10174). -/
def v0_96 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Waw, .Fa, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Zah, .Alif, .Lam, .Mim, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Fa, .Ya, .Mim],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Seen, .Ta, .Dad, .Ain, .Fa, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Alif, .Ra, .Dad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain, .Ha],
    [.Fa, .Ta, .Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Seen, .Alif, .Alif, .Ta],
    [.Mim, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 128 ∧ verseTotal .Arabic v0_96 = 10174 := ⟨rfl, rfl⟩

/-- 4:98 (Pym 64, 3519). -/
def v0_97 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Dad, .Ain, .Fa, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Jim, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Waw, .Lam, .Dal, .Alif, .Nun],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Hha, .Ya, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 64 ∧ verseTotal .Arabic v0_97 = 3519 := ⟨rfl, rfl⟩

/-- 4:99 (Pym 40, 2322). -/
def v0_98 : VerseOf .Arabic := [
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ain, .Seen, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ain, .Fa, .Waw],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Fa, .Waw, .Alif],
    [.Ghain, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 40 ∧ verseTotal .Arabic v0_98 = 2322 := ⟨rfl, rfl⟩

/-- 4:100 (Pym 122, 9636). -/
def v0_99 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ha, .Alif, .Jim, .Ra],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Ra, .Alif, .Ghain, .Mim, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Seen, .Ain, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Kha, .Ra, .Jim],
    [.Mim, .Nun],
    [.Ba, .Ya, .Ta, .Ha],
    [.Mim, .Ha, .Alif, .Jim, .Ra, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ya, .Dal, .Ra, .Kaf, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Fa, .Qaf, .Dal],
    [.Waw, .Qaf, .Ain],
    [.Alif, .Jim, .Ra, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 122 ∧ verseTotal .Arabic v0_99 = 9636 := ⟨rfl, rfl⟩

/-- 4:101 (Pym 96, 8494). -/
def v0_100 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Dad, .Ra, .Ba, .Ta, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Jim, .Nun, .Alif, .Hha],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Sad, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Alif, .Nun],
    [.Kha, .Fa, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ya, .Fa, .Ta, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Dal, .Waw, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 96 ∧ verseTotal .Arabic v0_100 = 8494 := ⟨rfl, rfl⟩

/-- 4:102 (Pym 281, 25306) — word-decomposed (long verse). -/
def v0_101_w0 : WordOf .Arabic := [.Waw, .Alif, .Dhal, .Alif]
def v0_101_w1 : WordOf .Arabic := [.Kaf, .Nun, .Ta]
def v0_101_w2 : WordOf .Arabic := [.Fa, .Ya, .Ha, .Mim]
def v0_101_w3 : WordOf .Arabic := [.Fa, .Alif, .Qaf, .Mim, .Ta]
def v0_101_w4 : WordOf .Arabic := [.Lam, .Ha, .Mim]
def v0_101_w5 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha]
def v0_101_w6 : WordOf .Arabic := [.Fa, .Lam, .Ta, .Qaf, .Mim]
def v0_101_w7 : WordOf .Arabic := [.Tta, .Alif, .Ya, .Fa, .Ha]
def v0_101_w8 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim]
def v0_101_w9 : WordOf .Arabic := [.Mim, .Ain, .Kaf]
def v0_101_w10 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Alif, .Kha, .Dhal, .Waw, .Alif]
def v0_101_w11 : WordOf .Arabic := [.Alif, .Seen, .Lam, .Hha, .Ta, .Ha, .Mim]
def v0_101_w12 : WordOf .Arabic := [.Fa, .Alif, .Dhal, .Alif]
def v0_101_w13 : WordOf .Arabic := [.Seen, .Jim, .Dal, .Waw, .Alif]
def v0_101_w14 : WordOf .Arabic := [.Fa, .Lam, .Ya, .Kaf, .Waw, .Nun, .Waw, .Alif]
def v0_101_w15 : WordOf .Arabic := [.Mim, .Nun]
def v0_101_w16 : WordOf .Arabic := [.Waw, .Ra, .Alif, .Ya, .Kaf, .Mim]
def v0_101_w17 : WordOf .Arabic := [.Waw, .Lam, .Ta, .Alif, .Ta]
def v0_101_w18 : WordOf .Arabic := [.Tta, .Alif, .Ya, .Fa, .Ha]
def v0_101_w19 : WordOf .Arabic := [.Alif, .Kha, .Ra, .Ya]
def v0_101_w20 : WordOf .Arabic := [.Lam, .Mim]
def v0_101_w21 : WordOf .Arabic := [.Ya, .Sad, .Lam, .Waw, .Alif]
def v0_101_w22 : WordOf .Arabic := [.Fa, .Lam, .Ya, .Sad, .Lam, .Waw, .Alif]
def v0_101_w23 : WordOf .Arabic := [.Mim, .Ain, .Kaf]
def v0_101_w24 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Alif, .Kha, .Dhal, .Waw, .Alif]
def v0_101_w25 : WordOf .Arabic := [.Hha, .Dhal, .Ra, .Ha, .Mim]
def v0_101_w26 : WordOf .Arabic := [.Waw, .Alif, .Seen, .Lam, .Hha, .Ta, .Ha, .Mim]
def v0_101_w27 : WordOf .Arabic := [.Waw, .Dal]
def v0_101_w28 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_101_w29 : WordOf .Arabic := [.Kaf, .Fa, .Ra, .Waw, .Alif]
def v0_101_w30 : WordOf .Arabic := [.Lam, .Waw]
def v0_101_w31 : WordOf .Arabic := [.Ta, .Ghain, .Fa, .Lam, .Waw, .Nun]
def v0_101_w32 : WordOf .Arabic := [.Ain, .Nun]
def v0_101_w33 : WordOf .Arabic := [.Alif, .Seen, .Lam, .Hha, .Ta, .Kaf, .Mim]
def v0_101_w34 : WordOf .Arabic := [.Waw, .Alif, .Mim, .Ta, .Ain, .Ta, .Kaf, .Mim]
def v0_101_w35 : WordOf .Arabic := [.Fa, .Ya, .Mim, .Ya, .Lam, .Waw, .Nun]
def v0_101_w36 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_101_w37 : WordOf .Arabic := [.Mim, .Ya, .Lam, .Ha]
def v0_101_w38 : WordOf .Arabic := [.Waw, .Alif, .Hha, .Dal, .Ha]
def v0_101_w39 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_101_w40 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Hha]
def v0_101_w41 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_101_w42 : WordOf .Arabic := [.Alif, .Nun]
def v0_101_w43 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_101_w44 : WordOf .Arabic := [.Ba, .Kaf, .Mim]
def v0_101_w45 : WordOf .Arabic := [.Alif, .Dhal, .Ya]
def v0_101_w46 : WordOf .Arabic := [.Mim, .Nun]
def v0_101_w47 : WordOf .Arabic := [.Mim, .Tta, .Ra]
def v0_101_w48 : WordOf .Arabic := [.Alif, .Waw]
def v0_101_w49 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_101_w50 : WordOf .Arabic := [.Mim, .Ra, .Dad, .Ya]
def v0_101_w51 : WordOf .Arabic := [.Alif, .Nun]
def v0_101_w52 : WordOf .Arabic := [.Ta, .Dad, .Ain, .Waw, .Alif]
def v0_101_w53 : WordOf .Arabic := [.Alif, .Seen, .Lam, .Hha, .Ta, .Kaf, .Mim]
def v0_101_w54 : WordOf .Arabic := [.Waw, .Kha, .Dhal, .Waw, .Alif]
def v0_101_w55 : WordOf .Arabic := [.Hha, .Dhal, .Ra, .Kaf, .Mim]
def v0_101_w56 : WordOf .Arabic := [.Alif, .Nun]
def v0_101_w57 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_101_w58 : WordOf .Arabic := [.Alif, .Ain, .Dal]
def v0_101_w59 : WordOf .Arabic := [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
def v0_101_w60 : WordOf .Arabic := [.Ain, .Dhal, .Alif, .Ba, .Alif]
def v0_101_w61 : WordOf .Arabic := [.Mim, .Ha, .Ya, .Nun, .Alif]
def v0_101 : VerseOf .Arabic := [v0_101_w0, v0_101_w1, v0_101_w2, v0_101_w3, v0_101_w4, v0_101_w5, v0_101_w6, v0_101_w7, v0_101_w8, v0_101_w9, v0_101_w10, v0_101_w11, v0_101_w12, v0_101_w13, v0_101_w14, v0_101_w15, v0_101_w16, v0_101_w17, v0_101_w18, v0_101_w19, v0_101_w20, v0_101_w21, v0_101_w22, v0_101_w23, v0_101_w24, v0_101_w25, v0_101_w26, v0_101_w27, v0_101_w28, v0_101_w29, v0_101_w30, v0_101_w31, v0_101_w32, v0_101_w33, v0_101_w34, v0_101_w35, v0_101_w36, v0_101_w37, v0_101_w38, v0_101_w39, v0_101_w40, v0_101_w41, v0_101_w42, v0_101_w43, v0_101_w44, v0_101_w45, v0_101_w46, v0_101_w47, v0_101_w48, v0_101_w49, v0_101_w50, v0_101_w51, v0_101_w52, v0_101_w53, v0_101_w54, v0_101_w55, v0_101_w56, v0_101_w57, v0_101_w58, v0_101_w59, v0_101_w60, v0_101_w61]
theorem v0_101_pair : verseCount .Arabic v0_101 = 281 ∧ verseTotal .Arabic v0_101 = 25306 := ⟨rfl, rfl⟩

/-- 4:103 (Pym 106, 7700). -/
def v0_102 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Qaf, .Dad, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Fa, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ya, .Alif, .Mim, .Alif],
    [.Waw, .Qaf, .Ain, .Waw, .Dal, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Jim, .Nun, .Waw, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Tta, .Mim, .Alif, .Nun, .Nun, .Ta, .Mim],
    [.Fa, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Mim, .Waw, .Qaf, .Waw, .Ta, .Alif]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 106 ∧ verseTotal .Arabic v0_102 = 7700 := ⟨rfl, rfl⟩

/-- 4:104 (Pym 94, 5668). -/
def v0_103 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Ha, .Nun, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ta, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Kaf, .Mim, .Alif],
    [.Ta, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Waw, .Ta, .Ra, .Jim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 94 ∧ verseTotal .Arabic v0_103 = 5668 := ⟨rfl, rfl⟩

/-- 4:105 (Pym 67, 3909). -/
def v0_104 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Ta, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ra, .Alif, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Lam, .Lam, .Kha, .Alif, .Ya, .Nun, .Ya, .Nun],
    [.Kha, .Sad, .Ya, .Mim, .Alif]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 67 ∧ verseTotal .Arabic v0_104 = 3909 := ⟨rfl, rfl⟩

/-- 4:106 (Pym 30, 3547). -/
def v0_105 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 30 ∧ verseTotal .Arabic v0_105 = 3547 := ⟨rfl, rfl⟩

/-- 4:107 (Pym 54, 4278). -/
def v0_106 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Alif, .Dal, .Lam],
    [.Ain, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Ta, .Alif, .Nun, .Waw, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Kha, .Waw, .Alif, .Nun, .Alif],
    [.Alif, .Tha, .Ya, .Mim, .Alif]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 54 ∧ verseTotal .Arabic v0_106 = 4278 := ⟨rfl, rfl⟩

/-- 4:108 (Pym 82, 5997). -/
def v0_107 : VerseOf .Arabic := [
    [.Ya, .Seen, .Ta, .Kha, .Fa, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Kha, .Fa, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Mim, .Ain, .Ha, .Mim],
    [.Alif, .Dhal],
    [.Ya, .Ba, .Ya, .Ta, .Waw, .Nun],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ra, .Dad, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Mim, .Hha, .Ya, .Tta, .Alif]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 82 ∧ verseTotal .Arabic v0_107 = 5997 := ⟨rfl, rfl⟩

/-- 4:109 (Pym 79, 2555). -/
def v0_108 : VerseOf .Arabic := [
    [.Ha, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Jim, .Alif, .Dal, .Lam, .Ta, .Mim],
    [.Ain, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Fa, .Mim, .Nun],
    [.Ya, .Jim, .Alif, .Dal, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Mim],
    [.Mim, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 79 ∧ verseTotal .Arabic v0_108 = 2555 := ⟨rfl, rfl⟩

/-- 4:110 (Pym 50, 5481). -/
def v0_109 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Mim, .Lam],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Waw],
    [.Ya, .Zah, .Lam, .Mim],
    [.Nun, .Fa, .Seen, .Ha],
    [.Tha, .Mim],
    [.Ya, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 50 ∧ verseTotal .Arabic v0_109 = 5481 := ⟨rfl, rfl⟩

/-- 4:111 (Pym 46, 1677). -/
def v0_110 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Kaf, .Seen, .Ba],
    [.Alif, .Tha, .Mim, .Alif],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Ha],
    [.Ain, .Lam, .Ya],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 46 ∧ verseTotal .Arabic v0_110 = 1677 := ⟨rfl, rfl⟩

/-- 4:112 (Pym 54, 4164). -/
def v0_111 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Kaf, .Seen, .Ba],
    [.Kha, .Tta, .Ya, .Ya, .Ha],
    [.Alif, .Waw],
    [.Alif, .Tha, .Mim, .Alif],
    [.Tha, .Mim],
    [.Ya, .Ra, .Mim],
    [.Ba, .Ha],
    [.Ba, .Ra, .Ya, .Ya, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Hha, .Ta, .Mim, .Lam],
    [.Ba, .Ha, .Ta, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Tha, .Mim, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 54 ∧ verseTotal .Arabic v0_111 = 4164 := ⟨rfl, rfl⟩

/-- 4:113 (Pym 135, 10560). -/
def v0_112 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Waw, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Lam, .Ha, .Mim, .Ta],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Dad, .Lam, .Waw, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Ya, .Dad, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Dad, .Ra, .Waw, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Ain, .Lam, .Mim, .Kaf],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Nun],
    [.Ta, .Ain, .Lam, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 135 ∧ verseTotal .Arabic v0_112 = 10560 := ⟨rfl, rfl⟩

/-- 4:114 (Pym 97, 9035). -/
def v0_113 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Kha, .Ya, .Ra],
    [.Fa, .Ya],
    [.Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Nun, .Jim, .Waw, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra],
    [.Ba, .Sad, .Dal, .Qaf, .Ha],
    [.Alif, .Waw],
    [.Mim, .Ain, .Ra, .Waw, .Fa],
    [.Alif, .Waw],
    [.Alif, .Sad, .Lam, .Alif, .Hha],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Mim, .Nun],
    [.Ya, .Fa, .Ain, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Mim, .Ra, .Dad, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Seen, .Waw, .Fa],
    [.Nun, .Waw, .Ta, .Ya, .Ha],
    [.Alif, .Jim, .Ra, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 97 ∧ verseTotal .Arabic v0_113 = 9035 := ⟨rfl, rfl⟩

/-- 4:115 (Pym 81, 5381). -/
def v0_114 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Qaf, .Qaf],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Ta, .Ba, .Ya, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Ya, .Ta, .Ba, .Ain],
    [.Ghain, .Ya, .Ra],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Nun, .Waw, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ta, .Waw, .Lam, .Ya],
    [.Waw, .Nun, .Sad, .Lam, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Seen, .Alif, .Alif, .Ta],
    [.Mim, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 81 ∧ verseTotal .Arabic v0_114 = 5381 := ⟨rfl, rfl⟩

/-- 4:116 (Pym 67, 7262). -/
def v0_115 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Alif, .Nun],
    [.Ya, .Shin, .Ra, .Kaf],
    [.Ba, .Ha],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Mim, .Alif],
    [.Dal, .Waw, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Shin, .Ra, .Kaf],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Dad, .Lam],
    [.Dad, .Lam, .Alif, .Lam, .Alif],
    [.Ba, .Ain, .Ya, .Dal, .Alif]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 67 ∧ verseTotal .Arabic v0_115 = 7262 := ⟨rfl, rfl⟩

/-- 4:117 (Pym 43, 1786). -/
def v0_116 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Alif, .Tha, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Shin, .Ya, .Tta, .Alif, .Nun, .Alif],
    [.Mim, .Ra, .Ya, .Dal, .Alif]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 43 ∧ verseTotal .Arabic v0_116 = 1786 := ⟨rfl, rfl⟩

/-- 4:118 (Pym 36, 3606). -/
def v0_117 : VerseOf .Arabic := [
    [.Lam, .Ain, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Lam, .Alif, .Ta, .Kha, .Dhal, .Nun],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Kaf],
    [.Nun, .Sad, .Ya, .Ba, .Alif],
    [.Mim, .Fa, .Ra, .Waw, .Dad, .Alif]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 36 ∧ verseTotal .Arabic v0_117 = 3606 := ⟨rfl, rfl⟩

/-- 4:119 (Pym 109, 10180). -/
def v0_118 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif, .Dad, .Lam, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Alif, .Mim, .Nun, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Alif, .Mim, .Ra, .Nun, .Ha, .Mim],
    [.Fa, .Lam, .Ya, .Ba, .Ta, .Kaf, .Nun],
    [.Alif, .Dhal, .Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Waw, .Lam, .Alif, .Mim, .Ra, .Nun, .Ha, .Mim],
    [.Fa, .Lam, .Ya, .Ghain, .Ya, .Ra, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Waw, .Lam, .Ya, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Kha, .Seen, .Ra],
    [.Kha, .Seen, .Ra, .Alif, .Nun, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 109 ∧ verseTotal .Arabic v0_118 = 10180 := ⟨rfl, rfl⟩

/-- 4:120 (Pym 35, 2306). -/
def v0_119 : VerseOf .Arabic := [
    [.Ya, .Ain, .Dal, .Ha, .Mim],
    [.Waw, .Ya, .Mim, .Nun, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ghain, .Ra, .Waw, .Ra, .Alif]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 35 ∧ verseTotal .Arabic v0_119 = 2306 := ⟨rfl, rfl⟩

/-- 4:121 (Pym 32, 643). -/
def v0_120 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Nun],
    [.Ain, .Nun, .Ha, .Alif],
    [.Mim, .Hha, .Ya, .Sad, .Alif]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 32 ∧ verseTotal .Arabic v0_120 = 643 := ⟨rfl, rfl⟩

/-- 4:122 (Pym 95, 6299). -/
def v0_121 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Seen, .Nun, .Dal, .Kha, .Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Sad, .Dal, .Qaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ya, .Lam, .Alif]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 95 ∧ verseTotal .Arabic v0_121 = 6299 := ⟨rfl, rfl⟩

/-- 4:123 (Pym 72, 1968). -/
def v0_122 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Ba, .Alif, .Mim, .Alif, .Nun, .Ya, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Mim, .Alif, .Nun, .Ya],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ya, .Ain, .Mim, .Lam],
    [.Seen, .Waw, .Alif, .Alif],
    [.Ya, .Jim, .Zay],
    [.Ba, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Jim, .Dal],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 72 ∧ verseTotal .Arabic v0_122 = 1968 := ⟨rfl, rfl⟩

/-- 4:124 (Pym 66, 4998). -/
def v0_123 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ain, .Mim, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Waw],
    [.Alif, .Nun, .Tha, .Ya],
    [.Waw, .Ha, .Waw],
    [.Mim, .Waw, .Mim, .Nun],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun],
    [.Nun, .Qaf, .Ya, .Ra, .Alif]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 66 ∧ verseTotal .Arabic v0_123 = 4998 := ⟨rfl, rfl⟩

/-- 4:125 (Pym 73, 4465). -/
def v0_124 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Hha, .Seen, .Nun],
    [.Dal, .Ya, .Nun, .Alif],
    [.Mim, .Mim, .Nun],
    [.Alif, .Seen, .Lam, .Mim],
    [.Waw, .Jim, .Ha, .Ha],
    [.Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Mim, .Hha, .Seen, .Nun],
    [.Waw, .Alif, .Ta, .Ba, .Ain],
    [.Mim, .Lam, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Waw, .Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Kha, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 73 ∧ verseTotal .Arabic v0_124 = 4465 := ⟨rfl, rfl⟩

/-- 4:126 (Pym 45, 2484). -/
def v0_125 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Mim, .Hha, .Ya, .Tta, .Alif]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 45 ∧ verseTotal .Arabic v0_125 = 2484 := ⟨rfl, rfl⟩

/-- 4:127 (Pym 178, 13345). -/
def v0_126 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Ta, .Fa, .Ta, .Waw, .Nun, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Fa, .Ta, .Ya, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Ya],
    [.Ya, .Ta, .Alif, .Mim, .Ya],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Alif, .Ta, .Ya],
    [.Lam, .Alif],
    [.Ta, .Waw, .Ta, .Waw, .Nun, .Ha, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Ta, .Ba],
    [.Lam, .Ha, .Nun],
    [.Waw, .Ta, .Ra, .Ghain, .Ba, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Nun, .Kaf, .Hha, .Waw, .Ha, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Ta, .Dad, .Ain, .Fa, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Waw, .Lam, .Dal, .Alif, .Nun],
    [.Waw, .Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Mim, .Waw, .Alif],
    [.Lam, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Waw, .Mim, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Ha],
    [.Ain, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 178 ∧ verseTotal .Arabic v0_126 = 13345 := ⟨rfl, rfl⟩

/-- 4:128 (Pym 126, 9949). -/
def v0_127 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Mim, .Ra, .Alif, .Ha],
    [.Kha, .Alif, .Fa, .Ta],
    [.Mim, .Nun],
    [.Ba, .Ain, .Lam, .Ha, .Alif],
    [.Nun, .Shin, .Waw, .Zay, .Alif],
    [.Alif, .Waw],
    [.Alif, .Ain, .Ra, .Alif, .Dad, .Alif],
    [.Fa, .Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Ha, .Mim, .Alif],
    [.Alif, .Nun],
    [.Ya, .Sad, .Lam, .Hha, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Sad, .Lam, .Hha, .Alif],
    [.Waw, .Alif, .Lam, .Sad, .Lam, .Hha],
    [.Kha, .Ya, .Ra],
    [.Waw, .Alif, .Hha, .Dad, .Ra, .Ta],
    [.Alif, .Lam, .Alif, .Nun, .Fa, .Seen],
    [.Alif, .Lam, .Shin, .Hha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Hha, .Seen, .Nun, .Waw, .Alif],
    [.Waw, .Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 126 ∧ verseTotal .Arabic v0_127 = 9949 := ⟨rfl, rfl⟩

/-- 4:129 (Pym 102, 8355). -/
def v0_128 : VerseOf .Arabic := [
    [.Waw, .Lam, .Nun],
    [.Ta, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ain, .Dal, .Lam, .Waw, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Waw, .Lam, .Waw],
    [.Hha, .Ra, .Sad, .Ta, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Mim, .Ya, .Lam, .Waw, .Alif],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Mim, .Ya, .Lam],
    [.Fa, .Ta, .Dhal, .Ra, .Waw, .Ha, .Alif],
    [.Kaf, .Alif, .Lam, .Mim, .Ain, .Lam, .Qaf, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Waw, .Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_128_pair : verseCount .Arabic v0_128 = 102 ∧ verseTotal .Arabic v0_128 = 8355 := ⟨rfl, rfl⟩

/-- 4:130 (Pym 43, 3010). -/
def v0_129 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Ta, .Fa, .Ra, .Qaf, .Alif],
    [.Ya, .Ghain, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Lam, .Alif],
    [.Mim, .Nun],
    [.Seen, .Ain, .Ta, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_129_pair : verseCount .Arabic v0_129 = 43 ∧ verseTotal .Arabic v0_129 = 3010 := ⟨rfl, rfl⟩

/-- 4:131 (Pym 129, 8917). -/
def v0_130 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Waw, .Sad, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Ya, .Alif, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Nun, .Ya, .Alif],
    [.Hha, .Mim, .Ya, .Dal, .Alif]
  ]
theorem v0_130_pair : verseCount .Arabic v0_130 = 129 ∧ verseTotal .Arabic v0_130 = 8917 := ⟨rfl, rfl⟩

/-- 4:132 (Pym 40, 2161). -/
def v0_131 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_131_pair : verseCount .Arabic v0_131 = 40 ∧ verseTotal .Arabic v0_131 = 2161 := ⟨rfl, rfl⟩

/-- 4:133 (Pym 49, 3896). -/
def v0_132 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif],
    [.Ya, .Dhal, .Ha, .Ba, .Kaf, .Mim],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ya, .Alif, .Ta],
    [.Ba, .Alif, .Kha, .Ra, .Ya, .Nun],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Qaf, .Dal, .Ya, .Ra, .Alif]
  ]
theorem v0_132_pair : verseCount .Arabic v0_132 = 49 ∧ verseTotal .Arabic v0_132 = 3896 := ⟨rfl, rfl⟩

/-- 4:134 (Pym 62, 3335). -/
def v0_133 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal],
    [.Tha, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Fa, .Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain, .Alif],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_133_pair : verseCount .Arabic v0_133 = 62 ∧ verseTotal .Arabic v0_133 = 3335 := ⟨rfl, rfl⟩

/-- 4:135 (Pym 163, 9866). -/
def v0_134 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Alif, .Mim, .Ya, .Nun],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Lam, .Waw],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Alif, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Qaf, .Ra, .Ba, .Ya, .Nun],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Nun],
    [.Ghain, .Nun, .Ya, .Alif],
    [.Alif, .Waw],
    [.Fa, .Qaf, .Ya, .Ra, .Alif],
    [.Fa, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya],
    [.Ba, .Ha, .Mim, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ha, .Waw, .Ya],
    [.Alif, .Nun],
    [.Ta, .Ain, .Dal, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Lam, .Waw, .Waw, .Alif],
    [.Alif, .Waw],
    [.Ta, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_134_pair : verseCount .Arabic v0_134 = 163 ∧ verseTotal .Arabic v0_134 = 9866 := ⟨rfl, rfl⟩

/-- 4:136 (Pym 130, 9208). -/
def v0_135 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Mim, .Nun],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ta, .Ha],
    [.Waw, .Kaf, .Ta, .Ba, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Fa, .Qaf, .Dal],
    [.Dad, .Lam],
    [.Dad, .Lam, .Alif, .Lam, .Alif],
    [.Ba, .Ain, .Ya, .Dal, .Alif]
  ]
theorem v0_135_pair : verseCount .Arabic v0_135 = 130 ∧ verseTotal .Arabic v0_135 = 9208 := ⟨rfl, rfl⟩

/-- 4:137 (Pym 78, 5992). -/
def v0_136 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Tha, .Mim],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Tha, .Mim],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Tha, .Mim],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Tha, .Mim],
    [.Alif, .Zay, .Dal, .Alif, .Dal, .Waw, .Alif],
    [.Kaf, .Fa, .Ra, .Alif],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Lam, .Ya, .Ha, .Dal, .Ya, .Ha, .Mim],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_136_pair : verseCount .Arabic v0_136 = 78 ∧ verseTotal .Arabic v0_136 = 5992 := ⟨rfl, rfl⟩

/-- 4:138 (Pym 28, 1848). -/
def v0_137 : VerseOf .Arabic := [
    [.Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Ba, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_137_pair : verseCount .Arabic v0_137 = 28 ∧ verseTotal .Arabic v0_137 = 1848 := ⟨rfl, rfl⟩

/-- 4:139 (Pym 71, 5559). -/
def v0_138 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Kha, .Dhal, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Ya, .Ba, .Ta, .Ghain, .Waw, .Nun],
    [.Ain, .Nun, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Zay, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Ain, .Zay, .Ha],
    [.Lam, .Lam, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif]
  ]
theorem v0_138_pair : verseCount .Arabic v0_138 = 71 ∧ verseTotal .Arabic v0_138 = 5559 := ⟨rfl, rfl⟩

/-- 4:140 (Pym 137, 10813). -/
def v0_139 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dal],
    [.Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Seen, .Mim, .Ain, .Ta, .Mim],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Ha, .Alif],
    [.Waw, .Ya, .Seen, .Ta, .Ha, .Zay, .Alif],
    [.Ba, .Ha, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Qaf, .Ain, .Dal, .Waw, .Alif],
    [.Mim, .Ain, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Kha, .Waw, .Dad, .Waw, .Alif],
    [.Fa, .Ya],
    [.Hha, .Dal, .Ya, .Tha],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Tha, .Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Jim, .Alif, .Mim, .Ain],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Fa, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif]
  ]
theorem v0_139_pair : verseCount .Arabic v0_139 = 137 ∧ verseTotal .Arabic v0_139 = 10813 := ⟨rfl, rfl⟩

/-- 4:141 (Pym 161, 7658). -/
def v0_140 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Ra, .Ba, .Sad, .Waw, .Nun],
    [.Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Ta, .Hha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Mim],
    [.Nun, .Kaf, .Nun],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Nun, .Sad, .Ya, .Ba],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Mim],
    [.Nun, .Seen, .Ta, .Hha, .Waw, .Dhal],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Nun, .Mim, .Nun, .Ain, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Fa, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Lam, .Nun],
    [.Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_140_pair : verseCount .Arabic v0_140 = 161 ∧ verseTotal .Arabic v0_140 = 7658 := ⟨rfl, rfl⟩

/-- 4:142 (Pym 91, 4982). -/
def v0_141 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Ya, .Kha, .Alif, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Kha, .Alif, .Dal, .Ain, .Ha, .Mim],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Kaf, .Seen, .Alif, .Lam, .Ya],
    [.Ya, .Ra, .Alif, .Alif, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Alif],
    [.Ya, .Dhal, .Kaf, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_141_pair : verseCount .Arabic v0_141 = 91 ∧ verseTotal .Arabic v0_141 = 4982 := ⟨rfl, rfl⟩

/-- 4:143 (Pym 58, 4289). -/
def v0_142 : VerseOf .Arabic := [
    [.Mim, .Dhal, .Ba, .Dhal, .Ba, .Ya, .Nun],
    [.Ba, .Ya, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Ha],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_142_pair : verseCount .Arabic v0_142 = 58 ∧ verseTotal .Arabic v0_142 = 4289 := ⟨rfl, rfl⟩

/-- 4:144 (Pym 85, 5594). -/
def v0_143 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Ta, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_143_pair : verseCount .Arabic v0_143 = 85 ∧ verseTotal .Arabic v0_143 = 5594 := ⟨rfl, rfl⟩

/-- 4:145 (Pym 45, 2251). -/
def v0_144 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Ra, .Kaf],
    [.Alif, .Lam, .Alif, .Seen, .Fa, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Ha, .Mim],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_144_pair : verseCount .Arabic v0_144 = 45 ∧ verseTotal .Arabic v0_144 = 2251 := ⟨rfl, rfl⟩

/-- 4:146 (Pym 92, 5536). -/
def v0_145 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Waw, .Alif, .Ain, .Ta, .Sad, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Kha, .Lam, .Sad, .Waw, .Alif],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Lam, .Lam, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Ain],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Seen, .Waw, .Fa],
    [.Ya, .Waw, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Jim, .Ra, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_145_pair : verseCount .Arabic v0_145 = 92 ∧ verseTotal .Arabic v0_145 = 5536 := ⟨rfl, rfl⟩

/-- 4:147 (Pym 48, 3496). -/
def v0_146 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ya, .Fa, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ain, .Dhal, .Alif, .Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Shin, .Kaf, .Ra, .Ta, .Mim],
    [.Waw, .Alif, .Mim, .Nun, .Ta, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Alif, .Kaf, .Ra, .Alif],
    [.Ain, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_146_pair : verseCount .Arabic v0_146 = 48 ∧ verseTotal .Arabic v0_146 = 3496 := ⟨rfl, rfl⟩

/-- 4:148 (Pym 53, 2280). -/
def v0_147 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Jim, .Ha, .Ra],
    [.Ba, .Alif, .Lam, .Seen, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Zah, .Lam, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain, .Alif],
    [.Ain, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_147_pair : verseCount .Arabic v0_147 = 53 ∧ verseTotal .Arabic v0_147 = 2280 := ⟨rfl, rfl⟩

/-- 4:149 (Pym 49, 3864). -/
def v0_148 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Ba, .Dal, .Waw, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Alif, .Waw],
    [.Ta, .Kha, .Fa, .Waw, .Ha],
    [.Alif, .Waw],
    [.Ta, .Ain, .Fa, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Fa, .Waw, .Alif],
    [.Qaf, .Dal, .Ya, .Ra, .Alif]
  ]
theorem v0_148_pair : verseCount .Arabic v0_148 = 49 ∧ verseTotal .Arabic v0_148 = 3864 := ⟨rfl, rfl⟩

/-- 4:150 (Pym 100, 8167). -/
def v0_149 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Waw, .Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Fa, .Ra, .Qaf, .Waw, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Nun, .Waw, .Mim, .Nun],
    [.Ba, .Ba, .Ain, .Dad],
    [.Waw, .Nun, .Kaf, .Fa, .Ra],
    [.Ba, .Ba, .Ain, .Dad],
    [.Waw, .Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Ba, .Ya, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_149_pair : verseCount .Arabic v0_149 = 100 ∧ verseTotal .Arabic v0_149 = 8167 := ⟨rfl, rfl⟩

/-- 4:151 (Pym 43, 2442). -/
def v0_150 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun],
    [.Hha, .Qaf, .Alif],
    [.Waw, .Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Mim, .Ha, .Ya, .Nun, .Alif]
  ]
theorem v0_150_pair : verseCount .Arabic v0_150 = 43 ∧ verseTotal .Arabic v0_150 = 2442 := ⟨rfl, rfl⟩

/-- 4:152 (Pym 78, 4575). -/
def v0_151 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Waw, .Lam, .Mim],
    [.Ya, .Fa, .Ra, .Qaf, .Waw, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Seen, .Waw, .Fa],
    [.Ya, .Waw, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Jim, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra, .Alif],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_151_pair : verseCount .Arabic v0_151 = 78 ∧ verseTotal .Arabic v0_151 = 4575 := ⟨rfl, rfl⟩

/-- 4:153 (Pym 162, 12829). -/
def v0_152 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Kaf],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Nun],
    [.Ta, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Seen, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Mim, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ha, .Ra, .Ha],
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Sad, .Alif, .Ain, .Qaf, .Ha],
    [.Ba, .Zah, .Lam, .Mim, .Ha, .Mim],
    [.Tha, .Mim],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Jim, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Ain, .Fa, .Waw, .Nun, .Alif],
    [.Ain, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_152_pair : verseCount .Arabic v0_152 = 162 ∧ verseTotal .Arabic v0_152 = 12829 := ⟨rfl, rfl⟩

/-- 4:154 (Pym 90, 8033). -/
def v0_153 : VerseOf .Arabic := [
    [.Waw, .Ra, .Fa, .Ain, .Nun, .Alif],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Alif, .Lam, .Tta, .Waw, .Ra],
    [.Ba, .Mim, .Ya, .Tha, .Alif, .Qaf, .Ha, .Mim],
    [.Waw, .Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ba, .Alif, .Ba],
    [.Seen, .Jim, .Dal, .Alif],
    [.Waw, .Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Ba, .Ta],
    [.Waw, .Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Alif],
    [.Ghain, .Lam, .Ya, .Zah, .Alif]
  ]
theorem v0_153_pair : verseCount .Arabic v0_153 = 90 ∧ verseTotal .Arabic v0_153 = 8033 := ⟨rfl, rfl⟩

/-- 4:155 (Pym 103, 7246). -/
def v0_154 : VerseOf .Arabic := [
    [.Fa, .Ba, .Mim, .Alif],
    [.Nun, .Qaf, .Dad, .Ha, .Mim],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Ha, .Mim],
    [.Waw, .Kaf, .Fa, .Ra, .Ha, .Mim],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Ta, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Ba, .Ya, .Alif, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Qaf],
    [.Waw, .Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Qaf, .Lam, .Waw, .Ba, .Nun, .Alif],
    [.Ghain, .Lam, .Fa],
    [.Ba, .Lam],
    [.Tta, .Ba, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Ba, .Kaf, .Fa, .Ra, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_154_pair : verseCount .Arabic v0_154 = 103 ∧ verseTotal .Arabic v0_154 = 7246 := ⟨rfl, rfl⟩

/-- 4:156 (Pym 31, 2420). -/
def v0_155 : VerseOf .Arabic := [
    [.Waw, .Ba, .Kaf, .Fa, .Ra, .Ha, .Mim],
    [.Waw, .Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Mim, .Ra, .Ya, .Mim],
    [.Ba, .Ha, .Ta, .Alif, .Nun, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_155_pair : verseCount .Arabic v0_155 = 31 ∧ verseTotal .Arabic v0_155 = 2420 := ⟨rfl, rfl⟩

/-- 4:157 (Pym 128, 8275). -/
def v0_156 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Alif, .Nun, .Alif],
    [.Qaf, .Ta, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Qaf, .Ta, .Lam, .Waw, .Ha],
    [.Waw, .Mim, .Alif],
    [.Sad, .Lam, .Ba, .Waw, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Shin, .Ba, .Ha],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Lam, .Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Nun, .Ha],
    [.Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ta, .Ba, .Alif, .Ain],
    [.Alif, .Lam, .Zah, .Nun],
    [.Waw, .Mim, .Alif],
    [.Qaf, .Ta, .Lam, .Waw, .Ha],
    [.Ya, .Qaf, .Ya, .Nun, .Alif]
  ]
theorem v0_156_pair : verseCount .Arabic v0_156 = 128 ∧ verseTotal .Arabic v0_156 = 8275 := ⟨rfl, rfl⟩

/-- 4:158 (Pym 32, 816). -/
def v0_157 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ra, .Fa, .Ain, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya, .Ha],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_157_pair : verseCount .Arabic v0_157 = 32 ∧ verseTotal .Arabic v0_157 = 816 := ⟨rfl, rfl⟩

/-- 4:159 (Pym 57, 2255). -/
def v0_158 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ya, .Waw, .Mim, .Nun, .Nun],
    [.Ba, .Ha],
    [.Qaf, .Ba, .Lam],
    [.Mim, .Waw, .Ta, .Ha],
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Shin, .Ha, .Ya, .Dal, .Alif]
  ]
theorem v0_158_pair : verseCount .Arabic v0_158 = 57 ∧ verseTotal .Arabic v0_158 = 2255 := ⟨rfl, rfl⟩

/-- 4:160 (Pym 60, 4506). -/
def v0_159 : VerseOf .Arabic := [
    [.Fa, .Ba, .Zah, .Lam, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Dal, .Waw, .Alif],
    [.Hha, .Ra, .Mim, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Tta, .Ya, .Ba, .Alif, .Ta],
    [.Alif, .Hha, .Lam, .Ta],
    [.Lam, .Ha, .Mim],
    [.Waw, .Ba, .Sad, .Dal, .Ha, .Mim],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Alif]
  ]
theorem v0_159_pair : verseCount .Arabic v0_159 = 60 ∧ verseTotal .Arabic v0_159 = 4506 := ⟨rfl, rfl⟩

/-- 4:161 (Pym 73, 4224). -/
def v0_160 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Ba, .Alif],
    [.Waw, .Qaf, .Dal],
    [.Nun, .Ha, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Waw, .Alif, .Kaf, .Lam, .Ha, .Mim],
    [.Alif, .Mim, .Waw, .Alif, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_160_pair : verseCount .Arabic v0_160 = 73 ∧ verseTotal .Arabic v0_160 = 4224 := ⟨rfl, rfl⟩

/-- 4:162 (Pym 136, 6537). -/
def v0_161 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Ra, .Alif, .Seen, .Kha, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Waw, .Alif, .Lam, .Mim, .Qaf, .Ya, .Mim, .Ya, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Seen, .Nun, .Waw, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_161_pair : verseCount .Arabic v0_161 = 136 ∧ verseTotal .Arabic v0_161 = 6537 := ⟨rfl, rfl⟩

/-- 4:163 (Pym 131, 3324). -/
def v0_162 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Nun, .Waw, .Hha],
    [.Waw, .Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Waw, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Waw, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Waw, .Alif, .Lam, .Alif, .Seen, .Ba, .Alif, .Tta],
    [.Waw, .Ain, .Ya, .Seen, .Ya],
    [.Waw, .Alif, .Ya, .Waw, .Ba],
    [.Waw, .Ya, .Waw, .Nun, .Seen],
    [.Waw, .Ha, .Alif, .Ra, .Waw, .Nun],
    [.Waw, .Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Zay, .Ba, .Waw, .Ra, .Alif]
  ]
theorem v0_162_pair : verseCount .Arabic v0_162 = 131 ∧ verseTotal .Arabic v0_162 = 3324 := ⟨rfl, rfl⟩

/-- 4:164 (Pym 58, 2780). -/
def v0_163 : VerseOf .Arabic := [
    [.Waw, .Ra, .Seen, .Lam, .Alif],
    [.Qaf, .Dal],
    [.Qaf, .Sad, .Sad, .Nun, .Alif, .Ha, .Mim],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Ra, .Seen, .Lam, .Alif],
    [.Lam, .Mim],
    [.Nun, .Qaf, .Sad, .Sad, .Ha, .Mim],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Waw, .Kaf, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ta, .Kaf, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_163_pair : verseCount .Arabic v0_163 = 58 ∧ verseTotal .Arabic v0_163 = 2780 := ⟨rfl, rfl⟩

/-- 4:165 (Pym 66, 3183). -/
def v0_164 : VerseOf .Arabic := [
    [.Ra, .Seen, .Lam, .Alif],
    [.Mim, .Ba, .Shin, .Ra, .Ya, .Nun],
    [.Waw, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun],
    [.Lam, .Ya, .Lam, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Jim, .Ha],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_164_pair : verseCount .Arabic v0_164 = 66 ∧ verseTotal .Arabic v0_164 = 3183 := ⟨rfl, rfl⟩

/-- 4:166 (Pym 61, 1939). -/
def v0_165 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Shin, .Ha, .Dal],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Nun, .Zay, .Lam, .Ha],
    [.Ba, .Ain, .Lam, .Mim, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ya, .Shin, .Ha, .Dal, .Waw, .Nun],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif]
  ]
theorem v0_165_pair : verseCount .Arabic v0_165 = 61 ∧ verseTotal .Arabic v0_165 = 1939 := ⟨rfl, rfl⟩

/-- 4:167 (Pym 43, 3434). -/
def v0_166 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Dal],
    [.Dad, .Lam, .Waw, .Alif],
    [.Dad, .Lam, .Alif, .Lam, .Alif],
    [.Ba, .Ain, .Ya, .Dal, .Alif]
  ]
theorem v0_166_pair : verseCount .Arabic v0_166 = 43 ∧ verseTotal .Arabic v0_166 = 3434 := ⟨rfl, rfl⟩

/-- 4:168 (Pym 50, 4204). -/
def v0_167 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Zah, .Lam, .Mim, .Waw, .Alif],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Lam, .Ya, .Ha, .Dal, .Ya, .Ha, .Mim],
    [.Tta, .Ra, .Ya, .Qaf, .Alif]
  ]
theorem v0_167_pair : verseCount .Arabic v0_167 = 50 ∧ verseTotal .Arabic v0_167 = 4204 := ⟨rfl, rfl⟩

/-- 4:169 (Pym 44, 2532). -/
def v0_168 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Tta, .Ra, .Ya, .Qaf],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_168_pair : verseCount .Arabic v0_168 = 44 ∧ verseTotal .Arabic v0_168 = 2532 := ⟨rfl, rfl⟩

/-- 4:170 (Pym 99, 5279). -/
def v0_169 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim, .Alif],
    [.Hha, .Kaf, .Ya, .Mim, .Alif]
  ]
theorem v0_169_pair : verseCount .Arabic v0_169 = 99 ∧ verseTotal .Arabic v0_169 = 5279 := ⟨rfl, rfl⟩

/-- 4:171 (Pym 216, 11694) — word-decomposed (long verse). -/
def v0_170_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_170_w1 : WordOf .Arabic := [.Alif, .Ha, .Lam]
def v0_170_w2 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_170_w3 : WordOf .Arabic := [.Lam, .Alif]
def v0_170_w4 : WordOf .Arabic := [.Ta, .Ghain, .Lam, .Waw, .Alif]
def v0_170_w5 : WordOf .Arabic := [.Fa, .Ya]
def v0_170_w6 : WordOf .Arabic := [.Dal, .Ya, .Nun, .Kaf, .Mim]
def v0_170_w7 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_170_w8 : WordOf .Arabic := [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif]
def v0_170_w9 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_170_w10 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_170_w11 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_170_w12 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_170_w13 : WordOf .Arabic := [.Alif, .Nun, .Mim, .Alif]
def v0_170_w14 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha]
def v0_170_w15 : WordOf .Arabic := [.Ain, .Ya, .Seen, .Ya]
def v0_170_w16 : WordOf .Arabic := [.Alif, .Ba, .Nun]
def v0_170_w17 : WordOf .Arabic := [.Mim, .Ra, .Ya, .Mim]
def v0_170_w18 : WordOf .Arabic := [.Ra, .Seen, .Waw, .Lam]
def v0_170_w19 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_170_w20 : WordOf .Arabic := [.Waw, .Kaf, .Lam, .Mim, .Ta, .Ha]
def v0_170_w21 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Alif, .Ha, .Alif]
def v0_170_w22 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_170_w23 : WordOf .Arabic := [.Mim, .Ra, .Ya, .Mim]
def v0_170_w24 : WordOf .Arabic := [.Waw, .Ra, .Waw, .Hha]
def v0_170_w25 : WordOf .Arabic := [.Mim, .Nun, .Ha]
def v0_170_w26 : WordOf .Arabic := [.Fa, .Alif, .Mim, .Nun, .Waw, .Alif]
def v0_170_w27 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Lam, .Ha]
def v0_170_w28 : WordOf .Arabic := [.Waw, .Ra, .Seen, .Lam, .Ha]
def v0_170_w29 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_170_w30 : WordOf .Arabic := [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif]
def v0_170_w31 : WordOf .Arabic := [.Tha, .Lam, .Alif, .Tha, .Ha]
def v0_170_w32 : WordOf .Arabic := [.Alif, .Nun, .Ta, .Ha, .Waw, .Alif]
def v0_170_w33 : WordOf .Arabic := [.Kha, .Ya, .Ra, .Alif]
def v0_170_w34 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_170_w35 : WordOf .Arabic := [.Alif, .Nun, .Mim, .Alif]
def v0_170_w36 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_170_w37 : WordOf .Arabic := [.Alif, .Lam, .Ha]
def v0_170_w38 : WordOf .Arabic := [.Waw, .Alif, .Hha, .Dal]
def v0_170_w39 : WordOf .Arabic := [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha]
def v0_170_w40 : WordOf .Arabic := [.Alif, .Nun]
def v0_170_w41 : WordOf .Arabic := [.Ya, .Kaf, .Waw, .Nun]
def v0_170_w42 : WordOf .Arabic := [.Lam, .Ha]
def v0_170_w43 : WordOf .Arabic := [.Waw, .Lam, .Dal]
def v0_170_w44 : WordOf .Arabic := [.Lam, .Ha]
def v0_170_w45 : WordOf .Arabic := [.Mim, .Alif]
def v0_170_w46 : WordOf .Arabic := [.Fa, .Ya]
def v0_170_w47 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta]
def v0_170_w48 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_170_w49 : WordOf .Arabic := [.Fa, .Ya]
def v0_170_w50 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ra, .Dad]
def v0_170_w51 : WordOf .Arabic := [.Waw, .Kaf, .Fa, .Ya]
def v0_170_w52 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Lam, .Ha]
def v0_170_w53 : WordOf .Arabic := [.Waw, .Kaf, .Ya, .Lam, .Alif]
def v0_170 : VerseOf .Arabic := [v0_170_w0, v0_170_w1, v0_170_w2, v0_170_w3, v0_170_w4, v0_170_w5, v0_170_w6, v0_170_w7, v0_170_w8, v0_170_w9, v0_170_w10, v0_170_w11, v0_170_w12, v0_170_w13, v0_170_w14, v0_170_w15, v0_170_w16, v0_170_w17, v0_170_w18, v0_170_w19, v0_170_w20, v0_170_w21, v0_170_w22, v0_170_w23, v0_170_w24, v0_170_w25, v0_170_w26, v0_170_w27, v0_170_w28, v0_170_w29, v0_170_w30, v0_170_w31, v0_170_w32, v0_170_w33, v0_170_w34, v0_170_w35, v0_170_w36, v0_170_w37, v0_170_w38, v0_170_w39, v0_170_w40, v0_170_w41, v0_170_w42, v0_170_w43, v0_170_w44, v0_170_w45, v0_170_w46, v0_170_w47, v0_170_w48, v0_170_w49, v0_170_w50, v0_170_w51, v0_170_w52, v0_170_w53]
theorem v0_170_pair : verseCount .Arabic v0_170 = 216 ∧ verseTotal .Arabic v0_170 = 11694 := ⟨rfl, rfl⟩

/-- 4:172 (Pym 87, 4620). -/
def v0_171 : VerseOf .Arabic := [
    [.Lam, .Nun],
    [.Ya, .Seen, .Ta, .Nun, .Kaf, .Fa],
    [.Alif, .Lam, .Mim, .Seen, .Ya, .Hha],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Ain, .Ba, .Dal, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Lam, .Mim, .Qaf, .Ra, .Ba, .Waw, .Nun],
    [.Waw, .Mim, .Nun],
    [.Ya, .Seen, .Ta, .Nun, .Kaf, .Fa],
    [.Ain, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ta, .Ha],
    [.Waw, .Ya, .Seen, .Ta, .Kaf, .Ba, .Ra],
    [.Fa, .Seen, .Ya, .Hha, .Shin, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif]
  ]
theorem v0_171_pair : verseCount .Arabic v0_171 = 87 ∧ verseTotal .Arabic v0_171 = 4620 := ⟨rfl, rfl⟩

/-- 4:173 (Pym 129, 8050). -/
def v0_172 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Fa, .Ya, .Waw, .Fa, .Ya, .Ha, .Mim],
    [.Alif, .Jim, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Ya, .Zay, .Ya, .Dal, .Ha, .Mim],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Nun, .Kaf, .Fa, .Waw, .Alif],
    [.Waw, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Fa, .Ya, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_172_pair : verseCount .Arabic v0_172 = 129 ∧ verseTotal .Arabic v0_172 = 8050 := ⟨rfl, rfl⟩

/-- 4:174 (Pym 50, 1555). -/
def v0_173 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ba, .Ra, .Ha, .Alif, .Nun],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Nun, .Waw, .Ra, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_173_pair : verseCount .Arabic v0_173 = 50 ∧ verseTotal .Arabic v0_173 = 1555 := ⟨rfl, rfl⟩

/-- 4:175 (Pym 73, 4961). -/
def v0_174 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ain, .Ta, .Sad, .Mim, .Waw, .Alif],
    [.Ba, .Ha],
    [.Fa, .Seen, .Ya, .Dal, .Kha, .Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Ha],
    [.Waw, .Fa, .Dad, .Lam],
    [.Waw, .Ya, .Ha, .Dal, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Sad, .Ra, .Alif, .Tta, .Alif],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim, .Alif]
  ]
theorem v0_174_pair : verseCount .Arabic v0_174 = 73 ∧ verseTotal .Arabic v0_174 = 4961 := ⟨rfl, rfl⟩

/-- 4:176 (Pym 191, 15540). -/
def v0_175 : VerseOf .Arabic := [
    [.Ya, .Seen, .Ta, .Fa, .Ta, .Waw, .Nun, .Kaf],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Fa, .Ta, .Ya, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Lam, .Alif, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Mim, .Ra, .Waw],
    [.Ha, .Lam, .Kaf],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha],
    [.Waw, .Lam, .Dal],
    [.Waw, .Lam, .Ha],
    [.Alif, .Kha, .Ta],
    [.Fa, .Lam, .Ha, .Alif],
    [.Nun, .Sad, .Fa],
    [.Mim, .Alif],
    [.Ta, .Ra, .Kaf],
    [.Waw, .Ha, .Waw],
    [.Ya, .Ra, .Tha, .Ha, .Alif],
    [.Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha, .Alif],
    [.Waw, .Lam, .Dal],
    [.Fa, .Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Ta, .Alif],
    [.Alif, .Tha, .Nun, .Ta, .Ya, .Nun],
    [.Fa, .Lam, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Tha, .Lam, .Tha, .Alif, .Nun],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ra, .Kaf],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Kha, .Waw, .Ha],
    [.Ra, .Jim, .Alif, .Lam, .Alif],
    [.Waw, .Nun, .Seen, .Alif, .Alif],
    [.Fa, .Lam, .Lam, .Dhal, .Kaf, .Ra],
    [.Mim, .Tha, .Lam],
    [.Hha, .Zah],
    [.Alif, .Lam, .Alif, .Nun, .Tha, .Ya, .Ya, .Nun],
    [.Ya, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Dad, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_175_pair : verseCount .Arabic v0_175 = 191 ∧ verseTotal .Arabic v0_175 = 15540 := ⟨rfl, rfl⟩
