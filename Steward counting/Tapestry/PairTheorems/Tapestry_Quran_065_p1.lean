/-!
# The Tapestry — Quran 065, part 1 of 1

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


/-- 65:1 (Pym 192, 13041). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Tta, .Lam, .Qaf, .Ta, .Mim],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Fa, .Tta, .Lam, .Qaf, .Waw, .Ha, .Nun],
    [.Lam, .Ain, .Dal, .Ta, .Ha, .Nun],
    [.Waw, .Alif, .Hha, .Sad, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dal, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Kha, .Ra, .Jim, .Waw, .Ha, .Nun],
    [.Mim, .Nun],
    [.Ba, .Ya, .Waw, .Ta, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kha, .Ra, .Jim, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Nun],
    [.Ba, .Fa, .Alif, .Hha, .Shin, .Ha],
    [.Mim, .Ba, .Ya, .Nun, .Ha],
    [.Waw, .Ta, .Lam, .Kaf],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Ain, .Dal],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Zah, .Lam, .Mim],
    [.Nun, .Fa, .Seen, .Ha],
    [.Lam, .Alif],
    [.Ta, .Dal, .Ra, .Ya],
    [.Lam, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Dal, .Tha],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Mim, .Ra, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 192 ∧ verseTotal .Arabic v0_0 = 13041 := ⟨rfl, rfl⟩

/-- 65:2 (Pym 132, 10035). -/
def v0_1 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain, .Nun],
    [.Alif, .Jim, .Lam, .Ha, .Nun],
    [.Fa, .Alif, .Mim, .Seen, .Kaf, .Waw, .Ha, .Nun],
    [.Ba, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Alif, .Waw],
    [.Fa, .Alif, .Ra, .Qaf, .Waw, .Ha, .Nun],
    [.Ba, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Alif, .Shin, .Ha, .Dal, .Waw, .Alif],
    [.Dhal, .Waw, .Ya],
    [.Ain, .Dal, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Ya, .Waw, .Ain, .Zah],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Ain, .Lam],
    [.Lam, .Ha],
    [.Mim, .Kha, .Ra, .Jim, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 132 ∧ verseTotal .Arabic v0_1 = 10035 := ⟨rfl, rfl⟩

/-- 65:3 (Pym 73, 4716). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ra, .Zay, .Qaf, .Ha],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ta, .Seen, .Ba],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Waw, .Kaf, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ha, .Waw],
    [.Hha, .Seen, .Ba, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Ghain],
    [.Alif, .Mim, .Ra, .Ha],
    [.Qaf, .Dal],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ra, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 73 ∧ verseTotal .Arabic v0_2 = 4716 := ⟨rfl, rfl⟩

/-- 65:4 (Pym 118, 8924). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Alif, .Ya, .Ya],
    [.Ya, .Ya, .Seen, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Ya, .Dad],
    [.Mim, .Nun],
    [.Nun, .Seen, .Alif, .Ya, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Ra, .Ta, .Ba, .Ta, .Mim],
    [.Fa, .Ain, .Dal, .Ta, .Ha, .Nun],
    [.Tha, .Lam, .Alif, .Tha, .Ha],
    [.Alif, .Shin, .Ha, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Alif, .Ya, .Ya],
    [.Lam, .Mim],
    [.Ya, .Hha, .Dad, .Nun],
    [.Waw, .Alif, .Waw, .Lam, .Alif, .Ta],
    [.Alif, .Lam, .Alif, .Hha, .Mim, .Alif, .Lam],
    [.Alif, .Jim, .Lam, .Ha, .Nun],
    [.Alif, .Nun],
    [.Ya, .Dad, .Ain, .Nun],
    [.Hha, .Mim, .Lam, .Ha, .Nun],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Ain, .Lam],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra, .Ha],
    [.Ya, .Seen, .Ra, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 118 ∧ verseTotal .Arabic v0_3 = 8924 := ⟨rfl, rfl⟩

/-- 65:5 (Pym 54, 4110). -/
def v0_4 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Zay, .Lam, .Ha],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ain, .Nun, .Ha],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Ha],
    [.Waw, .Ya, .Ain, .Zah, .Mim],
    [.Lam, .Ha],
    [.Alif, .Jim, .Ra, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 54 ∧ verseTotal .Arabic v0_4 = 4110 := ⟨rfl, rfl⟩

/-- 65:6 (Pym 146, 14158). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Seen, .Kaf, .Nun, .Waw, .Ha, .Nun],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Seen, .Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Nun],
    [.Waw, .Jim, .Dal, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Dad, .Alif, .Ra, .Waw, .Ha, .Nun],
    [.Lam, .Ta, .Dad, .Ya, .Qaf, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun],
    [.Alif, .Waw, .Lam, .Alif, .Ta],
    [.Hha, .Mim, .Lam],
    [.Fa, .Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Hha, .Ta, .Ya],
    [.Ya, .Dad, .Ain, .Nun],
    [.Hha, .Mim, .Lam, .Ha, .Nun],
    [.Fa, .Alif, .Nun],
    [.Alif, .Ra, .Dad, .Ain, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Alif, .Ta, .Waw, .Ha, .Nun],
    [.Alif, .Jim, .Waw, .Ra, .Ha, .Nun],
    [.Waw, .Alif, .Ta, .Mim, .Ra, .Waw, .Alif],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Ba, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ain, .Alif, .Seen, .Ra, .Ta, .Mim],
    [.Fa, .Seen, .Ta, .Ra, .Dad, .Ain],
    [.Lam, .Ha],
    [.Alif, .Kha, .Ra, .Ya]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 146 ∧ verseTotal .Arabic v0_5 = 14158 := ⟨rfl, rfl⟩

/-- 65:7 (Pym 90, 5292). -/
def v0_6 : VerseOf .Arabic := [
    [.Lam, .Ya, .Nun, .Fa, .Qaf],
    [.Dhal, .Waw],
    [.Seen, .Ain, .Ha],
    [.Mim, .Nun],
    [.Seen, .Ain, .Ta, .Ha],
    [.Waw, .Mim, .Nun],
    [.Qaf, .Dal, .Ra],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ra, .Zay, .Qaf, .Ha],
    [.Fa, .Lam, .Ya, .Nun, .Fa, .Qaf],
    [.Mim, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Lam, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Fa, .Seen, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Alif],
    [.Seen, .Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ain, .Dal],
    [.Ain, .Seen, .Ra],
    [.Ya, .Seen, .Ra, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 90 ∧ verseTotal .Arabic v0_6 = 5292 := ⟨rfl, rfl⟩

/-- 65:8 (Pym 64, 4711). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Ain, .Ta, .Ta],
    [.Ain, .Nun],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Ha, .Alif],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Fa, .Hha, .Alif, .Seen, .Ba, .Nun, .Alif, .Ha, .Alif],
    [.Hha, .Seen, .Alif, .Ba, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Waw, .Ain, .Dhal, .Ba, .Nun, .Alif, .Ha, .Alif],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Nun, .Kaf, .Ra, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 64 ∧ verseTotal .Arabic v0_7 = 4711 := ⟨rfl, rfl⟩

/-- 65:9 (Pym 32, 2930). -/
def v0_8 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Alif, .Qaf, .Ta],
    [.Waw, .Ba, .Alif, .Lam],
    [.Alif, .Mim, .Ra, .Ha, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Mim, .Ra, .Ha, .Alif],
    [.Kha, .Seen, .Ra, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 32 ∧ verseTotal .Arabic v0_8 = 2930 := ⟨rfl, rfl⟩

/-- 65:10 (Pym 72, 4257). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Qaf, .Dal],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Dhal, .Kaf, .Ra, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 72 ∧ verseTotal .Arabic v0_9 = 4257 := ⟨rfl, rfl⟩

/-- 65:11 (Pym 153, 11055). -/
def v0_10 : VerseOf .Arabic := [
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Ya, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Lam, .Ya, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Waw, .Ra],
    [.Waw, .Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Ya, .Dal, .Kha, .Lam, .Ha],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Qaf, .Dal],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha],
    [.Ra, .Zay, .Qaf, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 153 ∧ verseTotal .Arabic v0_10 = 11055 := ⟨rfl, rfl⟩

/-- 65:12 (Pym 96, 7045). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Seen, .Ba, .Ain],
    [.Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Tha, .Lam, .Ha, .Nun],
    [.Ya, .Ta, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Ba, .Ya, .Nun, .Ha, .Nun],
    [.Lam, .Ta, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Dal],
    [.Alif, .Hha, .Alif, .Tta],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Mim, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 96 ∧ verseTotal .Arabic v0_11 = 7045 := ⟨rfl, rfl⟩
