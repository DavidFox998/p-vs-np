/-!
# The Tapestry — Quran 091, part 1 of 1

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


/-- 91:1 (Pym 31, 2044). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Dad, .Hha, .Alif, .Ha, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 31 ∧ verseTotal .Arabic v0_0 = 2044 := ⟨rfl, rfl⟩

/-- 91:2 (Pym 14, 1516). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Lam, .Alif, .Ha, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 14 ∧ verseTotal .Arabic v0_1 = 1516 := ⟨rfl, rfl⟩

/-- 91:3 (Pym 15, 1035). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Lam, .Alif, .Ha, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 15 ∧ verseTotal .Arabic v0_2 = 1035 := ⟨rfl, rfl⟩

/-- 91:4 (Pym 15, 2126). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Alif, .Dhal, .Alif],
    [.Ya, .Ghain, .Shin, .Alif, .Ha, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 15 ∧ verseTotal .Arabic v0_3 = 2126 := ⟨rfl, rfl⟩

/-- 91:5 (Pym 15, 245). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ba, .Nun, .Alif, .Ha, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 15 ∧ verseTotal .Arabic v0_4 = 245 := ⟨rfl, rfl⟩

/-- 91:6 (Pym 14, 1109). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Tta, .Hha, .Alif, .Ha, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 14 ∧ verseTotal .Arabic v0_5 = 1109 := ⟨rfl, rfl⟩

/-- 91:7 (Pym 12, 316). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Nun, .Fa, .Seen],
    [.Waw, .Mim, .Alif],
    [.Seen, .Waw, .Alif, .Ha, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 12 ∧ verseTotal .Arabic v0_6 = 316 := ⟨rfl, rfl⟩

/-- 91:8 (Pym 20, 976). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ha, .Mim, .Ha, .Alif],
    [.Fa, .Jim, .Waw, .Ra, .Ha, .Alif],
    [.Waw, .Ta, .Qaf, .Waw, .Alif, .Ha, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 20 ∧ verseTotal .Arabic v0_7 = 976 := ⟨rfl, rfl⟩

/-- 91:9 (Pym 13, 347). -/
def v0_8 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Alif, .Fa, .Lam, .Hha],
    [.Mim, .Nun],
    [.Zay, .Kaf, .Alif, .Ha, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 13 ∧ verseTotal .Arabic v0_8 = 347 := ⟨rfl, rfl⟩

/-- 91:10 (Pym 13, 874). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dal],
    [.Kha, .Alif, .Ba],
    [.Mim, .Nun],
    [.Dal, .Seen, .Alif, .Ha, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 13 ∧ verseTotal .Arabic v0_9 = 874 := ⟨rfl, rfl⟩

/-- 91:11 (Pym 15, 2696). -/
def v0_10 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Ba, .Ta],
    [.Tha, .Mim, .Waw, .Dal],
    [.Ba, .Tta, .Ghain, .Waw, .Alif, .Ha, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 15 ∧ verseTotal .Arabic v0_10 = 2696 := ⟨rfl, rfl⟩

/-- 91:12 (Pym 13, 1732). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Alif, .Nun, .Ba, .Ain, .Tha],
    [.Alif, .Shin, .Qaf, .Alif, .Ha, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 13 ∧ verseTotal .Arabic v0_11 = 1732 := ⟨rfl, rfl⟩

/-- 91:13 (Pym 30, 1053). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Alif, .Qaf, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Seen, .Qaf, .Ya, .Alif, .Ha, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 30 ∧ verseTotal .Arabic v0_12 = 1053 := ⟨rfl, rfl⟩

/-- 91:14 (Pym 39, 2797). -/
def v0_13 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha],
    [.Fa, .Ain, .Qaf, .Ra, .Waw, .Ha, .Alif],
    [.Fa, .Dal, .Mim, .Dal, .Mim],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ba, .Dhal, .Nun, .Ba, .Ha, .Mim],
    [.Fa, .Seen, .Waw, .Alif, .Ha, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 39 ∧ verseTotal .Arabic v0_13 = 2797 := ⟨rfl, rfl⟩

/-- 91:15 (Pym 13, 907). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Kha, .Alif, .Fa],
    [.Ain, .Qaf, .Ba, .Alif, .Ha, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 13 ∧ verseTotal .Arabic v0_14 = 907 := ⟨rfl, rfl⟩
