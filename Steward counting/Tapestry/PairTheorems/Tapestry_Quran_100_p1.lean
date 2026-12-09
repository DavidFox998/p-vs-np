/-!
# The Tapestry — Quran 100, part 1 of 1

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


/-- 100:1 (Pym 32, 2120). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Ain, .Alif, .Dal, .Ya, .Alif, .Ta],
    [.Dad, .Ba, .Hha, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 32 ∧ verseTotal .Arabic v0_0 = 2120 := ⟨rfl, rfl⟩

/-- 100:2 (Pym 13, 881). -/
def v0_1 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Mim, .Waw, .Ra, .Ya, .Alif, .Ta],
    [.Qaf, .Dal, .Hha, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 881 := ⟨rfl, rfl⟩

/-- 100:3 (Pym 13, 1863). -/
def v0_2 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Mim, .Ghain, .Ya, .Ra, .Alif, .Ta],
    [.Sad, .Ba, .Hha, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 13 ∧ verseTotal .Arabic v0_2 = 1863 := ⟨rfl, rfl⟩

/-- 100:4 (Pym 11, 1059). -/
def v0_3 : VerseOf .Arabic := [
    [.Fa, .Alif, .Tha, .Ra, .Nun],
    [.Ba, .Ha],
    [.Nun, .Qaf, .Ain, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 11 ∧ verseTotal .Arabic v0_3 = 1059 := ⟨rfl, rfl⟩

/-- 100:5 (Pym 11, 326). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Waw, .Seen, .Tta, .Nun],
    [.Ba, .Ha],
    [.Jim, .Mim, .Ain, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 11 ∧ verseTotal .Arabic v0_4 = 326 := ⟨rfl, rfl⟩

/-- 100:6 (Pym 18, 591). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Lam, .Ra, .Ba, .Ha],
    [.Lam, .Kaf, .Nun, .Waw, .Dal]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 18 ∧ verseTotal .Arabic v0_5 = 591 := ⟨rfl, rfl⟩

/-- 100:7 (Pym 15, 1271). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 15 ∧ verseTotal .Arabic v0_6 = 1271 := ⟨rfl, rfl⟩

/-- 100:8 (Pym 17, 1291). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Hha, .Ba],
    [.Alif, .Lam, .Kha, .Ya, .Ra],
    [.Lam, .Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 17 ∧ verseTotal .Arabic v0_7 = 1291 := ⟨rfl, rfl⟩

/-- 100:9 (Pym 25, 2206). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Ba, .Ain, .Tha, .Ra],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Ba, .Waw, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 25 ∧ verseTotal .Arabic v0_8 = 2206 := ⟨rfl, rfl⟩

/-- 100:10 (Pym 14, 596). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Hha, .Sad, .Lam],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 14 ∧ verseTotal .Arabic v0_9 = 596 := ⟨rfl, rfl⟩

/-- 100:11 (Pym 19, 1953). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ba, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 19 ∧ verseTotal .Arabic v0_10 = 1953 := ⟨rfl, rfl⟩
