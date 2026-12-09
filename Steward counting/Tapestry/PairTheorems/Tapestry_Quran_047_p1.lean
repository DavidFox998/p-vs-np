/-!
# The Tapestry — Quran 047, part 1 of 1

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


/-- 47:1 (Pym 54, 3297). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Dad, .Lam],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 54 ∧ verseTotal .Arabic v0_0 = 3297 := ⟨rfl, rfl⟩

/-- 47:2 (Pym 81, 3742). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Waw, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya],
    [.Mim, .Hha, .Mim, .Dal],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Kaf, .Fa, .Ra],
    [.Ain, .Nun, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Alif, .Sad, .Lam, .Hha],
    [.Ba, .Alif, .Lam, .Ha, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 81 ∧ verseTotal .Arabic v0_1 = 3742 := ⟨rfl, rfl⟩

/-- 47:3 (Pym 81, 6992). -/
def v0_2 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Mim, .Tha, .Alif, .Lam, .Ha, .Mim]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 81 ∧ verseTotal .Arabic v0_2 = 6992 := ⟨rfl, rfl⟩

/-- 47:4 (Pym 167, 17085). -/
def v0_3 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Lam, .Qaf, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Dad, .Ra, .Ba],
    [.Alif, .Lam, .Ra, .Qaf, .Alif, .Ba],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Tha, .Kha, .Nun, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Fa, .Shin, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Waw, .Tha, .Alif, .Qaf],
    [.Fa, .Alif, .Mim, .Alif],
    [.Mim, .Nun, .Alif],
    [.Ba, .Ain, .Dal],
    [.Waw, .Alif, .Mim, .Alif],
    [.Fa, .Dal, .Alif, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ta, .Dad, .Ain],
    [.Alif, .Lam, .Hha, .Ra, .Ba],
    [.Alif, .Waw, .Zay, .Alif, .Ra, .Ha, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Lam, .Waw],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif, .Nun, .Ta, .Sad, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Ya, .Ba, .Lam, .Waw],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Ba, .Ba, .Ain, .Dad],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Nun],
    [.Ya, .Dad, .Lam],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 167 ∧ verseTotal .Arabic v0_3 = 17085 := ⟨rfl, rfl⟩

/-- 47:5 (Pym 17, 356). -/
def v0_4 : VerseOf .Arabic := [
    [.Seen, .Ya, .Ha, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Ya, .Sad, .Lam, .Hha],
    [.Ba, .Alif, .Lam, .Ha, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 17 ∧ verseTotal .Arabic v0_4 = 356 := ⟨rfl, rfl⟩

/-- 47:6 (Pym 20, 1215). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Ya, .Dal, .Kha, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ain, .Ra, .Fa, .Ha, .Alif],
    [.Lam, .Ha, .Mim]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 20 ∧ verseTotal .Arabic v0_5 = 1215 := ⟨rfl, rfl⟩

/-- 47:7 (Pym 46, 3315). -/
def v0_6 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Nun, .Sad, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Nun, .Sad, .Ra, .Kaf, .Mim],
    [.Waw, .Ya, .Tha, .Ba, .Ta],
    [.Alif, .Qaf, .Dal, .Alif, .Mim, .Kaf, .Mim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 46 ∧ verseTotal .Arabic v0_6 = 3315 := ⟨rfl, rfl⟩

/-- 47:8 (Pym 30, 2814). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ta, .Ain, .Seen, .Alif],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Dad, .Lam],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 30 ∧ verseTotal .Arabic v0_7 = 2814 := ⟨rfl, rfl⟩

/-- 47:9 (Pym 35, 1562). -/
def v0_8 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Ra, .Ha, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Hha, .Ba, .Tta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 35 ∧ verseTotal .Arabic v0_8 = 1562 := ⟨rfl, rfl⟩

/-- 47:10 (Pym 75, 5694). -/
def v0_9 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Mim],
    [.Ya, .Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Dal, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Alif, .Mim, .Tha, .Alif, .Lam, .Ha, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 75 ∧ verseTotal .Arabic v0_9 = 5694 := ⟨rfl, rfl⟩

/-- 47:11 (Pym 44, 2485). -/
def v0_10 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Lam, .Alif],
    [.Mim, .Waw, .Lam, .Ya],
    [.Lam, .Ha, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 44 ∧ verseTotal .Arabic v0_10 = 2485 := ⟨rfl, rfl⟩

/-- 47:12 (Pym 108, 8450). -/
def v0_11 : VerseOf .Arabic := [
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
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Ta, .Mim, .Ta, .Ain, .Waw, .Nun],
    [.Waw, .Ya, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Kaf, .Mim, .Alif],
    [.Ta, .Alif, .Kaf, .Lam],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Waw, .Alif, .Lam, .Nun, .Alif, .Ra],
    [.Mim, .Tha, .Waw, .Ya],
    [.Lam, .Ha, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 108 ∧ verseTotal .Arabic v0_11 = 8450 := ⟨rfl, rfl⟩

/-- 47:13 (Pym 54, 4087). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Ha, .Ya],
    [.Alif, .Shin, .Dal],
    [.Qaf, .Waw, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ta, .Kaf],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Kha, .Ra, .Jim, .Ta, .Kaf],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Nun, .Alif, .Sad, .Ra],
    [.Lam, .Ha, .Mim]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 54 ∧ verseTotal .Arabic v0_12 = 4087 := ⟨rfl, rfl⟩

/-- 47:14 (Pym 48, 1685). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Kaf, .Mim, .Nun],
    [.Zay, .Ya, .Nun],
    [.Lam, .Ha],
    [.Seen, .Waw, .Alif],
    [.Ain, .Mim, .Lam, .Ha],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 48 ∧ verseTotal .Arabic v0_13 = 1685 := ⟨rfl, rfl⟩

/-- 47:15 (Pym 172, 14162). -/
def v0_14 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Nun],
    [.Mim, .Alif, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Seen, .Nun],
    [.Waw, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Nun],
    [.Lam, .Ba, .Nun],
    [.Lam, .Mim],
    [.Ya, .Ta, .Ghain, .Ya, .Ra],
    [.Tta, .Ain, .Mim, .Ha],
    [.Waw, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Nun],
    [.Kha, .Mim, .Ra],
    [.Lam, .Dhal, .Ha],
    [.Lam, .Lam, .Shin, .Alif, .Ra, .Ba, .Ya, .Nun],
    [.Waw, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Nun],
    [.Ain, .Seen, .Lam],
    [.Mim, .Sad, .Fa, .Ya],
    [.Waw, .Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Waw, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Kaf, .Mim, .Nun],
    [.Ha, .Waw],
    [.Kha, .Alif, .Lam, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Seen, .Qaf, .Waw, .Alif],
    [.Mim, .Alif, .Alif],
    [.Hha, .Mim, .Ya, .Mim, .Alif],
    [.Fa, .Qaf, .Tta, .Ain],
    [.Alif, .Mim, .Ain, .Alif, .Alif, .Ha, .Mim]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 172 ∧ verseTotal .Arabic v0_14 = 14162 := ⟨rfl, rfl⟩

/-- 47:16 (Pym 104, 7427). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Seen, .Ta, .Mim, .Ain],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Kaf],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Fa, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Tta, .Ba, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 104 ∧ verseTotal .Arabic v0_15 = 7427 := ⟨rfl, rfl⟩

/-- 47:17 (Pym 32, 2295). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ha, .Ta, .Dal, .Waw, .Alif],
    [.Zay, .Alif, .Dal, .Ha, .Mim],
    [.Ha, .Dal, .Ya],
    [.Waw, .Alif, .Ta, .Alif, .Ha, .Mim],
    [.Ta, .Qaf, .Waw, .Alif, .Ha, .Mim]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 32 ∧ verseTotal .Arabic v0_16 = 2295 := ⟨rfl, rfl⟩

/-- 47:18 (Pym 65, 6884). -/
def v0_17 : VerseOf .Arabic := [
    [.Fa, .Ha, .Lam],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Alif, .Nun],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Jim, .Alif, .Alif],
    [.Alif, .Shin, .Ra, .Alif, .Tta, .Ha, .Alif],
    [.Fa, .Alif, .Nun, .Ya],
    [.Lam, .Ha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Dhal, .Kaf, .Ra, .Alif, .Ha, .Mim]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 65 ∧ verseTotal .Arabic v0_17 = 6884 := ⟨rfl, rfl⟩

/-- 47:19 (Pym 73, 5294). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Dhal, .Nun, .Ba, .Kaf],
    [.Waw, .Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Ta, .Qaf, .Lam, .Ba, .Kaf, .Mim],
    [.Waw, .Mim, .Tha, .Waw, .Alif, .Kaf, .Mim]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 73 ∧ verseTotal .Arabic v0_18 = 5294 := ⟨rfl, rfl⟩

/-- 47:20 (Pym 117, 12511). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Nun, .Zay, .Lam, .Ta],
    [.Seen, .Waw, .Ra, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Ta],
    [.Seen, .Waw, .Ra, .Ha],
    [.Mim, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Qaf, .Ta, .Alif, .Lam],
    [.Ra, .Alif, .Ya, .Ta],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Nun, .Zah, .Ra],
    [.Alif, .Lam, .Mim, .Ghain, .Shin, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Fa, .Alif, .Waw, .Lam, .Ya],
    [.Lam, .Ha, .Mim]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 117 ∧ verseTotal .Arabic v0_19 = 12511 := ⟨rfl, rfl⟩

/-- 47:21 (Pym 48, 3164). -/
def v0_20 : VerseOf .Arabic := [
    [.Tta, .Alif, .Ain, .Ha],
    [.Waw, .Qaf, .Waw, .Lam],
    [.Mim, .Ain, .Ra, .Waw, .Fa],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ain, .Zay, .Mim],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Fa, .Lam, .Waw],
    [.Sad, .Dal, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Alif, .Nun],
    [.Kha, .Ya, .Ra, .Alif],
    [.Lam, .Ha, .Mim]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 48 ∧ verseTotal .Arabic v0_20 = 3164 := ⟨rfl, rfl⟩

/-- 47:22 (Pym 45, 4258). -/
def v0_21 : VerseOf .Arabic := [
    [.Fa, .Ha, .Lam],
    [.Ain, .Seen, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ta, .Waw, .Lam, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ta, .Fa, .Seen, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ta, .Qaf, .Tta, .Ain, .Waw, .Alif],
    [.Alif, .Ra, .Hha, .Alif, .Mim, .Kaf, .Mim]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 45 ∧ verseTotal .Arabic v0_21 = 4258 := ⟨rfl, rfl⟩

/-- 47:23 (Pym 37, 1841). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Sad, .Mim, .Ha, .Mim],
    [.Waw, .Alif, .Ain, .Mim, .Ya],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 37 ∧ verseTotal .Arabic v0_22 = 1841 := ⟨rfl, rfl⟩

/-- 47:24 (Pym 33, 1673). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Ta, .Dal, .Ba, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Qaf, .Fa, .Alif, .Lam, .Ha, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 33 ∧ verseTotal .Arabic v0_23 = 1673 := ⟨rfl, rfl⟩

/-- 47:25 (Pym 63, 3345). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ra, .Ta, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Dal, .Ba, .Alif, .Ra, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Ta, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Seen, .Waw, .Lam],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Mim, .Lam, .Ya],
    [.Lam, .Ha, .Mim]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 63 ∧ verseTotal .Arabic v0_24 = 3345 := ⟨rfl, rfl⟩

/-- 47:26 (Pym 65, 4454). -/
def v0_25 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Ra, .Ha, .Waw, .Alif],
    [.Mim, .Alif],
    [.Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Nun, .Tta, .Ya, .Ain, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Seen, .Ra, .Alif, .Ra, .Ha, .Mim]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 65 ∧ verseTotal .Arabic v0_25 = 4454 := ⟨rfl, rfl⟩

/-- 47:27 (Pym 41, 3352). -/
def v0_26 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Ya, .Fa],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Waw, .Fa, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ya, .Dad, .Ra, .Ba, .Waw, .Nun],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Waw, .Alif, .Dal, .Ba, .Alif, .Ra, .Ha, .Mim]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 41 ∧ verseTotal .Arabic v0_26 = 3352 := ⟨rfl, rfl⟩

/-- 47:28 (Pym 48, 3692). -/
def v0_27 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Seen, .Kha, .Tta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Ra, .Ha, .Waw, .Alif],
    [.Ra, .Dad, .Waw, .Alif, .Nun, .Ha],
    [.Fa, .Alif, .Hha, .Ba, .Tta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 48 ∧ verseTotal .Arabic v0_27 = 3692 := ⟨rfl, rfl⟩

/-- 47:29 (Pym 40, 5122). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Hha, .Seen, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Ya, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Dad, .Ghain, .Alif, .Nun, .Ha, .Mim]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 40 ∧ verseTotal .Arabic v0_28 = 5122 := ⟨rfl, rfl⟩

/-- 47:30 (Pym 66, 3464). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Nun, .Shin, .Alif, .Alif],
    [.Lam, .Alif, .Ra, .Ya, .Nun, .Alif, .Kaf, .Ha, .Mim],
    [.Fa, .Lam, .Ain, .Ra, .Fa, .Ta, .Ha, .Mim],
    [.Ba, .Seen, .Ya, .Mim, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Ta, .Ain, .Ra, .Fa, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Lam, .Hha, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Kaf, .Mim]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 66 ∧ verseTotal .Arabic v0_29 = 3464 := ⟨rfl, rfl⟩

/-- 47:31 (Pym 50, 2484). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Lam, .Nun, .Ba, .Lam, .Waw, .Nun, .Kaf, .Mim],
    [.Hha, .Ta, .Ya],
    [.Nun, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Mim, .Jim, .Alif, .Ha, .Dal, .Ya, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun],
    [.Waw, .Nun, .Ba, .Lam, .Waw],
    [.Alif, .Kha, .Ba, .Alif, .Ra, .Kaf, .Mim]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 50 ∧ verseTotal .Arabic v0_30 = 2484 := ⟨rfl, rfl⟩

/-- 47:32 (Pym 86, 4845). -/
def v0_31 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Shin, .Alif, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Ta, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Lam, .Nun],
    [.Ya, .Dad, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Seen, .Ya, .Hha, .Ba, .Tta],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 86 ∧ verseTotal .Arabic v0_31 = 4845 := ⟨rfl, rfl⟩

/-- 47:33 (Pym 55, 2197). -/
def v0_32 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ba, .Tta, .Lam, .Waw, .Alif],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Kaf, .Mim]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 55 ∧ verseTotal .Arabic v0_32 = 2197 := ⟨rfl, rfl⟩

/-- 47:34 (Pym 55, 4475). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Sad, .Dal, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Mim, .Alif, .Ta, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Fa, .Alif, .Ra],
    [.Fa, .Lam, .Nun],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha, .Mim]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 55 ∧ verseTotal .Arabic v0_33 = 4475 := ⟨rfl, rfl⟩

/-- 47:35 (Pym 58, 3147). -/
def v0_34 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Ta, .Ha, .Nun, .Waw, .Alif],
    [.Waw, .Ta, .Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Seen, .Lam, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Waw, .Lam, .Nun],
    [.Ya, .Ta, .Ra, .Kaf, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Kaf, .Mim]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 58 ∧ verseTotal .Arabic v0_34 = 3147 := ⟨rfl, rfl⟩

/-- 47:36 (Pym 65, 2947). -/
def v0_35 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Lam, .Ain, .Ba],
    [.Waw, .Lam, .Ha, .Waw],
    [.Waw, .Alif, .Nun],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Ya, .Waw, .Ta, .Kaf, .Mim],
    [.Alif, .Jim, .Waw, .Ra, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 65 ∧ verseTotal .Arabic v0_35 = 2947 := ⟨rfl, rfl⟩

/-- 47:37 (Pym 35, 4232). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Seen, .Alif, .Lam, .Kaf, .Mim, .Waw, .Ha, .Alif],
    [.Fa, .Ya, .Hha, .Fa, .Kaf, .Mim],
    [.Ta, .Ba, .Kha, .Lam, .Waw, .Alif],
    [.Waw, .Ya, .Kha, .Ra, .Jim],
    [.Alif, .Dad, .Ghain, .Alif, .Nun, .Kaf, .Mim]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 35 ∧ verseTotal .Arabic v0_36 = 4232 := ⟨rfl, rfl⟩

/-- 47:38 (Pym 129, 11016). -/
def v0_37 : VerseOf .Arabic := [
    [.Ha, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Lam, .Ta, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ya, .Ba, .Kha, .Lam],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ba, .Kha, .Lam],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ba, .Kha, .Lam],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ghain, .Nun, .Ya],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Fa, .Qaf, .Ra, .Alif, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ta, .Waw, .Lam, .Waw, .Alif],
    [.Ya, .Seen, .Ta, .Ba, .Dal, .Lam],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ghain, .Ya, .Ra, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Alif, .Mim, .Tha, .Alif, .Lam, .Kaf, .Mim]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 129 ∧ verseTotal .Arabic v0_37 = 11016 := ⟨rfl, rfl⟩
