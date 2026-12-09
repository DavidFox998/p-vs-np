/-!
# The Tapestry — Quran 010, part 1 of 1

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


/-- 10:1 (Pym 41, 2442). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Ra],
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 41 ∧ verseTotal .Arabic v0_0 = 2442 := ⟨rfl, rfl⟩

/-- 10:2 (Pym 99, 5908). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Jim, .Ba, .Alif],
    [.Alif, .Nun],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ra, .Jim, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Nun, .Dhal, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Dal, .Mim],
    [.Sad, .Dal, .Qaf],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Seen, .Alif, .Hha, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 99 ∧ verseTotal .Arabic v0_1 = 5908 := ⟨rfl, rfl⟩

/-- 10:3 (Pym 113, 10569). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya],
    [.Seen, .Ta, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Waw, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Ya, .Dal, .Ba, .Ra],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Mim, .Alif],
    [.Mim, .Nun],
    [.Shin, .Fa, .Ya, .Ain],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Dhal, .Nun, .Ha],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Waw, .Ha],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 113 ∧ verseTotal .Arabic v0_2 = 10569 := ⟨rfl, rfl⟩

/-- 10:4 (Pym 126, 7353). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ya, .Ba, .Dal, .Alif],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Tha, .Mim],
    [.Ya, .Ain, .Ya, .Dal, .Ha],
    [.Lam, .Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Shin, .Ra, .Alif, .Ba],
    [.Mim, .Nun],
    [.Hha, .Mim, .Ya, .Mim],
    [.Waw, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 126 ∧ verseTotal .Arabic v0_3 = 7353 := ⟨rfl, rfl⟩

/-- 10:5 (Pym 101, 6934). -/
def v0_4 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Dad, .Ya, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Nun, .Waw, .Ra, .Alif],
    [.Waw, .Qaf, .Dal, .Ra, .Ha],
    [.Mim, .Nun, .Alif, .Zay, .Lam],
    [.Lam, .Ta, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Ain, .Dal, .Dal],
    [.Alif, .Lam, .Seen, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Hha, .Seen, .Alif, .Ba],
    [.Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Ya, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 101 ∧ verseTotal .Arabic v0_4 = 6934 := ⟨rfl, rfl⟩

/-- 10:6 (Pym 62, 5341). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Kha, .Ta, .Lam, .Alif, .Fa],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 62 ∧ verseTotal .Arabic v0_5 = 5341 := ⟨rfl, rfl⟩

/-- 10:7 (Pym 71, 5205). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Lam, .Qaf, .Alif, .Alif, .Nun, .Alif],
    [.Waw, .Ra, .Dad, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Tta, .Mim, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ghain, .Alif, .Fa, .Lam, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 71 ∧ verseTotal .Arabic v0_6 = 5205 := ⟨rfl, rfl⟩

/-- 10:8 (Pym 30, 711). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 30 ∧ verseTotal .Arabic v0_7 = 711 := ⟨rfl, rfl⟩

/-- 10:9 (Pym 74, 4713). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Ya, .Ha, .Dal, .Ya, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ba, .Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 74 ∧ verseTotal .Arabic v0_8 = 4713 := ⟨rfl, rfl⟩

/-- 10:10 (Pym 66, 3131). -/
def v0_9 : VerseOf .Arabic := [
    [.Dal, .Ain, .Waw, .Alif, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Kaf],
    [.Alif, .Lam, .Lam, .Ha, .Mim],
    [.Waw, .Ta, .Hha, .Ya, .Ta, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Seen, .Lam, .Alif, .Mim],
    [.Waw, .Alif, .Kha, .Ra],
    [.Dal, .Ain, .Waw, .Alif, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 66 ∧ verseTotal .Arabic v0_9 = 3131 := ⟨rfl, rfl⟩

/-- 10:11 (Pym 86, 7171). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ya, .Ain, .Jim, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Lam, .Shin, .Ra],
    [.Alif, .Seen, .Ta, .Ain, .Jim, .Alif, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Kha, .Ya, .Ra],
    [.Lam, .Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Jim, .Lam, .Ha, .Mim],
    [.Fa, .Nun, .Dhal, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Lam, .Qaf, .Alif, .Alif, .Nun, .Alif],
    [.Fa, .Ya],
    [.Tta, .Ghain, .Ya, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Ain, .Mim, .Ha, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 86 ∧ verseTotal .Arabic v0_10 = 7171 := ⟨rfl, rfl⟩

/-- 10:12 (Pym 104, 7646). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Seen],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Lam, .Dad, .Ra],
    [.Dal, .Ain, .Alif, .Nun, .Alif],
    [.Lam, .Jim, .Nun, .Ba, .Ha],
    [.Alif, .Waw],
    [.Qaf, .Alif, .Ain, .Dal, .Alif],
    [.Alif, .Waw],
    [.Qaf, .Alif, .Ya, .Mim, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Kaf, .Shin, .Fa, .Nun, .Alif],
    [.Ain, .Nun, .Ha],
    [.Dad, .Ra, .Ha],
    [.Mim, .Ra],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Dal, .Ain, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Dad, .Ra],
    [.Mim, .Seen, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Zay, .Ya, .Nun],
    [.Lam, .Lam, .Mim, .Seen, .Ra, .Fa, .Ya, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 104 ∧ verseTotal .Arabic v0_11 = 7646 := ⟨rfl, rfl⟩

/-- 10:13 (Pym 87, 4910). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Lam, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Waw, .Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 87 ∧ verseTotal .Arabic v0_12 = 4910 := ⟨rfl, rfl⟩

/-- 10:14 (Pym 42, 4744). -/
def v0_13 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Kaf, .Mim],
    [.Kha, .Lam, .Alif, .Ya, .Fa],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Lam, .Nun, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 42 ∧ verseTotal .Arabic v0_13 = 4744 := ⟨rfl, rfl⟩

/-- 10:15 (Pym 138, 12071). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Lam, .Qaf, .Alif, .Alif, .Nun, .Alif],
    [.Alif, .Ya, .Ta],
    [.Ba, .Qaf, .Ra, .Alif, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Waw],
    [.Ba, .Dal, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Mim, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ya],
    [.Alif, .Nun],
    [.Alif, .Ba, .Dal, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ta, .Lam, .Qaf, .Alif, .Alif],
    [.Nun, .Fa, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ain, .Sad, .Ya, .Ta],
    [.Ra, .Ba, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 138 ∧ verseTotal .Arabic v0_14 = 12071 := ⟨rfl, rfl⟩

/-- 10:16 (Pym 65, 4468). -/
def v0_15 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ta, .Lam, .Waw, .Ta, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Lam, .Ba, .Tha, .Ta],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Ain, .Mim, .Ra, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 65 ∧ verseTotal .Arabic v0_15 = 4468 := ⟨rfl, rfl⟩

/-- 10:17 (Pym 54, 4594). -/
def v0_16 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Alif, .Waw],
    [.Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 54 ∧ verseTotal .Arabic v0_16 = 4594 := ⟨rfl, rfl⟩

/-- 10:18 (Pym 123, 6799). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Dad, .Ra, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain, .Ha, .Mim],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Shin, .Fa, .Ain, .Alif, .Waw, .Nun, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Ta, .Nun, .Ba, .Ya, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Waw, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 123 ∧ verseTotal .Arabic v0_17 = 6799 := ⟨rfl, rfl⟩

/-- 10:19 (Pym 71, 5051). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Lam, .Alif],
    [.Alif, .Mim, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Fa, .Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Seen, .Ba, .Qaf, .Ta],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Ya, .Mim, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 71 ∧ verseTotal .Arabic v0_18 = 5051 := ⟨rfl, rfl⟩

/-- 10:20 (Pym 68, 5841). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Fa, .Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun, .Ta, .Zah, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Ya],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Ta, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 68 ∧ verseTotal .Arabic v0_19 = 5841 := ⟨rfl, rfl⟩

/-- 10:21 (Pym 84, 7683). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Dhal, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dad, .Ra, .Alif, .Alif],
    [.Mim, .Seen, .Ta, .Ha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Kaf, .Ra],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Seen, .Ra, .Ain],
    [.Mim, .Kaf, .Ra, .Alif],
    [.Alif, .Nun],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ya, .Kaf, .Ta, .Ba, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ta, .Mim, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 84 ∧ verseTotal .Arabic v0_20 = 7683 := ⟨rfl, rfl⟩

/-- 10:22 (Pym 166, 10215). -/
def v0_21 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Seen, .Ya, .Ra, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Ba, .Hha, .Ra],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Waw, .Jim, .Ra, .Ya, .Nun],
    [.Ba, .Ha, .Mim],
    [.Ba, .Ra, .Ya, .Hha],
    [.Tta, .Ya, .Ba, .Ha],
    [.Waw, .Fa, .Ra, .Hha, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Alif],
    [.Ra, .Ya, .Hha],
    [.Ain, .Alif, .Sad, .Fa],
    [.Waw, .Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Jim],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Waw, .Zah, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Hha, .Ya, .Tta],
    [.Ba, .Ha, .Mim],
    [.Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Ya, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Lam, .Ya, .Nun],
    [.Alif, .Nun, .Jim, .Ya, .Ta, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ha, .Dhal, .Ha],
    [.Lam, .Nun, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Alif, .Kaf, .Ra, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 166 ∧ verseTotal .Arabic v0_21 = 10215 := ⟨rfl, rfl⟩

/-- 10:23 (Pym 113, 9302). -/
def v0_22 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Nun, .Jim, .Alif, .Ha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Ba, .Ghain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ba, .Ghain, .Ya, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim],
    [.Fa, .Nun, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 113 ∧ verseTotal .Arabic v0_22 = 9302 := ⟨rfl, rfl⟩

/-- 10:24 (Pym 198, 16646). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Kaf, .Mim, .Alif, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Alif, .Kha, .Ta, .Lam, .Tta],
    [.Ba, .Ha],
    [.Nun, .Ba, .Alif, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Mim, .Alif],
    [.Ya, .Alif, .Kaf, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Kha, .Dhal, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Zay, .Kha, .Ra, .Fa, .Ha, .Alif],
    [.Waw, .Alif, .Zay, .Ya, .Nun, .Ta],
    [.Waw, .Zah, .Nun],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Dal, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Alif],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Lam, .Ya, .Lam, .Alif],
    [.Alif, .Waw],
    [.Nun, .Ha, .Alif, .Ra, .Alif],
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Hha, .Sad, .Ya, .Dal, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Ghain, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Mim, .Seen],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 198 ∧ verseTotal .Arabic v0_23 = 16646 := ⟨rfl, rfl⟩

/-- 10:25 (Pym 45, 1998). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dal, .Ain, .Waw],
    [.Alif, .Lam, .Ya],
    [.Dal, .Alif, .Ra],
    [.Alif, .Lam, .Seen, .Lam, .Alif, .Mim],
    [.Waw, .Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 45 ∧ verseTotal .Arabic v0_24 = 1998 := ⟨rfl, rfl⟩

/-- 10:26 (Pym 72, 4117). -/
def v0_25 : VerseOf .Arabic := [
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Hha, .Seen, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Waw, .Zay, .Ya, .Alif, .Dal, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ra, .Ha, .Qaf],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Qaf, .Ta, .Ra],
    [.Waw, .Lam, .Alif],
    [.Dhal, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 72 ∧ verseTotal .Arabic v0_25 = 4117 := ⟨rfl, rfl⟩

/-- 10:27 (Pym 118, 8680). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Jim, .Zay, .Alif, .Alif],
    [.Seen, .Ya, .Ya, .Ha],
    [.Ba, .Mim, .Tha, .Lam, .Ha, .Alif],
    [.Waw, .Ta, .Ra, .Ha, .Qaf, .Ha, .Mim],
    [.Dhal, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ain, .Alif, .Sad, .Mim],
    [.Kaf, .Alif, .Nun, .Mim, .Alif],
    [.Alif, .Ghain, .Shin, .Ya, .Ta],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Qaf, .Tta, .Ain, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Mim, .Zah, .Lam, .Mim, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 118 ∧ verseTotal .Arabic v0_26 = 8680 := ⟨rfl, rfl⟩

/-- 10:28 (Pym 89, 6258). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Nun, .Hha, .Shin, .Ra, .Ha, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Tha, .Mim],
    [.Nun, .Qaf, .Waw, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Mim, .Kaf, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Waw, .Shin, .Ra, .Kaf, .Alif, .Waw, .Kaf, .Mim],
    [.Fa, .Zay, .Ya, .Lam, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Shin, .Ra, .Kaf, .Alif, .Waw, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Ya, .Alif, .Nun, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 89 ∧ verseTotal .Arabic v0_27 = 6258 := ⟨rfl, rfl⟩

/-- 10:29 (Pym 46, 2799). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Ain, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ta, .Kaf, .Mim],
    [.Lam, .Ghain, .Alif, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 46 ∧ verseTotal .Arabic v0_28 = 2799 := ⟨rfl, rfl⟩

/-- 10:30 (Pym 63, 3847). -/
def v0_29 : VerseOf .Arabic := [
    [.Ha, .Nun, .Alif, .Lam, .Kaf],
    [.Ta, .Ba, .Lam, .Waw],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Alif, .Seen, .Lam, .Fa, .Ta],
    [.Waw, .Ra, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Waw, .Lam, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Dad, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 63 ∧ verseTotal .Arabic v0_29 = 3847 := ⟨rfl, rfl⟩

/-- 10:31 (Pym 114, 7819). -/
def v0_30 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Ya, .Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Mim, .Nun],
    [.Ya, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra],
    [.Waw, .Mim, .Nun],
    [.Ya, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Hha, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ya, .Ta],
    [.Waw, .Ya, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Mim, .Ya, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Ya],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dal, .Ba, .Ra],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Fa, .Seen, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Lam],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 114 ∧ verseTotal .Arabic v0_30 = 7819 := ⟨rfl, rfl⟩

/-- 10:32 (Pym 48, 4265). -/
def v0_31 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Mim, .Alif, .Dhal, .Alif],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dad, .Lam, .Alif, .Lam],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ta, .Sad, .Ra, .Fa, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 48 ∧ verseTotal .Arabic v0_31 = 4265 := ⟨rfl, rfl⟩

/-- 10:33 (Pym 39, 3427). -/
def v0_32 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Hha, .Qaf, .Ta],
    [.Kaf, .Lam, .Mim, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Seen, .Qaf, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 39 ∧ verseTotal .Arabic v0_32 = 3427 := ⟨rfl, rfl⟩

/-- 10:34 (Pym 63, 4669). -/
def v0_33 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Lam],
    [.Mim, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ya, .Ba, .Dal, .Alif],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Tha, .Mim],
    [.Ya, .Ain, .Ya, .Dal, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Dal, .Alif],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Tha, .Mim],
    [.Ya, .Ain, .Ya, .Dal, .Ha],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ta, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 63 ∧ verseTotal .Arabic v0_33 = 4669 := ⟨rfl, rfl⟩

/-- 10:35 (Pym 97, 3668). -/
def v0_34 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ha, .Lam],
    [.Mim, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ha, .Dal, .Ya],
    [.Lam, .Lam, .Hha, .Qaf],
    [.Alif, .Fa, .Mim, .Nun],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Hha, .Qaf],
    [.Alif, .Nun],
    [.Ya, .Ta, .Ba, .Ain],
    [.Alif, .Mim, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ha, .Dal, .Ya],
    [.Fa, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Kaf, .Ya, .Fa],
    [.Ta, .Hha, .Kaf, .Mim, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 97 ∧ verseTotal .Arabic v0_34 = 3668 := ⟨rfl, rfl⟩

/-- 10:36 (Pym 60, 5517). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Ta, .Ba, .Ain],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Zah, .Nun, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Zah, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 60 ∧ verseTotal .Arabic v0_35 = 5517 := ⟨rfl, rfl⟩

/-- 10:37 (Pym 83, 5647). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Alif, .Nun],
    [.Ya, .Fa, .Ta, .Ra, .Ya],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ta, .Sad, .Dal, .Ya, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Ta, .Fa, .Sad, .Ya, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 83 ∧ verseTotal .Arabic v0_36 = 5647 := ⟨rfl, rfl⟩

/-- 10:38 (Pym 66, 4586). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Alif, .Ha],
    [.Qaf, .Lam],
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Seen, .Waw, .Ra, .Ha],
    [.Mim, .Tha, .Lam, .Ha],
    [.Waw, .Alif, .Dal, .Ain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Ta, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 66 ∧ verseTotal .Arabic v0_37 = 4586 := ⟨rfl, rfl⟩

/-- 10:39 (Pym 81, 7252). -/
def v0_38 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Hha, .Ya, .Tta, .Waw, .Alif],
    [.Ba, .Ain, .Lam, .Mim, .Ha],
    [.Waw, .Lam, .Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ha, .Mim],
    [.Ta, .Alif, .Waw, .Ya, .Lam, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 81 ∧ verseTotal .Arabic v0_38 = 7252 := ⟨rfl, rfl⟩

/-- 10:40 (Pym 45, 1365). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Ha],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Ha],
    [.Waw, .Ra, .Ba, .Kaf],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 45 ∧ verseTotal .Arabic v0_39 = 1365 := ⟨rfl, rfl⟩

/-- 10:41 (Pym 60, 3440). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Kaf],
    [.Fa, .Qaf, .Lam],
    [.Lam, .Ya],
    [.Ain, .Mim, .Lam, .Ya],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Ain, .Mim, .Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Ra, .Ya, .Ya, .Waw, .Nun],
    [.Mim, .Mim, .Alif],
    [.Alif, .Ain, .Mim, .Lam],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ba, .Ra, .Ya, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 60 ∧ verseTotal .Arabic v0_40 = 3440 := ⟨rfl, rfl⟩

/-- 10:42 (Pym 47, 2608). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Seen, .Ta, .Mim, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Fa, .Alif, .Nun, .Ta],
    [.Ta, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Sad, .Mim],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 47 ∧ verseTotal .Arabic v0_41 = 2608 := ⟨rfl, rfl⟩

/-- 10:43 (Pym 45, 3063). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Nun, .Zah, .Ra],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Fa, .Alif, .Nun, .Ta],
    [.Ta, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ain, .Mim, .Ya],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 45 ∧ verseTotal .Arabic v0_42 = 3063 := ⟨rfl, rfl⟩

/-- 10:44 (Pym 42, 3111). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 42 ∧ verseTotal .Arabic v0_43 = 3111 := ⟨rfl, rfl⟩

/-- 10:45 (Pym 87, 6102). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Hha, .Shin, .Ra, .Ha, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Lam, .Ba, .Tha, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Seen, .Alif, .Ain, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Ya, .Ta, .Ain, .Alif, .Ra, .Fa, .Waw, .Nun],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Qaf, .Dal],
    [.Kha, .Seen, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Lam, .Qaf, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Ha, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 87 ∧ verseTotal .Arabic v0_44 = 6102 := ⟨rfl, rfl⟩

/-- 10:46 (Pym 63, 4635). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Nun, .Ra, .Ya, .Nun, .Kaf],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Nun, .Ain, .Dal, .Ha, .Mim],
    [.Alif, .Waw],
    [.Nun, .Ta, .Waw, .Fa, .Ya, .Nun, .Kaf],
    [.Fa, .Alif, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Ra, .Jim, .Ain, .Ha, .Mim],
    [.Tha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ha, .Ya, .Dal],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 63 ∧ verseTotal .Arabic v0_45 = 4635 := ⟨rfl, rfl⟩

/-- 10:47 (Pym 49, 3893). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Ha, .Mim],
    [.Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 49 ∧ verseTotal .Arabic v0_46 = 3893 := ⟨rfl, rfl⟩

/-- 10:48 (Pym 30, 2291). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Ta, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Waw, .Ain, .Dal],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 30 ∧ verseTotal .Arabic v0_47 = 2291 := ⟨rfl, rfl⟩

/-- 10:49 (Pym 81, 5389). -/
def v0_48 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Alif, .Mim, .Lam, .Kaf],
    [.Lam, .Nun, .Fa, .Seen, .Ya],
    [.Dad, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Nun, .Fa, .Ain, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Alif, .Jim, .Lam],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Jim, .Lam, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Alif, .Kha, .Ra, .Waw, .Nun],
    [.Seen, .Alif, .Ain, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Qaf, .Dal, .Mim, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 81 ∧ verseTotal .Arabic v0_48 = 5389 := ⟨rfl, rfl⟩

/-- 10:50 (Pym 53, 4531). -/
def v0_49 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Alif, .Ta, .Alif, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Ha],
    [.Ba, .Ya, .Alif, .Ta, .Alif],
    [.Alif, .Waw],
    [.Nun, .Ha, .Alif, .Ra, .Alif],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Ya, .Seen, .Ta, .Ain, .Jim, .Lam],
    [.Mim, .Nun, .Ha],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 53 ∧ verseTotal .Arabic v0_49 = 4531 := ⟨rfl, rfl⟩

/-- 10:51 (Pym 39, 3726). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Tha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Waw, .Qaf, .Ain],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Nun],
    [.Waw, .Qaf, .Dal],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Ta, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 39 ∧ verseTotal .Arabic v0_50 = 3726 := ⟨rfl, rfl⟩

/-- 10:52 (Pym 52, 6352). -/
def v0_51 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Kha, .Lam, .Dal],
    [.Ha, .Lam],
    [.Ta, .Jim, .Zay, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 52 ∧ verseTotal .Arabic v0_51 = 6352 := ⟨rfl, rfl⟩

/-- 10:53 (Pym 43, 2007). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Ta, .Nun, .Ba, .Ya, .Waw, .Nun, .Kaf],
    [.Alif, .Hha, .Qaf],
    [.Ha, .Waw],
    [.Qaf, .Lam],
    [.Alif, .Ya],
    [.Waw, .Ra, .Ba, .Ya],
    [.Alif, .Nun, .Ha],
    [.Lam, .Hha, .Qaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Mim, .Ain, .Jim, .Zay, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 43 ∧ verseTotal .Arabic v0_52 = 2007 := ⟨rfl, rfl⟩

/-- 10:54 (Pym 84, 7649). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun],
    [.Lam, .Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Zah, .Lam, .Mim, .Ta],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Alif, .Fa, .Ta, .Dal, .Ta],
    [.Ba, .Ha],
    [.Waw, .Alif, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Dal, .Alif, .Mim, .Ha],
    [.Lam, .Mim, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 84 ∧ verseTotal .Arabic v0_53 = 7649 := ⟨rfl, rfl⟩

/-- 10:55 (Pym 58, 3302). -/
def v0_54 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 58 ∧ verseTotal .Arabic v0_54 = 3302 := ⟨rfl, rfl⟩

/-- 10:56 (Pym 22, 1296). -/
def v0_55 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ya, .Mim, .Ya, .Ta],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 22 ∧ verseTotal .Arabic v0_55 = 1296 := ⟨rfl, rfl⟩

/-- 10:57 (Pym 63, 3532). -/
def v0_56 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ta, .Kaf, .Mim],
    [.Mim, .Waw, .Ain, .Zah, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Shin, .Fa, .Alif, .Alif],
    [.Lam, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 63 ∧ verseTotal .Arabic v0_56 = 3532 := ⟨rfl, rfl⟩

/-- 10:58 (Pym 44, 4097). -/
def v0_57 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ba, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ba, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Fa, .Ba, .Dhal, .Lam, .Kaf],
    [.Fa, .Lam, .Ya, .Fa, .Ra, .Hha, .Waw, .Alif],
    [.Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Mim, .Mim, .Alif],
    [.Ya, .Jim, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 44 ∧ verseTotal .Arabic v0_57 = 4097 := ⟨rfl, rfl⟩

/-- 10:59 (Pym 73, 4898). -/
def v0_58 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ra, .Zay, .Qaf],
    [.Fa, .Jim, .Ain, .Lam, .Ta, .Mim],
    [.Mim, .Nun, .Ha],
    [.Hha, .Ra, .Alif, .Mim, .Alif],
    [.Waw, .Hha, .Lam, .Alif, .Lam, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Dhal, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 73 ∧ verseTotal .Arabic v0_58 = 4898 := ⟨rfl, rfl⟩

/-- 10:60 (Pym 76, 7210). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Zah, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Dhal, .Waw],
    [.Fa, .Dad, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 76 ∧ verseTotal .Arabic v0_59 = 7210 := ⟨rfl, rfl⟩

/-- 10:61 (Pym 141, 12578). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Fa, .Ya],
    [.Shin, .Alif, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ta, .Lam, .Waw],
    [.Mim, .Nun, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Alif, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Shin, .Ha, .Waw, .Dal, .Alif],
    [.Alif, .Dhal],
    [.Ta, .Fa, .Ya, .Dad, .Waw, .Nun],
    [.Fa, .Ya, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Zay, .Ba],
    [.Ain, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Mim, .Tha, .Qaf, .Alif, .Lam],
    [.Dhal, .Ra, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Lam, .Alif],
    [.Alif, .Sad, .Ghain, .Ra],
    [.Mim, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 141 ∧ verseTotal .Arabic v0_60 = 12578 := ⟨rfl, rfl⟩

/-- 10:62 (Pym 36, 1283). -/
def v0_61 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 36 ∧ verseTotal .Arabic v0_61 = 1283 := ⟨rfl, rfl⟩

/-- 10:63 (Pym 21, 1539). -/
def v0_62 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 21 ∧ verseTotal .Arabic v0_62 = 1539 := ⟨rfl, rfl⟩

/-- 10:64 (Pym 65, 4792). -/
def v0_63 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Shin, .Ra, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Lam, .Alif],
    [.Ta, .Ba, .Dal, .Ya, .Lam],
    [.Lam, .Kaf, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 65 ∧ verseTotal .Arabic v0_63 = 4792 := ⟨rfl, rfl⟩

/-- 10:65 (Pym 42, 1069). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Zay, .Nun, .Kaf],
    [.Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Ain, .Zay, .Ha],
    [.Lam, .Lam, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 42 ∧ verseTotal .Arabic v0_64 = 1069 := ⟨rfl, rfl⟩

/-- 10:66 (Pym 90, 6975). -/
def v0_65 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Zah, .Nun],
    [.Waw, .Alif, .Nun],
    [.Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ya, .Kha, .Ra, .Sad, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 90 ∧ verseTotal .Arabic v0_65 = 6975 := ⟨rfl, rfl⟩

/-- 10:67 (Pym 61, 4079). -/
def v0_66 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Lam, .Ta, .Seen, .Kaf, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Ba, .Sad, .Ra, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 61 ∧ verseTotal .Arabic v0_66 = 4079 := ⟨rfl, rfl⟩

/-- 10:68 (Pym 96, 7668). -/
def v0_67 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Dal, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Nun, .Ya],
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun],
    [.Ain, .Nun, .Dal, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 96 ∧ verseTotal .Arabic v0_67 = 7668 := ⟨rfl, rfl⟩

/-- 10:69 (Pym 35, 2862). -/
def v0_68 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kaf, .Dhal, .Ba],
    [.Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 35 ∧ verseTotal .Arabic v0_68 = 2862 := ⟨rfl, rfl⟩

/-- 10:70 (Pym 59, 4772). -/
def v0_69 : VerseOf .Arabic := [
    [.Mim, .Ta, .Alif, .Ain],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Mim, .Ra, .Jim, .Ain, .Ha, .Mim],
    [.Tha, .Mim],
    [.Nun, .Dhal, .Ya, .Qaf, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Shin, .Dal, .Ya, .Dal],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 59 ∧ verseTotal .Arabic v0_69 = 4772 := ⟨rfl, rfl⟩

/-- 10:71 (Pym 136, 11911). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Nun, .Ba, .Alif],
    [.Nun, .Waw, .Hha],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Kaf, .Ba, .Ra],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Qaf, .Alif, .Mim, .Ya],
    [.Waw, .Ta, .Dhal, .Kaf, .Ya, .Ra, .Ya],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Ta],
    [.Fa, .Alif, .Jim, .Mim, .Ain, .Waw, .Alif],
    [.Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Waw, .Shin, .Ra, .Kaf, .Alif, .Alif, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Nun],
    [.Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ghain, .Mim, .Ha],
    [.Tha, .Mim],
    [.Alif, .Qaf, .Dad, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 136 ∧ verseTotal .Arabic v0_70 = 11911 := ⟨rfl, rfl⟩

/-- 10:72 (Pym 60, 3582). -/
def v0_71 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Ya, .Ta, .Mim],
    [.Fa, .Mim, .Alif],
    [.Seen, .Alif, .Lam, .Ta, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Jim, .Ra],
    [.Alif, .Nun],
    [.Alif, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Mim, .Ra, .Ta],
    [.Alif, .Nun],
    [.Alif, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 60 ∧ verseTotal .Arabic v0_71 = 3582 := ⟨rfl, rfl⟩

/-- 10:73 (Pym 87, 8414). -/
def v0_72 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha],
    [.Fa, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Mim, .Nun],
    [.Mim, .Ain, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Kha, .Lam, .Alif, .Ya, .Fa],
    [.Waw, .Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 87 ∧ verseTotal .Arabic v0_72 = 8414 := ⟨rfl, rfl⟩

/-- 10:74 (Pym 93, 5586). -/
def v0_73 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ba, .Ain, .Tha, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Ra, .Seen, .Lam, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha, .Mim],
    [.Fa, .Jim, .Alif, .Alif, .Waw, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Tta, .Ba, .Ain],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Mim, .Ain, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 93 ∧ verseTotal .Arabic v0_73 = 5586 := ⟨rfl, rfl⟩

/-- 10:75 (Pym 69, 4105). -/
def v0_74 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ba, .Ain, .Tha, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ha, .Alif, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Lam, .Ya, .Ha],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 69 ∧ verseTotal .Arabic v0_74 = 4105 := ⟨rfl, rfl⟩

/-- 10:76 (Pym 38, 1900). -/
def v0_75 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Seen, .Hha, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 38 ∧ verseTotal .Arabic v0_75 = 1900 := ⟨rfl, rfl⟩

/-- 10:77 (Pym 48, 2640). -/
def v0_76 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Ta, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Lam, .Hha, .Qaf],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Seen, .Hha, .Ra],
    [.Ha, .Dhal, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Seen, .Alif, .Hha, .Ra, .Waw, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 48 ∧ verseTotal .Arabic v0_76 = 2640 := ⟨rfl, rfl⟩

/-- 10:78 (Pym 77, 4344). -/
def v0_77 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Jim, .Ya, .Ta, .Nun, .Alif],
    [.Lam, .Ta, .Lam, .Fa, .Ta, .Nun, .Alif],
    [.Ain, .Mim, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Waw, .Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Kaf, .Mim, .Alif],
    [.Alif, .Lam, .Kaf, .Ba, .Ra, .Ya, .Alif, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Lam, .Kaf, .Mim, .Alif],
    [.Ba, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 77 ∧ verseTotal .Arabic v0_77 = 4344 := ⟨rfl, rfl⟩

/-- 10:79 (Pym 26, 1491). -/
def v0_78 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Ya, .Ta, .Waw, .Nun, .Ya],
    [.Ba, .Kaf, .Lam],
    [.Seen, .Alif, .Hha, .Ra],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 26 ∧ verseTotal .Arabic v0_78 = 1491 := ⟨rfl, rfl⟩

/-- 10:80 (Pym 39, 1678). -/
def v0_79 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif],
    [.Alif, .Lam, .Seen, .Hha, .Ra, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Lam, .Qaf, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 39 ∧ verseTotal .Arabic v0_79 = 1678 := ⟨rfl, rfl⟩

/-- 10:81 (Pym 64, 2270). -/
def v0_80 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Mim, .Alif],
    [.Jim, .Ya, .Ta, .Mim],
    [.Ba, .Ha],
    [.Alif, .Lam, .Seen, .Hha, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ya, .Ba, .Tta, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Sad, .Lam, .Hha],
    [.Ain, .Mim, .Lam],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 64 ∧ verseTotal .Arabic v0_80 = 2270 := ⟨rfl, rfl⟩

/-- 10:82 (Pym 33, 1464). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Ya, .Hha, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ba, .Kaf, .Lam, .Mim, .Alif, .Ta, .Ha],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 33 ∧ verseTotal .Arabic v0_81 = 1464 := ⟨rfl, rfl⟩

/-- 10:83 (Pym 85, 5974). -/
def v0_82 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Alif, .Mim, .Nun],
    [.Lam, .Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Alif],
    [.Dhal, .Ra, .Ya, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kha, .Waw, .Fa],
    [.Mim, .Nun],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Fa, .Ta, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Lam, .Ain, .Alif, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Ra, .Fa, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 85 ∧ verseTotal .Arabic v0_82 = 5974 := ⟨rfl, rfl⟩

/-- 10:84 (Pym 52, 3019). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ain, .Lam, .Ya, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 52 ∧ verseTotal .Arabic v0_83 = 3019 := ⟨rfl, rfl⟩

/-- 10:85 (Pym 48, 3542). -/
def v0_84 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ta, .Nun, .Ha],
    [.Lam, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 48 ∧ verseTotal .Arabic v0_84 = 3542 := ⟨rfl, rfl⟩

/-- 10:86 (Pym 26, 1439). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Nun, .Jim, .Nun, .Alif],
    [.Ba, .Ra, .Hha, .Mim, .Ta, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 26 ∧ verseTotal .Arabic v0_85 = 1439 := ⟨rfl, rfl⟩

/-- 10:87 (Pym 83, 4097). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Alif, .Kha, .Ya, .Ha],
    [.Alif, .Nun],
    [.Ta, .Ba, .Waw, .Alif],
    [.Lam, .Qaf, .Waw, .Mim, .Kaf, .Mim, .Alif],
    [.Ba, .Mim, .Sad, .Ra],
    [.Ba, .Ya, .Waw, .Ta, .Alif],
    [.Waw, .Alif, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Ba, .Ya, .Waw, .Ta, .Kaf, .Mim],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 83 ∧ verseTotal .Arabic v0_86 = 4097 := ⟨rfl, rfl⟩

/-- 10:88 (Pym 131, 6625). -/
def v0_87 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Ta, .Ya, .Ta],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Lam, .Alif, .Ha],
    [.Zay, .Ya, .Nun, .Ha],
    [.Waw, .Alif, .Mim, .Waw, .Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Ya, .Dad, .Lam, .Waw, .Alif],
    [.Ain, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Kaf],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Tta, .Mim, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Shin, .Dal, .Dal],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 131 ∧ verseTotal .Arabic v0_87 = 6625 := ⟨rfl, rfl⟩

/-- 10:89 (Pym 51, 3974). -/
def v0_88 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Qaf, .Dal],
    [.Alif, .Jim, .Ya, .Ba, .Ta],
    [.Dal, .Ain, .Waw, .Ta, .Kaf, .Mim, .Alif],
    [.Fa, .Alif, .Seen, .Ta, .Qaf, .Ya, .Mim, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Alif, .Nun],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 51 ∧ verseTotal .Arabic v0_88 = 3974 := ⟨rfl, rfl⟩

/-- 10:90 (Pym 118, 8345). -/
def v0_89 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Waw, .Zay, .Nun, .Alif],
    [.Ba, .Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Fa, .Alif, .Ta, .Ba, .Ain, .Ha, .Mim],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Jim, .Nun, .Waw, .Dal, .Ha],
    [.Ba, .Ghain, .Ya, .Alif],
    [.Waw, .Ain, .Dal, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Dal, .Ra, .Kaf, .Ha],
    [.Alif, .Lam, .Ghain, .Ra, .Qaf],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Mim, .Nun, .Ta],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Mim, .Nun, .Ta],
    [.Ba, .Ha],
    [.Ba, .Nun, .Waw],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Waw, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 118 ∧ verseTotal .Arabic v0_89 = 8345 := ⟨rfl, rfl⟩

/-- 10:91 (Pym 28, 1735). -/
def v0_90 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif, .Nun],
    [.Waw, .Qaf, .Dal],
    [.Ain, .Sad, .Ya, .Ta],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 28 ∧ verseTotal .Arabic v0_90 = 1735 := ⟨rfl, rfl⟩

/-- 10:92 (Pym 61, 4550). -/
def v0_91 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Nun, .Nun, .Jim, .Ya, .Kaf],
    [.Ba, .Ba, .Dal, .Nun, .Kaf],
    [.Lam, .Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Mim, .Nun],
    [.Kha, .Lam, .Fa, .Kaf],
    [.Alif, .Ya, .Ha],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Lam, .Ghain, .Alif, .Fa, .Lam, .Waw, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 61 ∧ verseTotal .Arabic v0_91 = 4550 := ⟨rfl, rfl⟩

/-- 10:93 (Pym 109, 6670). -/
def v0_92 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ba, .Waw, .Alif, .Nun, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Mim, .Ba, .Waw, .Alif],
    [.Sad, .Dal, .Qaf],
    [.Waw, .Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Fa, .Mim, .Alif],
    [.Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Ya, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 109 ∧ verseTotal .Arabic v0_92 = 6670 := ⟨rfl, rfl⟩

/-- 10:94 (Pym 85, 5426). -/
def v0_93 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Fa, .Alif, .Seen, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Ra, .Alif, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Mim, .Ta, .Ra, .Ya, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 85 ∧ verseTotal .Arabic v0_93 = 5426 := ⟨rfl, rfl⟩

/-- 10:95 (Pym 44, 4251). -/
def v0_94 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 44 ∧ verseTotal .Arabic v0_94 = 4251 := ⟨rfl, rfl⟩

/-- 10:96 (Pym 30, 2410). -/
def v0_95 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Hha, .Qaf, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Kaf, .Lam, .Mim, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 30 ∧ verseTotal .Arabic v0_95 = 2410 := ⟨rfl, rfl⟩

/-- 10:97 (Pym 33, 2109). -/
def v0_96 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Kaf, .Lam],
    [.Alif, .Ya, .Ha],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 33 ∧ verseTotal .Arabic v0_96 = 2109 := ⟨rfl, rfl⟩

/-- 10:98 (Pym 94, 5290). -/
def v0_97 : VerseOf .Arabic := [
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Mim, .Nun, .Ta],
    [.Fa, .Nun, .Fa, .Ain, .Ha, .Alif],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Nun, .Seen],
    [.Lam, .Mim, .Alif],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Shin, .Fa, .Nun, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Kha, .Zay, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Mim, .Ta, .Ain, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 94 ∧ verseTotal .Arabic v0_97 = 5290 := ⟨rfl, rfl⟩

/-- 10:99 (Pym 60, 4124). -/
def v0_98 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Alif, .Mim, .Nun],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Lam, .Ha, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Alif, .Fa, .Alif, .Nun, .Ta],
    [.Ta, .Kaf, .Ra, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Hha, .Ta, .Ya],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 60 ∧ verseTotal .Arabic v0_98 = 4124 := ⟨rfl, rfl⟩

/-- 10:100 (Pym 53, 3347). -/
def v0_99 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Nun, .Fa, .Seen],
    [.Alif, .Nun],
    [.Ta, .Waw, .Mim, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Ra, .Jim, .Seen],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 53 ∧ verseTotal .Arabic v0_99 = 3347 := ⟨rfl, rfl⟩

/-- 10:101 (Pym 60, 7093). -/
def v0_100 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ghain, .Nun, .Ya],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Nun, .Dhal, .Ra],
    [.Ain, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 60 ∧ verseTotal .Arabic v0_100 = 7093 := ⟨rfl, rfl⟩

/-- 10:102 (Pym 64, 7850). -/
def v0_101 : VerseOf .Arabic := [
    [.Fa, .Ha, .Lam],
    [.Ya, .Nun, .Ta, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Tha, .Lam],
    [.Alif, .Ya, .Alif, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Fa, .Alif, .Nun, .Ta, .Zah, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Ya],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Ta, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 64 ∧ verseTotal .Arabic v0_101 = 7850 := ⟨rfl, rfl⟩

/-- 10:103 (Pym 45, 3259). -/
def v0_102 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Nun, .Nun, .Jim, .Ya],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Hha, .Qaf, .Alif],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Nun, .Nun, .Jim],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 45 ∧ verseTotal .Arabic v0_102 = 3259 := ⟨rfl, rfl⟩

/-- 10:104 (Pym 100, 5801). -/
def v0_103 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Nun],
    [.Dal, .Ya, .Nun, .Ya],
    [.Fa, .Lam, .Alif],
    [.Alif, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ta, .Waw, .Fa, .Alif, .Kaf, .Mim],
    [.Waw, .Alif, .Mim, .Ra, .Ta],
    [.Alif, .Nun],
    [.Alif, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 100 ∧ verseTotal .Arabic v0_103 = 5801 := ⟨rfl, rfl⟩

/-- 10:105 (Pym 38, 1809). -/
def v0_104 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Qaf, .Mim],
    [.Waw, .Jim, .Ha, .Kaf],
    [.Lam, .Lam, .Dal, .Ya, .Nun],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 38 ∧ verseTotal .Arabic v0_104 = 1809 := ⟨rfl, rfl⟩

/-- 10:106 (Pym 55, 4812). -/
def v0_105 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Dal, .Ain],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ya, .Dad, .Ra, .Kaf],
    [.Fa, .Alif, .Nun],
    [.Fa, .Ain, .Lam, .Ta],
    [.Fa, .Alif, .Nun, .Kaf],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 55 ∧ verseTotal .Arabic v0_105 = 4812 := ⟨rfl, rfl⟩

/-- 10:107 (Pym 85, 6585). -/
def v0_106 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Mim, .Seen, .Seen, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Dad, .Ra],
    [.Fa, .Lam, .Alif],
    [.Kaf, .Alif, .Shin, .Fa],
    [.Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Waw, .Alif, .Nun],
    [.Ya, .Ra, .Dal, .Kaf],
    [.Ba, .Kha, .Ya, .Ra],
    [.Fa, .Lam, .Alif],
    [.Ra, .Alif, .Dal],
    [.Lam, .Fa, .Dad, .Lam, .Ha],
    [.Ya, .Sad, .Ya, .Ba],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 85 ∧ verseTotal .Arabic v0_106 = 6585 := ⟨rfl, rfl⟩

/-- 10:108 (Pym 87, 4767). -/
def v0_107 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Mim, .Nun],
    [.Alif, .Ha, .Ta, .Dal, .Ya],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ha, .Ta, .Dal, .Ya],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Dad, .Lam],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Dad, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ba, .Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 87 ∧ verseTotal .Arabic v0_107 = 4767 := ⟨rfl, rfl⟩

/-- 10:109 (Pym 45, 2463). -/
def v0_108 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ba, .Ain],
    [.Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Alif, .Sad, .Ba, .Ra],
    [.Hha, .Ta, .Ya],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Alif, .Kaf, .Mim, .Ya, .Nun]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 45 ∧ verseTotal .Arabic v0_108 = 2463 := ⟨rfl, rfl⟩
