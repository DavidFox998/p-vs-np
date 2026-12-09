/-!
# The Tapestry — Quran 042, part 1 of 1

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


/-- 42:1 (Pym 21, 834). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Hha, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 21 ∧ verseTotal .Arabic v0_0 = 834 := ⟨rfl, rfl⟩

/-- 42:2 (Pym 3, 230). -/
def v0_1 : VerseOf .Arabic := [
    [.Ain, .Seen, .Qaf]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 3 ∧ verseTotal .Arabic v0_1 = 230 := ⟨rfl, rfl⟩

/-- 42:3 (Pym 43, 2245). -/
def v0_2 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 43 ∧ verseTotal .Arabic v0_2 = 2245 := ⟨rfl, rfl⟩

/-- 42:4 (Pym 38, 3083). -/
def v0_3 : VerseOf .Arabic := [
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 38 ∧ verseTotal .Arabic v0_3 = 3083 := ⟨rfl, rfl⟩

/-- 42:5 (Pym 90, 7444). -/
def v0_4 : VerseOf .Arabic := [
    [.Ta, .Kaf, .Alif, .Dal],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Ya, .Ta, .Fa, .Tta, .Ra, .Nun],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ya, .Seen, .Ba, .Hha, .Waw, .Nun],
    [.Ba, .Hha, .Mim, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Ya, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Nun],
    [.Lam, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 90 ∧ verseTotal .Arabic v0_4 = 7444 := ⟨rfl, rfl⟩

/-- 42:6 (Pym 53, 4649). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Fa, .Ya, .Zah],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 53 ∧ verseTotal .Arabic v0_5 = 4649 := ⟨rfl, rfl⟩

/-- 42:7 (Pym 90, 6776). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Ain, .Ra, .Ba, .Ya, .Alif],
    [.Lam, .Ta, .Nun, .Dhal, .Ra],
    [.Alif, .Mim],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Waw, .Mim, .Nun],
    [.Hha, .Waw, .Lam, .Ha, .Alif],
    [.Waw, .Ta, .Nun, .Dhal, .Ra],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Jim, .Mim, .Ain],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Fa, .Ra, .Ya, .Qaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Ain, .Ya, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 90 ∧ verseTotal .Arabic v0_6 = 6776 := ⟨rfl, rfl⟩

/-- 42:8 (Pym 71, 4256). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Jim, .Ain, .Lam, .Ha, .Mim],
    [.Alif, .Mim, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ya, .Dal, .Kha, .Lam],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 71 ∧ verseTotal .Arabic v0_7 = 4256 := ⟨rfl, rfl⟩

/-- 42:9 (Pym 60, 3531). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Fa, .Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Waw, .Lam, .Ya],
    [.Waw, .Ha, .Waw],
    [.Ya, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 60 ∧ verseTotal .Arabic v0_8 = 3531 := ⟨rfl, rfl⟩

/-- 42:10 (Pym 59, 4508). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Kha, .Ta, .Lam, .Fa, .Ta, .Mim],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Hha, .Kaf, .Mim, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ta, .Waw, .Kaf, .Lam, .Ta],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Alif, .Nun, .Ya, .Ba]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 59 ∧ verseTotal .Arabic v0_9 = 4508 := ⟨rfl, rfl⟩

/-- 42:11 (Pym 89, 5366). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Alif, .Tta, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Ya, .Dhal, .Ra, .Waw, .Kaf, .Mim],
    [.Fa, .Ya, .Ha],
    [.Lam, .Ya, .Seen],
    [.Kaf, .Mim, .Tha, .Lam, .Ha],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 89 ∧ verseTotal .Arabic v0_10 = 5366 := ⟨rfl, rfl⟩

/-- 42:12 (Pym 56, 3537). -/
def v0_11 : VerseOf .Arabic := [
    [.Lam, .Ha],
    [.Mim, .Qaf, .Alif, .Lam, .Ya, .Dal],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Ba, .Seen, .Tta],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Qaf, .Dal, .Ra],
    [.Alif, .Nun, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 56 ∧ verseTotal .Arabic v0_11 = 3537 := ⟨rfl, rfl⟩

/-- 42:13 (Pym 152, 7096). -/
def v0_12 : VerseOf .Arabic := [
    [.Shin, .Ra, .Ain],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Mim, .Alif],
    [.Waw, .Sad, .Ya],
    [.Ba, .Ha],
    [.Nun, .Waw, .Hha, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Waw, .Sad, .Ya, .Nun, .Alif],
    [.Ba, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ain, .Ya, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Fa, .Ra, .Qaf, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Kaf, .Ba, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Ta, .Ba, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ya, .Nun, .Ya, .Ba]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 152 ∧ verseTotal .Arabic v0_12 = 7096 := ⟨rfl, rfl⟩

/-- 42:14 (Pym 114, 7742). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ta, .Fa, .Ra, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Ba, .Ghain, .Ya, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Seen, .Ba, .Qaf, .Ta],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Lam, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ra, .Tha, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Lam, .Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Nun, .Ha],
    [.Mim, .Ra, .Ya, .Ba]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 114 ∧ verseTotal .Arabic v0_13 = 7742 := ⟨rfl, rfl⟩

/-- 42:15 (Pym 149, 7705). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Lam, .Dhal, .Lam, .Kaf],
    [.Fa, .Alif, .Dal, .Ain],
    [.Waw, .Alif, .Seen, .Ta, .Qaf, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ta],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Qaf, .Lam],
    [.Alif, .Mim, .Nun, .Ta],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Mim, .Ra, .Ta],
    [.Lam, .Alif, .Ain, .Dal, .Lam],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Lam, .Nun, .Alif],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Nun, .Alif],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Hha, .Jim, .Ha],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Jim, .Mim, .Ain],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 149 ∧ verseTotal .Arabic v0_14 = 7705 := ⟨rfl, rfl⟩

/-- 42:16 (Pym 71, 6529). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Hha, .Alif, .Jim, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Alif, .Seen, .Ta, .Jim, .Ya, .Ba],
    [.Lam, .Ha],
    [.Hha, .Jim, .Ta, .Ha, .Mim],
    [.Dal, .Alif, .Hha, .Dad, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ghain, .Dad, .Ba],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 71 ∧ verseTotal .Arabic v0_15 = 6529 := ⟨rfl, rfl⟩

/-- 42:17 (Pym 52, 2535). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Lam, .Mim, .Ya, .Zay, .Alif, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ya, .Dal, .Ra, .Ya, .Kaf],
    [.Lam, .Ain, .Lam],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Qaf, .Ra, .Ya, .Ba]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 52 ∧ verseTotal .Arabic v0_16 = 2535 := ⟨rfl, rfl⟩

/-- 42:18 (Pym 96, 6053). -/
def v0_17 : VerseOf .Arabic := [
    [.Ya, .Seen, .Ta, .Ain, .Jim, .Lam],
    [.Ba, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Shin, .Fa, .Qaf, .Waw, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun, .Ha, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Mim, .Alif, .Ra, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Lam, .Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 96 ∧ verseTotal .Arabic v0_17 = 6053 := ⟨rfl, rfl⟩

/-- 42:19 (Pym 38, 1287). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Tta, .Ya, .Fa],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Ya, .Ra, .Zay, .Qaf],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Qaf, .Waw, .Ya],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 38 ∧ verseTotal .Arabic v0_18 = 1287 := ⟨rfl, rfl⟩

/-- 42:20 (Pym 75, 5832). -/
def v0_19 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal],
    [.Hha, .Ra, .Tha],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Nun, .Zay, .Dal],
    [.Lam, .Ha],
    [.Fa, .Ya],
    [.Hha, .Ra, .Tha, .Ha],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal],
    [.Hha, .Ra, .Tha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Nun, .Waw, .Ta, .Ha],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Mim, .Nun],
    [.Nun, .Sad, .Ya, .Ba]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 75 ∧ verseTotal .Arabic v0_19 = 5832 := ⟨rfl, rfl⟩

/-- 42:21 (Pym 84, 5914). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Shin, .Ra, .Ain, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ya, .Alif, .Dhal, .Nun],
    [.Ba, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Fa, .Sad, .Lam],
    [.Lam, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 84 ∧ verseTotal .Arabic v0_20 = 5914 := ⟨rfl, rfl⟩

/-- 42:22 (Pym 107, 9074). -/
def v0_21 : VerseOf .Arabic := [
    [.Ta, .Ra, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Mim, .Shin, .Fa, .Qaf, .Ya, .Nun],
    [.Mim, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Ha, .Waw],
    [.Waw, .Alif, .Qaf, .Ain],
    [.Ba, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Fa, .Ya],
    [.Ra, .Waw, .Dad, .Alif, .Ta],
    [.Alif, .Lam, .Jim, .Nun, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif, .Waw, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 107 ∧ verseTotal .Arabic v0_21 = 9074 := ⟨rfl, rfl⟩

/-- 42:23 (Pym 118, 8187). -/
def v0_22 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Alif, .Seen, .Alif, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Jim, .Ra, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Dal, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Mim, .Nun],
    [.Ya, .Qaf, .Ta, .Ra, .Fa],
    [.Hha, .Seen, .Nun, .Ha],
    [.Nun, .Zay, .Dal],
    [.Lam, .Ha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Shin, .Kaf, .Waw, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 118 ∧ verseTotal .Arabic v0_22 = 8187 := ⟨rfl, rfl⟩

/-- 42:24 (Pym 91, 6257). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Fa, .Alif, .Nun],
    [.Ya, .Shin, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Kha, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Ba, .Kaf],
    [.Waw, .Ya, .Mim, .Hha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Ya, .Hha, .Qaf],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ba, .Kaf, .Lam, .Mim, .Alif, .Ta, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 91 ∧ verseTotal .Arabic v0_23 = 6257 := ⟨rfl, rfl⟩

/-- 42:25 (Pym 51, 3183). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Qaf, .Ba, .Lam],
    [.Alif, .Lam, .Ta, .Waw, .Ba, .Ha],
    [.Ain, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Ya, .Ain, .Fa, .Waw],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 51 ∧ verseTotal .Arabic v0_24 = 3183 := ⟨rfl, rfl⟩

/-- 42:26 (Pym 64, 4741). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Ta, .Jim, .Ya, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Waw, .Ya, .Zay, .Ya, .Dal, .Ha, .Mim],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 64 ∧ verseTotal .Arabic v0_25 = 4741 := ⟨rfl, rfl⟩

/-- 42:27 (Pym 68, 4906). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Ba, .Seen, .Tta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Lam, .Ba, .Ghain, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ya, .Nun, .Zay, .Lam],
    [.Ba, .Qaf, .Dal, .Ra],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 68 ∧ verseTotal .Arabic v0_26 = 4906 := ⟨rfl, rfl⟩

/-- 42:28 (Pym 52, 4175). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ghain, .Ya, .Tha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Qaf, .Nun, .Tta, .Waw, .Alif],
    [.Waw, .Ya, .Nun, .Shin, .Ra],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 52 ∧ verseTotal .Arabic v0_27 = 4175 := ⟨rfl, rfl⟩

/-- 42:29 (Pym 63, 5220). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Tha],
    [.Fa, .Ya, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ba, .Ha],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Jim, .Mim, .Ain, .Ha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 63 ∧ verseTotal .Arabic v0_28 = 5220 := ⟨rfl, rfl⟩

/-- 42:30 (Pym 41, 2150). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Mim, .Sad, .Ya, .Ba, .Ha],
    [.Fa, .Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Waw, .Ya, .Ain, .Fa, .Waw],
    [.Ain, .Nun],
    [.Kaf, .Tha, .Ya, .Ra]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 41 ∧ verseTotal .Arabic v0_29 = 2150 := ⟨rfl, rfl⟩

/-- 42:31 (Pym 48, 2718). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Mim, .Ain, .Jim, .Zay, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 48 ∧ verseTotal .Arabic v0_30 = 2718 := ⟨rfl, rfl⟩

/-- 42:32 (Pym 29, 1278). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Lam, .Jim, .Waw, .Alif, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Kaf, .Alif, .Lam, .Alif, .Ain, .Lam, .Alif, .Mim]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 29 ∧ verseTotal .Arabic v0_31 = 1278 := ⟨rfl, rfl⟩

/-- 42:33 (Pym 55, 5534). -/
def v0_32 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif],
    [.Ya, .Seen, .Kaf, .Nun],
    [.Alif, .Lam, .Ra, .Ya, .Hha],
    [.Fa, .Ya, .Zah, .Lam, .Lam, .Nun],
    [.Ra, .Waw, .Alif, .Kaf, .Dal],
    [.Ain, .Lam, .Ya],
    [.Zah, .Ha, .Ra, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Kaf, .Lam],
    [.Sad, .Ba, .Alif, .Ra],
    [.Shin, .Kaf, .Waw, .Ra]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 55 ∧ verseTotal .Arabic v0_32 = 5534 := ⟨rfl, rfl⟩

/-- 42:34 (Pym 26, 1328). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ya, .Waw, .Ba, .Qaf, .Ha, .Nun],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Ya, .Ain, .Fa],
    [.Ain, .Nun],
    [.Kaf, .Tha, .Ya, .Ra]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 26 ∧ verseTotal .Arabic v0_33 = 1328 := ⟨rfl, rfl⟩

/-- 42:35 (Pym 36, 1958). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Jim, .Alif, .Dal, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Mim, .Hha, .Ya, .Sad]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 36 ∧ verseTotal .Arabic v0_34 = 1958 := ⟨rfl, rfl⟩

/-- 42:36 (Pym 74, 5090). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya, .Ta, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Waw, .Alif, .Ba, .Qaf, .Ya],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ta, .Waw, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 74 ∧ verseTotal .Arabic v0_35 = 5090 := ⟨rfl, rfl⟩

/-- 42:37 (Pym 50, 6504). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Jim, .Ta, .Nun, .Ba, .Waw, .Nun],
    [.Kaf, .Ba, .Alif, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Alif, .Lam, .Fa, .Waw, .Alif, .Hha, .Shin],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Ghain, .Dad, .Ba, .Waw, .Alif],
    [.Ha, .Mim],
    [.Ya, .Ghain, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 50 ∧ verseTotal .Arabic v0_36 = 6504 := ⟨rfl, rfl⟩

/-- 42:38 (Pym 64, 3561). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Jim, .Alif, .Ba, .Waw, .Alif],
    [.Lam, .Ra, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Mim, .Ra, .Ha, .Mim],
    [.Shin, .Waw, .Ra, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 64 ∧ verseTotal .Arabic v0_37 = 3561 := ⟨rfl, rfl⟩

/-- 42:39 (Pym 29, 3532). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Ghain, .Ya],
    [.Ha, .Mim],
    [.Ya, .Nun, .Ta, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 29 ∧ verseTotal .Arabic v0_38 = 3532 := ⟨rfl, rfl⟩

/-- 42:40 (Pym 57, 2854). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Jim, .Zay, .Alif, .Alif],
    [.Seen, .Ya, .Ya, .Ha],
    [.Seen, .Ya, .Ya, .Ha],
    [.Mim, .Tha, .Lam, .Ha, .Alif],
    [.Fa, .Mim, .Nun],
    [.Ain, .Fa, .Alif],
    [.Waw, .Alif, .Sad, .Lam, .Hha],
    [.Fa, .Alif, .Jim, .Ra, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 57 ∧ verseTotal .Arabic v0_39 = 2854 := ⟨rfl, rfl⟩

/-- 42:41 (Pym 35, 2453). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Nun],
    [.Alif, .Nun, .Ta, .Sad, .Ra],
    [.Ba, .Ain, .Dal],
    [.Zah, .Lam, .Mim, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 35 ∧ verseTotal .Arabic v0_40 = 2453 := ⟨rfl, rfl⟩

/-- 42:42 (Pym 66, 6847). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ya, .Ba, .Ghain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 66 ∧ verseTotal .Arabic v0_41 = 6847 := ⟨rfl, rfl⟩

/-- 42:43 (Pym 28, 3020). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Nun],
    [.Sad, .Ba, .Ra],
    [.Waw, .Ghain, .Fa, .Ra],
    [.Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Ain, .Zay, .Mim],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 28 ∧ verseTotal .Arabic v0_42 = 3020 := ⟨rfl, rfl⟩

/-- 42:44 (Pym 72, 4970). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Waw, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Waw, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Lam, .Mim, .Alif],
    [.Ra, .Alif, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ha, .Lam],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ra, .Dal],
    [.Mim, .Nun],
    [.Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 72 ∧ verseTotal .Arabic v0_43 = 4970 := ⟨rfl, rfl⟩

/-- 42:45 (Pym 123, 12532). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Alif, .Ha, .Mim],
    [.Ya, .Ain, .Ra, .Dad, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Shin, .Ain, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Lam],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Tta, .Ra, .Fa],
    [.Kha, .Fa, .Ya],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Alif, .Ha, .Lam, .Ya, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Fa, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Qaf, .Ya, .Mim]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 123 ∧ verseTotal .Arabic v0_44 = 12532 := ⟨rfl, rfl⟩

/-- 42:46 (Pym 56, 2379). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 56 ∧ verseTotal .Arabic v0_45 = 2379 := ⟨rfl, rfl⟩

/-- 42:47 (Pym 68, 3559). -/
def v0_46 : VerseOf .Arabic := [
    [.Alif, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Lam, .Ra, .Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Mim, .Ra, .Dal],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Mim, .Lam, .Jim, .Alif],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Nun, .Kaf, .Ya, .Ra]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 68 ∧ verseTotal .Arabic v0_46 = 3559 := ⟨rfl, rfl⟩

/-- 42:48 (Pym 115, 8534). -/
def v0_47 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Alif, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Fa, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Hha, .Fa, .Ya, .Zah, .Alif],
    [.Alif, .Nun],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Dhal, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Fa, .Ra, .Hha],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Ba, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Ha],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Kaf, .Fa, .Waw, .Ra]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 115 ∧ verseTotal .Arabic v0_47 = 8534 := ⟨rfl, rfl⟩

/-- 42:49 (Pym 62, 5239). -/
def v0_48 : VerseOf .Arabic := [
    [.Lam, .Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Ya, .Ha, .Ba],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Nun, .Alif, .Tha, .Alif],
    [.Waw, .Ya, .Ha, .Ba],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Kaf, .Waw, .Ra]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 62 ∧ verseTotal .Arabic v0_48 = 5239 := ⟨rfl, rfl⟩

/-- 42:50 (Pym 47, 2871). -/
def v0_49 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ya, .Zay, .Waw, .Jim, .Ha, .Mim],
    [.Dhal, .Kaf, .Ra, .Alif, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Alif, .Tha, .Alif],
    [.Waw, .Ya, .Jim, .Ain, .Lam],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Ain, .Qaf, .Ya, .Mim, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 47 ∧ verseTotal .Arabic v0_49 = 2871 := ⟨rfl, rfl⟩

/-- 42:51 (Pym 77, 3321). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ba, .Shin, .Ra],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Waw, .Hha, .Ya, .Alif],
    [.Alif, .Waw],
    [.Mim, .Nun],
    [.Waw, .Ra, .Alif, .Alif],
    [.Hha, .Jim, .Alif, .Ba],
    [.Alif, .Waw],
    [.Ya, .Ra, .Seen, .Lam],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Fa, .Ya, .Waw, .Hha, .Ya],
    [.Ba, .Alif, .Dhal, .Nun, .Ha],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 77 ∧ verseTotal .Arabic v0_50 = 3321 := ⟨rfl, rfl⟩

/-- 42:52 (Pym 109, 6075). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Ra, .Waw, .Hha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Ta, .Dal, .Ra, .Ya],
    [.Mim, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Nun, .Waw, .Ra, .Alif],
    [.Nun, .Ha, .Dal, .Ya],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Nun, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Kaf],
    [.Lam, .Ta, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 109 ∧ verseTotal .Arabic v0_51 = 6075 := ⟨rfl, rfl⟩

/-- 42:53 (Pym 56, 4098). -/
def v0_52 : VerseOf .Arabic := [
    [.Sad, .Ra, .Alif, .Tta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Sad, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 56 ∧ verseTotal .Arabic v0_52 = 4098 := ⟨rfl, rfl⟩
