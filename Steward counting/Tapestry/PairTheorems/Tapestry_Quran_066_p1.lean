/-!
# The Tapestry — Quran 066, part 1 of 1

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


/-- 66:1 (Pym 76, 6728). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Lam, .Mim],
    [.Ta, .Hha, .Ra, .Mim],
    [.Mim, .Alif],
    [.Alif, .Hha, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf],
    [.Ta, .Ba, .Ta, .Ghain, .Ya],
    [.Mim, .Ra, .Dad, .Alif, .Ta],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Kaf],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 76 ∧ verseTotal .Arabic v0_0 = 6728 := ⟨rfl, rfl⟩

/-- 66:2 (Pym 49, 2461). -/
def v0_1 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Fa, .Ra, .Dad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Ta, .Hha, .Lam, .Ha],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Waw, .Lam, .Alif, .Kaf, .Mim],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 49 ∧ verseTotal .Arabic v0_1 = 2461 := ⟨rfl, rfl⟩

/-- 66:3 (Pym 114, 10611). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Seen, .Ra],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Alif, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Ha],
    [.Hha, .Dal, .Ya, .Tha, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Nun, .Ba, .Alif, .Ta],
    [.Ba, .Ha],
    [.Waw, .Alif, .Zah, .Ha, .Ra, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ain, .Ra, .Fa],
    [.Ba, .Ain, .Dad, .Ha],
    [.Waw, .Alif, .Ain, .Ra, .Dad],
    [.Ain, .Nun],
    [.Ba, .Ain, .Dad],
    [.Fa, .Lam, .Mim, .Alif],
    [.Nun, .Ba, .Alif, .Ha, .Alif],
    [.Ba, .Ha],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Mim, .Nun],
    [.Alif, .Nun, .Ba, .Alif, .Kaf],
    [.Ha, .Dhal, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Nun, .Ba, .Alif, .Nun, .Ya],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 114 ∧ verseTotal .Arabic v0_2 = 10611 := ⟨rfl, rfl⟩

/-- 66:4 (Pym 92, 7506). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Ta, .Waw, .Ba, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Sad, .Ghain, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Zah, .Alif, .Ha, .Ra, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Mim, .Waw, .Lam, .Alif, .Ha],
    [.Waw, .Jim, .Ba, .Ra, .Ya, .Lam],
    [.Waw, .Sad, .Alif, .Lam, .Hha],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Zah, .Ha, .Ya, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 92 ∧ verseTotal .Arabic v0_3 = 7506 := ⟨rfl, rfl⟩

/-- 66:5 (Pym 82, 6675). -/
def v0_4 : VerseOf .Arabic := [
    [.Ain, .Seen, .Ya],
    [.Ra, .Ba, .Ha],
    [.Alif, .Nun],
    [.Tta, .Lam, .Qaf, .Kaf, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ba, .Dal, .Lam, .Ha],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Kaf, .Nun],
    [.Mim, .Seen, .Lam, .Mim, .Alif, .Ta],
    [.Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Qaf, .Alif, .Nun, .Ta, .Alif, .Ta],
    [.Ta, .Alif, .Ya, .Ba, .Alif, .Ta],
    [.Ain, .Alif, .Ba, .Dal, .Alif, .Ta],
    [.Seen, .Alif, .Ya, .Hha, .Alif, .Ta],
    [.Tha, .Ya, .Ba, .Alif, .Ta],
    [.Waw, .Alif, .Ba, .Kaf, .Alif, .Ra, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 82 ∧ verseTotal .Arabic v0_4 = 6675 := ⟨rfl, rfl⟩

/-- 66:6 (Pym 107, 5874). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Alif, .Ha, .Lam, .Ya, .Kaf, .Mim],
    [.Nun, .Alif, .Ra, .Alif],
    [.Waw, .Qaf, .Waw, .Dal, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Hha, .Jim, .Alif, .Ra, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ghain, .Lam, .Alif, .Zah],
    [.Shin, .Dal, .Alif, .Dal],
    [.Lam, .Alif],
    [.Ya, .Ain, .Sad, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Waw, .Ya, .Fa, .Ain, .Lam, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ya, .Waw, .Mim, .Ra, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 107 ∧ verseTotal .Arabic v0_5 = 5874 := ⟨rfl, rfl⟩

/-- 66:7 (Pym 51, 4726). -/
def v0_6 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Ta, .Dhal, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ta, .Jim, .Zay, .Waw, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 51 ∧ verseTotal .Arabic v0_6 = 4726 := ⟨rfl, rfl⟩

/-- 66:8 (Pym 194, 12629). -/
def v0_7 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ta, .Waw, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Waw, .Ba, .Ha],
    [.Nun, .Sad, .Waw, .Hha, .Alif],
    [.Ain, .Seen, .Ya],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Waw, .Ya, .Dal, .Kha, .Lam, .Kaf, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Kha, .Zay, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Ha],
    [.Nun, .Waw, .Ra, .Ha, .Mim],
    [.Ya, .Seen, .Ain, .Ya],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Ba, .Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ta, .Mim, .Mim],
    [.Lam, .Nun, .Alif],
    [.Nun, .Waw, .Ra, .Nun, .Alif],
    [.Waw, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 194 ∧ verseTotal .Arabic v0_7 = 12629 := ⟨rfl, rfl⟩

/-- 66:9 (Pym 62, 3572). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Ya],
    [.Jim, .Alif, .Ha, .Dal],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Ghain, .Lam, .Zah],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 62 ∧ verseTotal .Arabic v0_8 = 3572 := ⟨rfl, rfl⟩

/-- 66:10 (Pym 121, 10930). -/
def v0_9 : VerseOf .Arabic := [
    [.Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Tha, .Lam, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Mim, .Ra, .Alif, .Ta],
    [.Nun, .Waw, .Hha],
    [.Waw, .Alif, .Mim, .Ra, .Alif, .Ta],
    [.Lam, .Waw, .Tta],
    [.Kaf, .Alif, .Nun, .Ta, .Alif],
    [.Ta, .Hha, .Ta],
    [.Ain, .Ba, .Dal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Nun, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Ya, .Nun],
    [.Fa, .Kha, .Alif, .Nun, .Ta, .Alif, .Ha, .Mim, .Alif],
    [.Fa, .Lam, .Mim],
    [.Ya, .Ghain, .Nun, .Ya, .Alif],
    [.Ain, .Nun, .Ha, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Qaf, .Ya, .Lam],
    [.Alif, .Dal, .Kha, .Lam, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Mim, .Ain],
    [.Alif, .Lam, .Dal, .Alif, .Kha, .Lam, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 121 ∧ verseTotal .Arabic v0_9 = 10930 := ⟨rfl, rfl⟩

/-- 66:11 (Pym 97, 8088). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Dad, .Ra, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Tha, .Lam, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Mim, .Ra, .Alif, .Ta],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Ra, .Ba],
    [.Alif, .Ba, .Nun],
    [.Lam, .Ya],
    [.Ain, .Nun, .Dal, .Kaf],
    [.Ba, .Ya, .Ta, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Nun, .Jim, .Nun, .Ya],
    [.Mim, .Nun],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Ain, .Mim, .Lam, .Ha],
    [.Waw, .Nun, .Jim, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 97 ∧ verseTotal .Arabic v0_10 = 8088 := ⟨rfl, rfl⟩

/-- 66:12 (Pym 79, 6643). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Mim, .Ra, .Ya, .Mim],
    [.Alif, .Ba, .Nun, .Ta],
    [.Ain, .Mim, .Ra, .Alif, .Nun],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Hha, .Sad, .Nun, .Ta],
    [.Fa, .Ra, .Jim, .Ha, .Alif],
    [.Fa, .Nun, .Fa, .Kha, .Nun, .Alif],
    [.Fa, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Waw, .Hha, .Nun, .Alif],
    [.Waw, .Sad, .Dal, .Qaf, .Ta],
    [.Ba, .Kaf, .Lam, .Mim, .Alif, .Ta],
    [.Ra, .Ba, .Ha, .Alif],
    [.Waw, .Kaf, .Ta, .Ba, .Ha],
    [.Waw, .Kaf, .Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Alif, .Nun, .Ta, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 79 ∧ verseTotal .Arabic v0_11 = 6643 := ⟨rfl, rfl⟩
