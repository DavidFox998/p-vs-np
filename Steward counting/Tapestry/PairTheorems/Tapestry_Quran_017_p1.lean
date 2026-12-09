/-!
# The Tapestry — Quran 017, part 1 of 1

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


/-- 17:1 (Pym 114, 5515). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Seen, .Ra, .Ya],
    [.Ba, .Ain, .Ba, .Dal, .Ha],
    [.Lam, .Ya, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Alif, .Qaf, .Sad, .Ya],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Alif, .Ra, .Kaf, .Nun, .Alif],
    [.Hha, .Waw, .Lam, .Ha],
    [.Lam, .Nun, .Ra, .Ya, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 114 ∧ verseTotal .Arabic v0_0 = 5515 := ⟨rfl, rfl⟩

/-- 17:2 (Pym 57, 3992). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Ha, .Dal, .Ya],
    [.Lam, .Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ya],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 57 ∧ verseTotal .Arabic v0_1 = 3992 := ⟨rfl, rfl⟩

/-- 17:3 (Pym 31, 2039). -/
def v0_2 : VerseOf .Arabic := [
    [.Dhal, .Ra, .Ya, .Ha],
    [.Mim, .Nun],
    [.Hha, .Mim, .Lam, .Nun, .Alif],
    [.Mim, .Ain],
    [.Nun, .Waw, .Hha],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Ba, .Dal, .Alif],
    [.Shin, .Kaf, .Waw, .Ra, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 31 ∧ verseTotal .Arabic v0_2 = 2039 := ⟨rfl, rfl⟩

/-- 17:4 (Pym 60, 5298). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dad, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Ta, .Fa, .Seen, .Dal, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Ra, .Ta, .Ya, .Nun],
    [.Waw, .Lam, .Ta, .Ain, .Lam, .Nun],
    [.Ain, .Lam, .Waw, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 60 ∧ verseTotal .Arabic v0_3 = 5298 := ⟨rfl, rfl⟩

/-- 17:5 (Pym 76, 3774). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Waw, .Ain, .Dal],
    [.Alif, .Waw, .Lam, .Alif, .Ha, .Mim, .Alif],
    [.Ba, .Ain, .Tha, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ain, .Ba, .Alif, .Dal, .Alif],
    [.Lam, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Ya],
    [.Ba, .Alif, .Seen],
    [.Shin, .Dal, .Ya, .Dal],
    [.Fa, .Jim, .Alif, .Seen, .Waw, .Alif],
    [.Kha, .Lam, .Alif, .Lam],
    [.Alif, .Lam, .Dal, .Ya, .Alif, .Ra],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Waw, .Ain, .Dal, .Alif],
    [.Mim, .Fa, .Ain, .Waw, .Lam, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 76 ∧ verseTotal .Arabic v0_4 = 3774 := ⟨rfl, rfl⟩

/-- 17:6 (Pym 57, 2946). -/
def v0_5 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ra, .Dal, .Dal, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Kaf, .Ra, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Mim, .Dal, .Dal, .Nun, .Alif, .Kaf, .Mim],
    [.Ba, .Alif, .Mim, .Waw, .Alif, .Lam],
    [.Waw, .Ba, .Nun, .Ya, .Nun],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Kaf, .Mim],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Nun, .Fa, .Ya, .Ra, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 57 ∧ verseTotal .Arabic v0_5 = 2946 := ⟨rfl, rfl⟩

/-- 17:7 (Pym 110, 7652). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Hha, .Seen, .Nun, .Ta, .Mim],
    [.Alif, .Hha, .Seen, .Nun, .Ta, .Mim],
    [.Lam, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Alif, .Seen, .Alif, .Ta, .Mim],
    [.Fa, .Lam, .Ha, .Alif],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Lam, .Ya, .Seen, .Waw, .Alif, .Waw, .Alif],
    [.Waw, .Jim, .Waw, .Ha, .Kaf, .Mim],
    [.Waw, .Lam, .Ya, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Kaf, .Mim, .Alif],
    [.Dal, .Kha, .Lam, .Waw, .Ha],
    [.Alif, .Waw, .Lam],
    [.Mim, .Ra, .Ha],
    [.Waw, .Lam, .Ya, .Ta, .Ba, .Ra, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ain, .Lam, .Waw, .Alif],
    [.Ta, .Ta, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 110 ∧ verseTotal .Arabic v0_6 = 7652 := ⟨rfl, rfl⟩

/-- 17:8 (Pym 49, 2455). -/
def v0_7 : VerseOf .Arabic := [
    [.Ain, .Seen, .Ya],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Ra, .Hha, .Mim, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ain, .Dal, .Ta, .Mim],
    [.Ain, .Dal, .Nun, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Jim, .Ha, .Nun, .Mim],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Hha, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 49 ∧ verseTotal .Arabic v0_7 = 2455 := ⟨rfl, rfl⟩

/-- 17:9 (Pym 71, 4667). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Ya, .Ha, .Dal, .Ya],
    [.Lam, .Lam, .Ta, .Ya],
    [.Ha, .Ya],
    [.Alif, .Qaf, .Waw, .Mim],
    [.Waw, .Ya, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 71 ∧ verseTotal .Arabic v0_8 = 4667 := ⟨rfl, rfl⟩

/-- 17:10 (Pym 42, 3337). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Ain, .Ta, .Dal, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Alif, .Lam, .Ya, .Mim, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 42 ∧ verseTotal .Arabic v0_9 = 3337 := ⟨rfl, rfl⟩

/-- 17:11 (Pym 43, 2120). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Ya, .Dal, .Ain],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ba, .Alif, .Lam, .Shin, .Ra],
    [.Dal, .Ain, .Alif, .Alif, .Ha],
    [.Ba, .Alif, .Lam, .Kha, .Ya, .Ra],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ain, .Jim, .Waw, .Lam, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 43 ∧ verseTotal .Arabic v0_10 = 2120 := ⟨rfl, rfl⟩

/-- 17:12 (Pym 116, 7433). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Alif, .Ya, .Ta, .Ya, .Nun],
    [.Fa, .Mim, .Hha, .Waw, .Nun, .Alif],
    [.Alif, .Ya, .Ha],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Ya, .Ha],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Ba, .Sad, .Ra, .Ha],
    [.Lam, .Ta, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Fa, .Dad, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Lam, .Ta, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Ain, .Dal, .Dal],
    [.Alif, .Lam, .Seen, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Hha, .Seen, .Alif, .Ba],
    [.Waw, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Fa, .Sad, .Lam, .Nun, .Alif, .Ha],
    [.Ta, .Fa, .Sad, .Ya, .Lam, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 116 ∧ verseTotal .Arabic v0_11 = 7433 := ⟨rfl, rfl⟩

/-- 17:13 (Pym 59, 3196). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Lam],
    [.Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Lam, .Zay, .Mim, .Nun, .Alif, .Ha],
    [.Tta, .Alif, .Ya, .Ra, .Ha],
    [.Fa, .Ya],
    [.Ain, .Nun, .Qaf, .Ha],
    [.Waw, .Nun, .Kha, .Ra, .Jim],
    [.Lam, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Ya, .Lam, .Qaf, .Alif, .Ha],
    [.Mim, .Nun, .Shin, .Waw, .Ra, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 59 ∧ verseTotal .Arabic v0_12 = 3196 := ⟨rfl, rfl⟩

/-- 17:14 (Pym 31, 1365). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Qaf, .Ra, .Alif],
    [.Kaf, .Ta, .Alif, .Ba, .Kaf],
    [.Kaf, .Fa, .Ya],
    [.Ba, .Nun, .Fa, .Seen, .Kaf],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Hha, .Seen, .Ya, .Ba, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 31 ∧ verseTotal .Arabic v0_13 = 1365 := ⟨rfl, rfl⟩

/-- 17:15 (Pym 82, 7604). -/
def v0_14 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Alif, .Ha, .Ta, .Dal, .Ya],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ha, .Ta, .Dal, .Ya],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Dad, .Lam],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Dad, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Zay, .Ra],
    [.Waw, .Alif, .Zay, .Ra, .Ha],
    [.Waw, .Zay, .Ra],
    [.Alif, .Kha, .Ra, .Ya],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Ain, .Dhal, .Ba, .Ya, .Nun],
    [.Hha, .Ta, .Ya],
    [.Nun, .Ba, .Ain, .Tha],
    [.Ra, .Seen, .Waw, .Lam, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 82 ∧ verseTotal .Arabic v0_14 = 7604 := ⟨rfl, rfl⟩

/-- 17:16 (Pym 68, 4393). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Ra, .Dal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Ha, .Lam, .Kaf],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Mim, .Ra, .Nun, .Alif],
    [.Mim, .Ta, .Ra, .Fa, .Ya, .Ha, .Alif],
    [.Fa, .Fa, .Seen, .Qaf, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Hha, .Qaf],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Fa, .Dal, .Mim, .Ra, .Nun, .Alif, .Ha, .Alif],
    [.Ta, .Dal, .Mim, .Ya, .Ra, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 68 ∧ verseTotal .Arabic v0_15 = 4393 := ⟨rfl, rfl⟩

/-- 17:17 (Pym 53, 3178). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Nun, .Waw, .Hha],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Ra, .Ba, .Kaf],
    [.Ba, .Dhal, .Nun, .Waw, .Ba],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Kha, .Ba, .Ya, .Ra, .Alif],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 53 ∧ verseTotal .Arabic v0_16 = 3178 := ⟨rfl, rfl⟩

/-- 17:18 (Pym 71, 3637). -/
def v0_17 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Alif, .Jim, .Lam, .Ha],
    [.Ain, .Jim, .Lam, .Nun, .Alif],
    [.Lam, .Ha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Alif],
    [.Nun, .Shin, .Alif, .Alif],
    [.Lam, .Mim, .Nun],
    [.Nun, .Ra, .Ya, .Dal],
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Ya, .Sad, .Lam, .Alif, .Ha, .Alif],
    [.Mim, .Dhal, .Mim, .Waw, .Mim, .Alif],
    [.Mim, .Dal, .Hha, .Waw, .Ra, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 71 ∧ verseTotal .Arabic v0_17 = 3637 := ⟨rfl, rfl⟩

/-- 17:19 (Pym 52, 2590). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ra, .Alif, .Dal],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Seen, .Ain, .Ya],
    [.Lam, .Ha, .Alif],
    [.Seen, .Ain, .Ya, .Ha, .Alif],
    [.Waw, .Ha, .Waw],
    [.Mim, .Waw, .Mim, .Nun],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Kaf, .Alif, .Nun],
    [.Seen, .Ain, .Ya, .Ha, .Mim],
    [.Mim, .Shin, .Kaf, .Waw, .Ra, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 52 ∧ verseTotal .Arabic v0_18 = 2590 := ⟨rfl, rfl⟩

/-- 17:20 (Pym 45, 2206). -/
def v0_19 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Nun, .Mim, .Dal],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Waw, .Ha, .Waw, .Lam, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Tta, .Alif, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Tta, .Alif, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Hha, .Zah, .Waw, .Ra, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 45 ∧ verseTotal .Arabic v0_19 = 2206 := ⟨rfl, rfl⟩

/-- 17:21 (Pym 50, 7374). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Fa, .Dad, .Lam, .Nun, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Waw, .Lam, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Waw, .Alif, .Kaf, .Ba, .Ra],
    [.Ta, .Fa, .Dad, .Ya, .Lam, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 50 ∧ verseTotal .Arabic v0_20 = 7374 := ⟨rfl, rfl⟩

/-- 17:22 (Pym 36, 4406). -/
def v0_21 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Alif, .Kha, .Ra],
    [.Fa, .Ta, .Qaf, .Ain, .Dal],
    [.Mim, .Dhal, .Mim, .Waw, .Mim, .Alif],
    [.Mim, .Kha, .Dhal, .Waw, .Lam, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 36 ∧ verseTotal .Arabic v0_21 = 4406 := ⟨rfl, rfl⟩

/-- 17:23 (Pym 108, 5813). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Dad, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ya, .Alif, .Ha],
    [.Waw, .Ba, .Alif, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Hha, .Seen, .Alif, .Nun, .Alif],
    [.Alif, .Mim, .Alif],
    [.Ya, .Ba, .Lam, .Ghain, .Nun],
    [.Ain, .Nun, .Dal, .Kaf],
    [.Alif, .Lam, .Kaf, .Ba, .Ra],
    [.Alif, .Hha, .Dal, .Ha, .Mim, .Alif],
    [.Alif, .Waw],
    [.Kaf, .Lam, .Alif, .Ha, .Mim, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Qaf, .Lam],
    [.Lam, .Ha, .Mim, .Alif],
    [.Alif, .Fa],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Ha, .Ra, .Ha, .Mim, .Alif],
    [.Waw, .Qaf, .Lam],
    [.Lam, .Ha, .Mim, .Alif],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Kaf, .Ra, .Ya, .Mim, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 108 ∧ verseTotal .Arabic v0_22 = 5813 := ⟨rfl, rfl⟩

/-- 17:24 (Pym 51, 5028). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Fa, .Dad],
    [.Lam, .Ha, .Mim, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Alif, .Lam, .Dhal, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Ha],
    [.Waw, .Qaf, .Lam],
    [.Ra, .Ba],
    [.Alif, .Ra, .Hha, .Mim, .Ha, .Mim, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Ra, .Ba, .Ya, .Alif, .Nun, .Ya],
    [.Sad, .Ghain, .Ya, .Ra, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 51 ∧ verseTotal .Arabic v0_23 = 5028 := ⟨rfl, rfl⟩

/-- 17:25 (Pym 53, 3139). -/
def v0_24 : VerseOf .Arabic := [
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Fa, .Ya],
    [.Nun, .Fa, .Waw, .Seen, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Ya, .Nun],
    [.Fa, .Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Alif, .Waw, .Alif, .Ba, .Ya, .Nun],
    [.Ghain, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 53 ∧ verseTotal .Arabic v0_24 = 3139 := ⟨rfl, rfl⟩

/-- 17:26 (Pym 45, 4625). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Hha, .Qaf, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Ba, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ba, .Dhal, .Ra],
    [.Ta, .Ba, .Dhal, .Ya, .Ra, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 45 ∧ verseTotal .Arabic v0_25 = 4625 := ⟨rfl, rfl⟩

/-- 17:27 (Pym 48, 3253). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Ba, .Dhal, .Ra, .Ya, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Kha, .Waw, .Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Lam, .Ra, .Ba, .Ha],
    [.Kaf, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 48 ∧ verseTotal .Arabic v0_26 = 3253 := ⟨rfl, rfl⟩

/-- 17:28 (Pym 50, 5057). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Ta, .Ain, .Ra, .Dad, .Nun],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ta, .Ra, .Jim, .Waw, .Ha, .Alif],
    [.Fa, .Qaf, .Lam],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Mim, .Ya, .Seen, .Waw, .Ra, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 50 ∧ verseTotal .Arabic v0_27 = 5057 := ⟨rfl, rfl⟩

/-- 17:29 (Pym 55, 3718). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam],
    [.Ya, .Dal, .Kaf],
    [.Mim, .Ghain, .Lam, .Waw, .Lam, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ain, .Nun, .Qaf, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ba, .Seen, .Tta, .Ha, .Alif],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Ba, .Seen, .Tta],
    [.Fa, .Ta, .Qaf, .Ain, .Dal],
    [.Mim, .Lam, .Waw, .Mim, .Alif],
    [.Mim, .Hha, .Seen, .Waw, .Ra, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 55 ∧ verseTotal .Arabic v0_28 = 3718 := ⟨rfl, rfl⟩

/-- 17:30 (Pym 48, 2771). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Ba, .Seen, .Tta],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Qaf, .Dal, .Ra],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Kha, .Ba, .Ya, .Ra, .Alif],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 48 ∧ verseTotal .Arabic v0_29 = 2771 := ⟨rfl, rfl⟩

/-- 17:31 (Pym 59, 4301). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim],
    [.Kha, .Shin, .Ya, .Ha],
    [.Alif, .Mim, .Lam, .Alif, .Qaf],
    [.Nun, .Hha, .Nun],
    [.Nun, .Ra, .Zay, .Qaf, .Ha, .Mim],
    [.Waw, .Alif, .Ya, .Alif, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Qaf, .Ta, .Lam, .Ha, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Kha, .Tta, .Ya, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 59 ∧ verseTotal .Arabic v0_30 = 4301 := ⟨rfl, rfl⟩

/-- 17:32 (Pym 34, 1527). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ra, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Nun, .Alif],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Alif, .Hha, .Shin, .Ha],
    [.Waw, .Seen, .Alif, .Alif],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 34 ∧ verseTotal .Arabic v0_31 = 1527 := ⟨rfl, rfl⟩

/-- 17:33 (Pym 90, 5962). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Fa, .Seen],
    [.Alif, .Lam, .Ta, .Ya],
    [.Hha, .Ra, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Mim, .Nun],
    [.Qaf, .Ta, .Lam],
    [.Mim, .Zah, .Lam, .Waw, .Mim, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Waw, .Lam, .Ya, .Ha],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ya, .Seen, .Ra, .Fa],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Ta, .Lam],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun, .Sad, .Waw, .Ra, .Alif]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 90 ∧ verseTotal .Arabic v0_32 = 5962 := ⟨rfl, rfl⟩

/-- 17:34 (Pym 71, 4278). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ra, .Ba, .Waw, .Alif],
    [.Mim, .Alif, .Lam],
    [.Alif, .Lam, .Ya, .Ta, .Ya, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Ta, .Ya],
    [.Ha, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ba, .Lam, .Ghain],
    [.Alif, .Shin, .Dal, .Ha],
    [.Waw, .Alif, .Waw, .Fa, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ain, .Ha, .Dal],
    [.Alif, .Nun],
    [.Alif, .Lam, .Ain, .Ha, .Dal],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Seen, .Ya, .Waw, .Lam, .Alif]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 71 ∧ verseTotal .Arabic v0_33 = 4278 := ⟨rfl, rfl⟩

/-- 17:35 (Pym 56, 4530). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Fa, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ya, .Lam],
    [.Alif, .Dhal, .Alif],
    [.Kaf, .Lam, .Ta, .Mim],
    [.Waw, .Zay, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta, .Alif, .Seen],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Qaf, .Ya, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Waw, .Alif, .Hha, .Seen, .Nun],
    [.Ta, .Alif, .Waw, .Ya, .Lam, .Alif]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 56 ∧ verseTotal .Arabic v0_34 = 4530 := ⟨rfl, rfl⟩

/-- 17:36 (Pym 57, 2124). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Fa],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Kaf],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Ain],
    [.Waw, .Alif, .Lam, .Ba, .Sad, .Ra],
    [.Waw, .Alif, .Lam, .Fa, .Waw, .Alif, .Dal],
    [.Kaf, .Lam],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Nun, .Ha],
    [.Mim, .Seen, .Ya, .Waw, .Lam, .Alif]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 57 ∧ verseTotal .Arabic v0_35 = 2124 := ⟨rfl, rfl⟩

/-- 17:37 (Pym 48, 6262). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Mim, .Shin],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Ra, .Hha, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Nun],
    [.Ta, .Kha, .Ra, .Qaf],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Nun],
    [.Ta, .Ba, .Lam, .Ghain],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Tta, .Waw, .Lam, .Alif]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 48 ∧ verseTotal .Arabic v0_36 = 6262 := ⟨rfl, rfl⟩

/-- 17:38 (Pym 24, 1574). -/
def v0_37 : VerseOf .Arabic := [
    [.Kaf, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Kaf, .Alif, .Nun],
    [.Seen, .Ya, .Ya, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Kaf, .Ra, .Waw, .Ha, .Alif]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 24 ∧ verseTotal .Arabic v0_37 = 1574 := ⟨rfl, rfl⟩

/-- 17:39 (Pym 67, 4071). -/
def v0_38 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Mim, .Alif],
    [.Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Alif, .Kha, .Ra],
    [.Fa, .Ta, .Lam, .Qaf, .Ya],
    [.Fa, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Mim, .Lam, .Waw, .Mim, .Alif],
    [.Mim, .Dal, .Hha, .Waw, .Ra, .Alif]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 67 ∧ verseTotal .Arabic v0_38 = 4071 := ⟨rfl, rfl⟩

/-- 17:40 (Pym 59, 5098). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Fa, .Alif, .Sad, .Fa, .Alif, .Kaf, .Mim],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Ta, .Kha, .Dhal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Nun, .Alif, .Tha, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Ta, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Ain, .Zah, .Ya, .Mim, .Alif]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 59 ∧ verseTotal .Arabic v0_39 = 5098 := ⟨rfl, rfl⟩

/-- 17:41 (Pym 44, 3198). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Sad, .Ra, .Fa, .Nun, .Alif],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Ya, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Zay, .Ya, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Nun, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 44 ∧ verseTotal .Arabic v0_40 = 3198 := ⟨rfl, rfl⟩

/-- 17:42 (Pym 48, 4253). -/
def v0_41 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Ain, .Ha],
    [.Alif, .Lam, .Ha, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Alif, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 48 ∧ verseTotal .Arabic v0_41 = 4253 := ⟨rfl, rfl⟩

/-- 17:43 (Pym 30, 1296). -/
def v0_42 : VerseOf .Arabic := [
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Waw, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Ain, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Waw, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 30 ∧ verseTotal .Arabic v0_42 = 1296 := ⟨rfl, rfl⟩

/-- 17:44 (Pym 87, 5921). -/
def v0_43 : VerseOf .Arabic := [
    [.Ta, .Seen, .Ba, .Hha],
    [.Lam, .Ha],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Alif, .Lam, .Seen, .Ba, .Ain],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya, .Ha, .Nun],
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ya, .Seen, .Ba, .Hha],
    [.Ba, .Hha, .Mim, .Dal, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Alif],
    [.Ta, .Fa, .Qaf, .Ha, .Waw, .Nun],
    [.Ta, .Seen, .Ba, .Ya, .Hha, .Ha, .Mim],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Hha, .Lam, .Ya, .Mim, .Alif],
    [.Ghain, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 87 ∧ verseTotal .Arabic v0_43 = 5921 := ⟨rfl, rfl⟩

/-- 17:45 (Pym 58, 4640). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ra, .Alif, .Ta],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Kaf],
    [.Waw, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Hha, .Jim, .Alif, .Ba, .Alif],
    [.Mim, .Seen, .Ta, .Waw, .Ra, .Alif]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 58 ∧ verseTotal .Arabic v0_44 = 4640 := ⟨rfl, rfl⟩

/-- 17:46 (Pym 82, 5474). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Kaf, .Nun, .Ha],
    [.Alif, .Nun],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Ha],
    [.Waw, .Fa, .Ya],
    [.Alif, .Dhal, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Ra, .Alif],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Waw, .Hha, .Dal, .Ha],
    [.Waw, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Dal, .Ba, .Alif, .Ra, .Ha, .Mim],
    [.Nun, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 82 ∧ verseTotal .Arabic v0_45 = 5474 := ⟨rfl, rfl⟩

/-- 17:47 (Pym 76, 6619). -/
def v0_46 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Mim, .Ain, .Waw, .Nun],
    [.Ba, .Ha],
    [.Alif, .Dhal],
    [.Ya, .Seen, .Ta, .Mim, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Alif, .Dhal],
    [.Ha, .Mim],
    [.Nun, .Jim, .Waw, .Ya],
    [.Alif, .Dhal],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ra, .Jim, .Lam, .Alif],
    [.Mim, .Seen, .Hha, .Waw, .Ra, .Alif]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 76 ∧ verseTotal .Arabic v0_46 = 6619 := ⟨rfl, rfl⟩

/-- 17:48 (Pym 42, 4669). -/
def v0_47 : VerseOf .Arabic := [
    [.Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Dad, .Ra, .Ba, .Waw, .Alif],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam],
    [.Fa, .Dad, .Lam, .Waw, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 42 ∧ verseTotal .Arabic v0_47 = 4669 := ⟨rfl, rfl⟩

/-- 17:49 (Pym 45, 4128). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Alif, .Dhal, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ain, .Zah, .Alif, .Mim, .Alif],
    [.Waw, .Ra, .Fa, .Alif, .Ta, .Alif],
    [.Alif, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Ba, .Ain, .Waw, .Tha, .Waw, .Nun],
    [.Kha, .Lam, .Qaf, .Alif],
    [.Jim, .Dal, .Ya, .Dal, .Alif]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 45 ∧ verseTotal .Arabic v0_48 = 4128 := ⟨rfl, rfl⟩

/-- 17:50 (Pym 19, 464). -/
def v0_49 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Hha, .Jim, .Alif, .Ra, .Ha],
    [.Alif, .Waw],
    [.Hha, .Dal, .Ya, .Dal, .Alif]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 19 ∧ verseTotal .Arabic v0_49 = 464 := ⟨rfl, rfl⟩

/-- 17:51 (Pym 100, 7398). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Kha, .Lam, .Qaf, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ya, .Kaf, .Ba, .Ra],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra, .Kaf, .Mim],
    [.Fa, .Seen, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ya, .Ain, .Ya, .Dal, .Nun, .Alif],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Tta, .Ra, .Kaf, .Mim],
    [.Alif, .Waw, .Lam],
    [.Mim, .Ra, .Ha],
    [.Fa, .Seen, .Ya, .Nun, .Ghain, .Dad, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Ra, .Alif, .Waw, .Seen, .Ha, .Mim],
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Ta, .Ya],
    [.Ha, .Waw],
    [.Qaf, .Lam],
    [.Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Qaf, .Ra, .Ya, .Ba, .Alif]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 100 ∧ verseTotal .Arabic v0_50 = 7398 := ⟨rfl, rfl⟩

/-- 17:52 (Pym 44, 3914). -/
def v0_51 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Dal, .Ain, .Waw, .Kaf, .Mim],
    [.Fa, .Ta, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Nun],
    [.Ba, .Hha, .Mim, .Dal, .Ha],
    [.Waw, .Ta, .Zah, .Nun, .Waw, .Nun],
    [.Alif, .Nun],
    [.Lam, .Ba, .Tha, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 44 ∧ verseTotal .Arabic v0_51 = 3914 := ⟨rfl, rfl⟩

/-- 17:53 (Pym 71, 3536). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Lam, .Ain, .Ba, .Alif, .Dal, .Ya],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ha, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ya, .Nun, .Zay, .Ghain],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ain, .Dal, .Waw, .Alif],
    [.Mim, .Ba, .Ya, .Nun, .Alif]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 71 ∧ verseTotal .Arabic v0_52 = 3536 := ⟨rfl, rfl⟩

/-- 17:54 (Pym 55, 2987). -/
def v0_53 : VerseOf .Arabic := [
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif],
    [.Ya, .Ra, .Hha, .Mim, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Alif, .Nun],
    [.Ya, .Shin, .Alif],
    [.Ya, .Ain, .Dhal, .Ba, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 55 ∧ verseTotal .Arabic v0_53 = 2987 := ⟨rfl, rfl⟩

/-- 17:55 (Pym 68, 5941). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Ra, .Ba, .Kaf],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Fa, .Dad, .Lam, .Nun, .Alif],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Zay, .Ba, .Waw, .Ra, .Alif]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 68 ∧ verseTotal .Arabic v0_54 = 5941 := ⟨rfl, rfl⟩

/-- 17:56 (Pym 52, 4085). -/
def v0_55 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zay, .Ain, .Mim, .Ta, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Kaf, .Shin, .Fa],
    [.Alif, .Lam, .Dad, .Ra],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Waw, .Ya, .Lam, .Alif]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 52 ∧ verseTotal .Arabic v0_55 = 4085 := ⟨rfl, rfl⟩

/-- 17:57 (Pym 84, 7786). -/
def v0_56 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Ya, .Ba, .Ta, .Ghain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Waw, .Seen, .Ya, .Lam, .Ha],
    [.Alif, .Ya, .Ha, .Mim],
    [.Alif, .Qaf, .Ra, .Ba],
    [.Waw, .Ya, .Ra, .Jim, .Waw, .Nun],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Ain, .Dhal, .Alif, .Ba, .Ha],
    [.Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ra, .Ba, .Kaf],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Hha, .Dhal, .Waw, .Ra, .Alif]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 84 ∧ verseTotal .Arabic v0_56 = 7786 := ⟨rfl, rfl⟩

/-- 17:58 (Pym 74, 4689). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Nun, .Hha, .Nun],
    [.Mim, .Ha, .Lam, .Kaf, .Waw, .Ha, .Alif],
    [.Qaf, .Ba, .Lam],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Waw],
    [.Mim, .Ain, .Dhal, .Ba, .Waw, .Ha, .Alif],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Seen, .Tta, .Waw, .Ra, .Alif]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 74 ∧ verseTotal .Arabic v0_57 = 4689 := ⟨rfl, rfl⟩

/-- 17:59 (Pym 92, 6599). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun, .Ain, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Ra, .Seen, .Lam],
    [.Ba, .Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Dhal, .Ba],
    [.Ba, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Waw, .Nun],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Tha, .Mim, .Waw, .Dal],
    [.Alif, .Lam, .Nun, .Alif, .Qaf, .Ha],
    [.Mim, .Ba, .Sad, .Ra, .Ha],
    [.Fa, .Zah, .Lam, .Mim, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Nun, .Ra, .Seen, .Lam],
    [.Ba, .Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Alif],
    [.Ta, .Kha, .Waw, .Ya, .Fa, .Alif]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 92 ∧ verseTotal .Arabic v0_58 = 6599 := ⟨rfl, rfl⟩

/-- 17:60 (Pym 113, 6853). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Kaf],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Hha, .Alif, .Tta],
    [.Ba, .Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ra, .Waw, .Ya, .Alif],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Ra, .Ya, .Nun, .Alif, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ta, .Nun, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Shin, .Jim, .Ra, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Ain, .Waw, .Nun, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Waw, .Nun, .Kha, .Waw, .Fa, .Ha, .Mim],
    [.Fa, .Mim, .Alif],
    [.Ya, .Zay, .Ya, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Tta, .Ghain, .Ya, .Alif, .Nun, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 113 ∧ verseTotal .Arabic v0_59 = 6853 := ⟨rfl, rfl⟩

/-- 17:61 (Pym 58, 3013). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Alif, .Dal, .Mim],
    [.Fa, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Alif, .Seen, .Jim, .Dal],
    [.Lam, .Mim, .Nun],
    [.Kha, .Lam, .Qaf, .Ta],
    [.Tta, .Ya, .Nun, .Alif]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 58 ∧ verseTotal .Arabic v0_60 = 3013 := ⟨rfl, rfl⟩

/-- 17:62 (Pym 64, 6682). -/
def v0_61 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Kaf],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Ra, .Mim, .Ta],
    [.Ain, .Lam, .Ya],
    [.Lam, .Ya, .Nun],
    [.Alif, .Kha, .Ra, .Ta, .Nun],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Lam, .Alif, .Hha, .Ta, .Nun, .Kaf, .Nun],
    [.Dhal, .Ra, .Ya, .Ta, .Ha],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 64 ∧ verseTotal .Arabic v0_61 = 6682 := ⟨rfl, rfl⟩

/-- 17:63 (Pym 41, 2287). -/
def v0_62 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Dhal, .Ha, .Ba],
    [.Fa, .Mim, .Nun],
    [.Ta, .Ba, .Ain, .Kaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Jim, .Zay, .Alif, .Waw, .Kaf, .Mim],
    [.Jim, .Zay, .Alif, .Alif],
    [.Mim, .Waw, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 41 ∧ verseTotal .Arabic v0_62 = 2287 := ⟨rfl, rfl⟩

/-- 17:64 (Pym 96, 6353). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Ta, .Fa, .Zay, .Zay],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ta, .Tta, .Ain, .Ta],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ba, .Sad, .Waw, .Ta, .Kaf],
    [.Waw, .Alif, .Jim, .Lam, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ba, .Kha, .Ya, .Lam, .Kaf],
    [.Waw, .Ra, .Jim, .Lam, .Kaf],
    [.Waw, .Shin, .Alif, .Ra, .Kaf, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Alif, .Waw, .Lam, .Alif, .Dal],
    [.Waw, .Ain, .Dal, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ghain, .Ra, .Waw, .Ra, .Alif]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 96 ∧ verseTotal .Arabic v0_63 = 6353 := ⟨rfl, rfl⟩

/-- 17:65 (Pym 35, 1000). -/
def v0_64 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Lam, .Ya, .Seen],
    [.Lam, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Seen, .Lam, .Tta, .Alif, .Nun],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Ra, .Ba, .Kaf],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 35 ∧ verseTotal .Arabic v0_64 = 1000 := ⟨rfl, rfl⟩

/-- 17:66 (Pym 54, 4907). -/
def v0_65 : VerseOf .Arabic := [
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Zay, .Jim, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Lam, .Ta, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Kaf, .Mim],
    [.Ra, .Hha, .Ya, .Mim, .Alif]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 54 ∧ verseTotal .Arabic v0_65 = 4907 := ⟨rfl, rfl⟩

/-- 17:67 (Pym 73, 6356). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Seen, .Kaf, .Mim],
    [.Alif, .Lam, .Dad, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Dad, .Lam],
    [.Mim, .Nun],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ya, .Alif, .Ha],
    [.Fa, .Lam, .Mim, .Alif],
    [.Nun, .Jim, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ba, .Ra],
    [.Alif, .Ain, .Ra, .Dad, .Ta, .Mim],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Kaf, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 73 ∧ verseTotal .Arabic v0_66 = 6356 := ⟨rfl, rfl⟩

/-- 17:68 (Pym 57, 3485). -/
def v0_67 : VerseOf .Arabic := [
    [.Alif, .Fa, .Alif, .Mim, .Nun, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ya, .Kha, .Seen, .Fa],
    [.Ba, .Kaf, .Mim],
    [.Jim, .Alif, .Nun, .Ba],
    [.Alif, .Lam, .Ba, .Ra],
    [.Alif, .Waw],
    [.Ya, .Ra, .Seen, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Hha, .Alif, .Sad, .Ba, .Alif],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 57 ∧ verseTotal .Arabic v0_67 = 3485 := ⟨rfl, rfl⟩

/-- 17:69 (Pym 87, 7409). -/
def v0_68 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ya, .Ain, .Ya, .Dal, .Kaf, .Mim],
    [.Fa, .Ya, .Ha],
    [.Ta, .Alif, .Ra, .Ha],
    [.Alif, .Kha, .Ra, .Ya],
    [.Fa, .Ya, .Ra, .Seen, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Qaf, .Alif, .Sad, .Fa, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Ya, .Hha],
    [.Fa, .Ya, .Ghain, .Ra, .Qaf, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Fa, .Ra, .Ta, .Mim],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Ba, .Ha],
    [.Ta, .Ba, .Ya, .Ain, .Alif]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 87 ∧ verseTotal .Arabic v0_68 = 7409 := ⟨rfl, rfl⟩

/-- 17:70 (Pym 81, 6344). -/
def v0_69 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kaf, .Ra, .Mim, .Nun, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Dal, .Mim],
    [.Waw, .Hha, .Mim, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Ba, .Hha, .Ra],
    [.Waw, .Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Waw, .Fa, .Dad, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Mim, .Nun],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Ta, .Fa, .Dad, .Ya, .Lam, .Alif]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 81 ∧ verseTotal .Arabic v0_69 = 6344 := ⟨rfl, rfl⟩

/-- 17:71 (Pym 70, 4185). -/
def v0_70 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Nun, .Dal, .Ain, .Waw],
    [.Kaf, .Lam],
    [.Alif, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Mim, .Alif, .Mim, .Ha, .Mim],
    [.Fa, .Mim, .Nun],
    [.Alif, .Waw, .Ta, .Ya],
    [.Kaf, .Ta, .Alif, .Ba, .Ha],
    [.Ba, .Ya, .Mim, .Ya, .Nun, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Qaf, .Ra, .Alif, .Waw, .Nun],
    [.Kaf, .Ta, .Alif, .Ba, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun],
    [.Fa, .Ta, .Ya, .Lam, .Alif]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 70 ∧ verseTotal .Arabic v0_70 = 4185 := ⟨rfl, rfl⟩

/-- 17:72 (Pym 39, 3167). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Ain, .Mim, .Ya],
    [.Fa, .Ha, .Waw],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Ain, .Mim, .Ya],
    [.Waw, .Alif, .Dad, .Lam],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 39 ∧ verseTotal .Arabic v0_71 = 3167 := ⟨rfl, rfl⟩

/-- 17:73 (Pym 63, 7365). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Dal, .Waw, .Alif],
    [.Lam, .Ya, .Fa, .Ta, .Nun, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Lam, .Ta, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Lam, .Alif, .Ta, .Kha, .Dhal, .Waw, .Kaf],
    [.Kha, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 63 ∧ verseTotal .Arabic v0_72 = 7365 := ⟨rfl, rfl⟩

/-- 17:74 (Pym 37, 2903). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Tha, .Ba, .Ta, .Nun, .Alif, .Kaf],
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Dal, .Ta],
    [.Ta, .Ra, .Kaf, .Nun],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 37 ∧ verseTotal .Arabic v0_73 = 2903 := ⟨rfl, rfl⟩

/-- 17:75 (Pym 48, 5617). -/
def v0_74 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Alif],
    [.Lam, .Alif, .Dhal, .Qaf, .Nun, .Alif, .Kaf],
    [.Dad, .Ain, .Fa],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Waw, .Dad, .Ain, .Fa],
    [.Alif, .Lam, .Mim, .Mim, .Alif, .Ta],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Jim, .Dal],
    [.Lam, .Kaf],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 48 ∧ verseTotal .Arabic v0_74 = 5617 := ⟨rfl, rfl⟩

/-- 17:76 (Pym 60, 5110). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Dal, .Waw, .Alif],
    [.Lam, .Ya, .Seen, .Ta, .Fa, .Zay, .Waw, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Ya, .Kha, .Ra, .Jim, .Waw, .Kaf],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Lam, .Alif],
    [.Ya, .Lam, .Ba, .Tha, .Waw, .Nun],
    [.Kha, .Lam, .Alif, .Fa, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 60 ∧ verseTotal .Arabic v0_75 = 5110 := ⟨rfl, rfl⟩

/-- 17:77 (Pym 42, 2724). -/
def v0_76 : VerseOf .Arabic := [
    [.Seen, .Nun, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Dal],
    [.Lam, .Seen, .Nun, .Ta, .Nun, .Alif],
    [.Ta, .Hha, .Waw, .Ya, .Lam, .Alif]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 42 ∧ verseTotal .Arabic v0_76 = 2724 := ⟨rfl, rfl⟩

/-- 17:78 (Pym 60, 3935). -/
def v0_77 : VerseOf .Arabic := [
    [.Alif, .Qaf, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Lam, .Dal, .Lam, .Waw, .Kaf],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Alif, .Lam, .Ya],
    [.Ghain, .Seen, .Qaf],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Qaf, .Ra, .Alif, .Nun],
    [.Alif, .Lam, .Fa, .Jim, .Ra],
    [.Alif, .Nun],
    [.Qaf, .Ra, .Alif, .Nun],
    [.Alif, .Lam, .Fa, .Jim, .Ra],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Shin, .Ha, .Waw, .Dal, .Alif]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 60 ∧ verseTotal .Arabic v0_77 = 3935 := ⟨rfl, rfl⟩

/-- 17:79 (Pym 46, 2208). -/
def v0_78 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Fa, .Ta, .Ha, .Jim, .Dal],
    [.Ba, .Ha],
    [.Nun, .Alif, .Fa, .Lam, .Ha],
    [.Lam, .Kaf],
    [.Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Ba, .Ain, .Tha, .Kaf],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Qaf, .Alif, .Mim, .Alif],
    [.Mim, .Hha, .Mim, .Waw, .Dal, .Alif]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 46 ∧ verseTotal .Arabic v0_78 = 2208 := ⟨rfl, rfl⟩

/-- 17:80 (Pym 56, 4654). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Ra, .Ba],
    [.Alif, .Dal, .Kha, .Lam, .Nun, .Ya],
    [.Mim, .Dal, .Kha, .Lam],
    [.Sad, .Dal, .Qaf],
    [.Waw, .Alif, .Kha, .Ra, .Jim, .Nun, .Ya],
    [.Mim, .Kha, .Ra, .Jim],
    [.Sad, .Dal, .Qaf],
    [.Waw, .Alif, .Jim, .Ain, .Lam],
    [.Lam, .Ya],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Kaf],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Nun, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 56 ∧ verseTotal .Arabic v0_79 = 4654 := ⟨rfl, rfl⟩

/-- 17:81 (Pym 36, 785). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Jim, .Alif, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Zay, .Ha, .Qaf],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Kaf, .Alif, .Nun],
    [.Zay, .Ha, .Waw, .Qaf, .Alif]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 36 ∧ verseTotal .Arabic v0_80 = 785 := ⟨rfl, rfl⟩

/-- 17:82 (Pym 57, 3588). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Nun, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Alif],
    [.Ha, .Waw],
    [.Shin, .Fa, .Alif, .Alif],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Ya, .Dal],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Alif, .Lam, .Alif],
    [.Kha, .Seen, .Alif, .Ra, .Alif]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 57 ∧ verseTotal .Arabic v0_81 = 3588 := ⟨rfl, rfl⟩

/-- 17:83 (Pym 53, 3926). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Ain, .Mim, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Ain, .Ra, .Dad],
    [.Waw, .Nun, .Alif, .Ya],
    [.Ba, .Jim, .Alif, .Nun, .Ba, .Ha],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Seen, .Ha],
    [.Alif, .Lam, .Shin, .Ra],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ya, .Waw, .Seen, .Alif]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 53 ∧ verseTotal .Arabic v0_82 = 3926 := ⟨rfl, rfl⟩

/-- 17:84 (Pym 40, 1905). -/
def v0_83 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Kaf, .Lam],
    [.Ya, .Ain, .Mim, .Lam],
    [.Ain, .Lam, .Ya],
    [.Shin, .Alif, .Kaf, .Lam, .Ta, .Ha],
    [.Fa, .Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Nun],
    [.Ha, .Waw],
    [.Alif, .Ha, .Dal, .Ya],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 40 ∧ verseTotal .Arabic v0_83 = 1905 := ⟨rfl, rfl⟩

/-- 17:85 (Pym 54, 2834). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ra, .Waw, .Hha],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Ra, .Waw, .Hha],
    [.Mim, .Nun],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Ya],
    [.Waw, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya, .Ta, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 54 ∧ verseTotal .Arabic v0_84 = 2834 := ⟨rfl, rfl⟩

/-- 17:86 (Pym 50, 3437). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Shin, .Ya, .Nun, .Alif],
    [.Lam, .Nun, .Dhal, .Ha, .Ba, .Nun],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Jim, .Dal],
    [.Lam, .Kaf],
    [.Ba, .Ha],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Kaf, .Ya, .Lam, .Alif]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 50 ∧ verseTotal .Arabic v0_85 = 3437 := ⟨rfl, rfl⟩

/-- 17:87 (Pym 30, 1997). -/
def v0_86 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 30 ∧ verseTotal .Arabic v0_86 = 1997 := ⟨rfl, rfl⟩

/-- 17:88 (Pym 76, 7728). -/
def v0_87 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Ya, .Nun],
    [.Alif, .Jim, .Ta, .Mim, .Ain, .Ta],
    [.Alif, .Lam, .Alif, .Nun, .Seen],
    [.Waw, .Alif, .Lam, .Jim, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Mim, .Tha, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Alif],
    [.Ya, .Alif, .Ta, .Waw, .Nun],
    [.Ba, .Mim, .Tha, .Lam, .Ha],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Lam, .Ba, .Ain, .Dad],
    [.Zah, .Ha, .Ya, .Ra, .Alif]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 76 ∧ verseTotal .Arabic v0_87 = 7728 := ⟨rfl, rfl⟩

/-- 17:89 (Pym 53, 3915). -/
def v0_88 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Sad, .Ra, .Fa, .Nun, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Tha, .Lam],
    [.Fa, .Alif, .Ba, .Ya],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 53 ∧ verseTotal .Arabic v0_88 = 3915 := ⟨rfl, rfl⟩

/-- 17:90 (Pym 37, 2863). -/
def v0_89 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Nun],
    [.Nun, .Waw, .Mim, .Nun],
    [.Lam, .Kaf],
    [.Hha, .Ta, .Ya],
    [.Ta, .Fa, .Jim, .Ra],
    [.Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Nun, .Ba, .Waw, .Ain, .Alif]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 37 ∧ verseTotal .Arabic v0_89 = 2863 := ⟨rfl, rfl⟩

/-- 17:91 (Pym 45, 3911). -/
def v0_90 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Kaf],
    [.Jim, .Nun, .Ha],
    [.Mim, .Nun],
    [.Nun, .Kha, .Ya, .Lam],
    [.Waw, .Ain, .Nun, .Ba],
    [.Fa, .Ta, .Fa, .Jim, .Ra],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Lam, .Alif, .Lam, .Ha, .Alif],
    [.Ta, .Fa, .Jim, .Ya, .Ra, .Alif]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 45 ∧ verseTotal .Arabic v0_90 = 3911 := ⟨rfl, rfl⟩

/-- 17:92 (Pym 53, 2781). -/
def v0_91 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ta, .Seen, .Qaf, .Tta],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Zay, .Ain, .Mim, .Ta],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Kaf, .Seen, .Fa, .Alif],
    [.Alif, .Waw],
    [.Ta, .Alif, .Ta, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Qaf, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 53 ∧ verseTotal .Arabic v0_91 = 2781 := ⟨rfl, rfl⟩

/-- 17:93 (Pym 92, 6715). -/
def v0_92 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Kaf],
    [.Ba, .Ya, .Ta],
    [.Mim, .Nun],
    [.Zay, .Kha, .Ra, .Fa],
    [.Alif, .Waw],
    [.Ta, .Ra, .Qaf, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Lam, .Nun],
    [.Nun, .Waw, .Mim, .Nun],
    [.Lam, .Ra, .Qaf, .Ya, .Kaf],
    [.Hha, .Ta, .Ya],
    [.Ta, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Nun, .Qaf, .Ra, .Waw, .Ha],
    [.Qaf, .Lam],
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Ra, .Ba, .Ya],
    [.Ha, .Lam],
    [.Kaf, .Nun, .Ta],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Alif]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 92 ∧ verseTotal .Arabic v0_92 = 6715 := ⟨rfl, rfl⟩

/-- 17:94 (Pym 58, 2974). -/
def v0_93 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Mim, .Nun, .Ain],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ba, .Ain, .Tha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Shin, .Ra, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Alif]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 58 ∧ verseTotal .Arabic v0_93 = 2974 := ⟨rfl, rfl⟩

/-- 17:95 (Pym 60, 3014). -/
def v0_94 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ya, .Mim, .Shin, .Waw, .Nun],
    [.Mim, .Tta, .Mim, .Ya, .Nun, .Ya, .Nun],
    [.Lam, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Lam, .Kaf, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Alif]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 60 ∧ verseTotal .Arabic v0_94 = 3014 := ⟨rfl, rfl⟩

/-- 17:96 (Pym 47, 2155). -/
def v0_95 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ha],
    [.Kha, .Ba, .Ya, .Ra, .Alif],
    [.Ba, .Sad, .Ya, .Ra, .Alif]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 47 ∧ verseTotal .Arabic v0_95 = 2155 := ⟨rfl, rfl⟩

/-- 17:97 (Pym 114, 5650). -/
def v0_96 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ha, .Waw],
    [.Alif, .Lam, .Mim, .Ha, .Ta, .Dal],
    [.Waw, .Mim, .Nun],
    [.Ya, .Dad, .Lam, .Lam],
    [.Fa, .Lam, .Nun],
    [.Ta, .Jim, .Dal],
    [.Lam, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Waw, .Nun, .Hha, .Shin, .Ra, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ain, .Lam, .Ya],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Ain, .Mim, .Ya, .Alif],
    [.Waw, .Ba, .Kaf, .Mim, .Alif],
    [.Waw, .Sad, .Mim, .Alif],
    [.Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Kha, .Ba, .Ta],
    [.Zay, .Dal, .Nun, .Alif, .Ha, .Mim],
    [.Seen, .Ain, .Ya, .Ra, .Alif]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 114 ∧ verseTotal .Arabic v0_96 = 5650 := ⟨rfl, rfl⟩

/-- 17:98 (Pym 71, 5810). -/
def v0_97 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Waw, .Ha, .Mim],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Alif, .Dhal, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Ain, .Zah, .Alif, .Mim, .Alif],
    [.Waw, .Ra, .Fa, .Alif, .Ta, .Alif],
    [.Alif, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Ba, .Ain, .Waw, .Tha, .Waw, .Nun],
    [.Kha, .Lam, .Qaf, .Alif],
    [.Jim, .Dal, .Ya, .Dal, .Alif]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 71 ∧ verseTotal .Arabic v0_97 = 5810 := ⟨rfl, rfl⟩

/-- 17:99 (Pym 92, 7327). -/
def v0_98 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Alif, .Dal, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Tha, .Lam, .Ha, .Mim],
    [.Waw, .Jim, .Ain, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Lam, .Alif],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Fa, .Alif, .Ba, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Fa, .Waw, .Ra, .Alif]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 92 ∧ verseTotal .Arabic v0_98 = 7327 := ⟨rfl, rfl⟩

/-- 17:100 (Pym 63, 5784). -/
def v0_99 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Waw],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ta, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Kha, .Zay, .Alif, .Ya, .Nun],
    [.Ra, .Hha, .Mim, .Ha],
    [.Ra, .Ba, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Alif, .Mim, .Seen, .Kaf, .Ta, .Mim],
    [.Kha, .Shin, .Ya, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Fa, .Alif, .Qaf],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Qaf, .Ta, .Waw, .Ra, .Alif]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 63 ∧ verseTotal .Arabic v0_99 = 5784 := ⟨rfl, rfl⟩

/-- 17:101 (Pym 78, 5576). -/
def v0_100 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ta, .Seen, .Ain],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Alif, .Seen, .Alif, .Lam],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Lam, .Ha],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Alif, .Nun, .Ya],
    [.Lam, .Alif, .Zah, .Nun, .Kaf],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Mim, .Seen, .Hha, .Waw, .Ra, .Alif]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 78 ∧ verseTotal .Arabic v0_100 = 5576 := ⟨rfl, rfl⟩

/-- 17:102 (Pym 67, 5325). -/
def v0_101 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Ta],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Sad, .Alif, .Ya, .Ra],
    [.Waw, .Alif, .Nun, .Ya],
    [.Lam, .Alif, .Zah, .Nun, .Kaf],
    [.Ya, .Alif],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Mim, .Tha, .Ba, .Waw, .Ra, .Alif]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 67 ∧ verseTotal .Arabic v0_101 = 5325 := ⟨rfl, rfl⟩

/-- 17:103 (Pym 40, 3833). -/
def v0_102 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Alif, .Dal],
    [.Alif, .Nun],
    [.Ya, .Seen, .Ta, .Fa, .Zay, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif, .Ha],
    [.Waw, .Mim, .Nun],
    [.Mim, .Ain, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 40 ∧ verseTotal .Arabic v0_102 = 3833 := ⟨rfl, rfl⟩

/-- 17:104 (Pym 61, 3963). -/
def v0_103 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Lam, .Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Seen, .Kaf, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Jim, .Ya, .Nun, .Alif],
    [.Ba, .Kaf, .Mim],
    [.Lam, .Fa, .Ya, .Fa, .Alif]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 61 ∧ verseTotal .Arabic v0_103 = 3963 := ⟨rfl, rfl⟩

/-- 17:105 (Pym 46, 2476). -/
def v0_104 : VerseOf .Arabic := [
    [.Waw, .Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Waw, .Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Nun, .Zay, .Lam],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ba, .Shin, .Ra, .Alif],
    [.Waw, .Nun, .Dhal, .Ya, .Ra, .Alif]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 46 ∧ verseTotal .Arabic v0_104 = 2476 := ⟨rfl, rfl⟩

/-- 17:106 (Pym 45, 3099). -/
def v0_105 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Fa, .Ra, .Qaf, .Nun, .Alif, .Ha],
    [.Lam, .Ta, .Qaf, .Ra, .Alif, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Lam, .Ya],
    [.Mim, .Kaf, .Tha],
    [.Waw, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Ta, .Nun, .Zay, .Ya, .Lam, .Alif]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 45 ∧ verseTotal .Arabic v0_105 = 3099 := ⟨rfl, rfl⟩

/-- 17:107 (Pym 70, 5583). -/
def v0_106 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Alif, .Waw],
    [.Lam, .Alif],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Ya, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ya, .Kha, .Ra, .Waw, .Nun],
    [.Lam, .Lam, .Alif, .Dhal, .Qaf, .Alif, .Nun],
    [.Seen, .Jim, .Dal, .Alif]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 70 ∧ verseTotal .Arabic v0_106 = 5583 := ⟨rfl, rfl⟩

/-- 17:108 (Pym 35, 1294). -/
def v0_107 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Mim, .Fa, .Ain, .Waw, .Lam, .Alif]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 35 ∧ verseTotal .Arabic v0_107 = 1294 := ⟨rfl, rfl⟩

/-- 17:109 (Pym 30, 2931). -/
def v0_108 : VerseOf .Arabic := [
    [.Waw, .Ya, .Kha, .Ra, .Waw, .Nun],
    [.Lam, .Lam, .Alif, .Dhal, .Qaf, .Alif, .Nun],
    [.Ya, .Ba, .Kaf, .Waw, .Nun],
    [.Waw, .Ya, .Zay, .Ya, .Dal, .Ha, .Mim],
    [.Kha, .Shin, .Waw, .Ain, .Alif]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 30 ∧ verseTotal .Arabic v0_108 = 2931 := ⟨rfl, rfl⟩

/-- 17:110 (Pym 90, 6676). -/
def v0_109 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw],
    [.Alif, .Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Ya, .Alif],
    [.Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Alif],
    [.Fa, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Ha, .Ra],
    [.Ba, .Sad, .Lam, .Alif, .Ta, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Alif, .Fa, .Ta],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Ba, .Ta, .Ghain],
    [.Ba, .Ya, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Seen, .Ba, .Ya, .Lam, .Alif]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 90 ∧ verseTotal .Arabic v0_109 = 6676 := ⟨rfl, rfl⟩

/-- 17:111 (Pym 72, 5732). -/
def v0_110 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Mim],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Waw, .Lam, .Dal, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha],
    [.Shin, .Ra, .Ya, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha],
    [.Waw, .Lam, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Lam],
    [.Waw, .Kaf, .Ba, .Ra, .Ha],
    [.Ta, .Kaf, .Ba, .Ya, .Ra, .Alif]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 72 ∧ verseTotal .Arabic v0_110 = 5732 := ⟨rfl, rfl⟩
