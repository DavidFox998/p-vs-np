/-!
# The Tapestry — Quran 029, part 1 of 1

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


/-- 29:1 (Pym 22, 857). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 22 ∧ verseTotal .Arabic v0_0 = 857 := ⟨rfl, rfl⟩

/-- 29:2 (Pym 40, 1875). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Hha, .Seen, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Nun],
    [.Ya, .Ta, .Ra, .Kaf, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Fa, .Ta, .Nun, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 40 ∧ verseTotal .Arabic v0_1 = 1875 := ⟨rfl, rfl⟩

/-- 29:3 (Pym 56, 4147). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Fa, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Fa, .Lam, .Ya, .Ain, .Lam, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Sad, .Dal, .Qaf, .Waw, .Alif],
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 56 ∧ verseTotal .Arabic v0_2 = 4147 := ⟨rfl, rfl⟩

/-- 29:4 (Pym 43, 2137). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Hha, .Seen, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Alif, .Nun],
    [.Ya, .Seen, .Ba, .Qaf, .Waw, .Nun, .Alif],
    [.Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Ya, .Hha, .Kaf, .Mim, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 43 ∧ verseTotal .Arabic v0_3 = 2137 := ⟨rfl, rfl⟩

/-- 29:5 (Pym 45, 1649). -/
def v0_4 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ya, .Ra, .Jim, .Waw],
    [.Lam, .Qaf, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Jim, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif, .Ta],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 45 ∧ verseTotal .Arabic v0_4 = 1649 := ⟨rfl, rfl⟩

/-- 29:6 (Pym 42, 2088). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Jim, .Alif, .Ha, .Dal],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Jim, .Alif, .Ha, .Dal],
    [.Lam, .Nun, .Fa, .Seen, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ghain, .Nun, .Ya],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 42 ∧ verseTotal .Arabic v0_5 = 2088 := ⟨rfl, rfl⟩

/-- 29:7 (Pym 70, 4075). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Nun, .Kaf, .Fa, .Ra, .Nun],
    [.Ain, .Nun, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Lam, .Nun, .Jim, .Zay, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 70 ∧ verseTotal .Arabic v0_6 = 4075 := ⟨rfl, rfl⟩

/-- 29:8 (Pym 90, 4326). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Waw, .Sad, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ba, .Waw, .Alif, .Lam, .Dal, .Ya, .Ha],
    [.Hha, .Seen, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Jim, .Alif, .Ha, .Dal, .Alif, .Kaf],
    [.Lam, .Ta, .Shin, .Ra, .Kaf],
    [.Ba, .Ya],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Kaf],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Tta, .Ain, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ra, .Jim, .Ain, .Kaf, .Mim],
    [.Fa, .Alif, .Nun, .Ba, .Ya, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 90 ∧ verseTotal .Arabic v0_7 = 4326 := ⟨rfl, rfl⟩

/-- 29:9 (Pym 43, 2728). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Nun, .Dal, .Kha, .Lam, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 43 ∧ verseTotal .Arabic v0_8 = 2728 := ⟨rfl, rfl⟩

/-- 29:10 (Pym 120, 6181). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Waw, .Dhal, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ain, .Lam],
    [.Fa, .Ta, .Nun, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Kaf, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Nun],
    [.Jim, .Alif, .Alif],
    [.Nun, .Sad, .Ra],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Seen],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 120 ∧ verseTotal .Arabic v0_9 = 6181 := ⟨rfl, rfl⟩

/-- 29:11 (Pym 37, 1789). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 37 ∧ verseTotal .Arabic v0_10 = 1789 := ⟨rfl, rfl⟩

/-- 29:12 (Pym 86, 5926). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Seen, .Ba, .Ya, .Lam, .Nun, .Alif],
    [.Waw, .Lam, .Nun, .Hha, .Mim, .Lam],
    [.Kha, .Tta, .Alif, .Ya, .Alif, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ha, .Mim],
    [.Ba, .Hha, .Alif, .Mim, .Lam, .Ya, .Nun],
    [.Mim, .Nun],
    [.Kha, .Tta, .Alif, .Ya, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 86 ∧ verseTotal .Arabic v0_11 = 5926 := ⟨rfl, rfl⟩

/-- 29:13 (Pym 61, 3642). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Hha, .Mim, .Lam, .Nun],
    [.Alif, .Tha, .Qaf, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Alif, .Tha, .Qaf, .Alif, .Lam, .Alif],
    [.Mim, .Ain],
    [.Alif, .Tha, .Qaf, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Seen, .Alif, .Lam, .Nun],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ain, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 61 ∧ verseTotal .Arabic v0_12 = 3642 := ⟨rfl, rfl⟩

/-- 29:14 (Pym 69, 5297). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Nun, .Waw, .Hha, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Fa, .Lam, .Ba, .Tha],
    [.Fa, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Fa],
    [.Seen, .Nun, .Ha],
    [.Alif, .Lam, .Alif],
    [.Kha, .Mim, .Seen, .Ya, .Nun],
    [.Ain, .Alif, .Mim, .Alif],
    [.Fa, .Alif, .Kha, .Dhal, .Ha, .Mim],
    [.Alif, .Lam, .Tta, .Waw, .Fa, .Alif, .Nun],
    [.Waw, .Ha, .Mim],
    [.Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 69 ∧ verseTotal .Arabic v0_13 = 5297 := ⟨rfl, rfl⟩

/-- 29:15 (Pym 40, 987). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Fa, .Ya, .Nun, .Ha],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Alif, .Ya, .Ha],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 40 ∧ verseTotal .Arabic v0_14 = 987 := ⟨rfl, rfl⟩

/-- 29:16 (Pym 56, 4793). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Ha],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 56 ∧ verseTotal .Arabic v0_15 = 4793 := ⟨rfl, rfl⟩

/-- 29:17 (Pym 118, 8324). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Tha, .Alif, .Nun, .Alif],
    [.Waw, .Ta, .Kha, .Lam, .Qaf, .Waw, .Nun],
    [.Alif, .Fa, .Kaf, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Fa, .Alif, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Waw, .Alif, .Ain, .Ba, .Dal, .Waw, .Ha],
    [.Waw, .Alif, .Shin, .Kaf, .Ra, .Waw, .Alif],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 118 ∧ verseTotal .Arabic v0_16 = 8324 := ⟨rfl, rfl⟩

/-- 29:18 (Pym 52, 4168). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Fa, .Qaf, .Dal],
    [.Kaf, .Dhal, .Ba],
    [.Alif, .Mim, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 52 ∧ verseTotal .Arabic v0_17 = 4168 := ⟨rfl, rfl⟩

/-- 29:19 (Pym 47, 3153). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Ya, .Ba, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Tha, .Mim],
    [.Ya, .Ain, .Ya, .Dal, .Ha],
    [.Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ya, .Ra]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 47 ∧ verseTotal .Arabic v0_18 = 3153 := ⟨rfl, rfl⟩

/-- 29:20 (Pym 72, 6747). -/
def v0_19 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Ba, .Dal, .Alif],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Tha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Nun, .Shin, .Ya],
    [.Alif, .Lam, .Nun, .Shin, .Alif, .Ha],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 72 ∧ verseTotal .Arabic v0_19 = 6747 := ⟨rfl, rfl⟩

/-- 29:21 (Pym 32, 2490). -/
def v0_20 : VerseOf .Arabic := [
    [.Ya, .Ain, .Dhal, .Ba],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ra, .Hha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Qaf, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 32 ∧ verseTotal .Arabic v0_20 = 2490 := ⟨rfl, rfl⟩

/-- 29:22 (Pym 59, 2978). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Mim, .Ain, .Jim, .Zay, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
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
theorem v0_21_pair : verseCount .Arabic v0_21 = 59 ∧ verseTotal .Arabic v0_21 = 2978 := ⟨rfl, rfl⟩

/-- 29:23 (Pym 60, 3640). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Qaf, .Alif, .Ya, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Ya, .Seen, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ta, .Ya],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 60 ∧ verseTotal .Arabic v0_22 = 3640 := ⟨rfl, rfl⟩

/-- 29:24 (Pym 76, 3693). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Jim, .Waw, .Alif, .Ba],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Qaf, .Ta, .Lam, .Waw, .Ha],
    [.Alif, .Waw],
    [.Hha, .Ra, .Qaf, .Waw, .Ha],
    [.Fa, .Alif, .Nun, .Jim, .Alif, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 76 ∧ verseTotal .Arabic v0_23 = 3693 := ⟨rfl, rfl⟩

/-- 29:25 (Pym 117, 9457). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Ta, .Kha, .Dhal, .Ta, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Tha, .Alif, .Nun, .Alif],
    [.Mim, .Waw, .Dal, .Ha],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Tha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Ba, .Ba, .Ain, .Dad],
    [.Waw, .Ya, .Lam, .Ain, .Nun],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Ba, .Ain, .Dad, .Alif],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Nun, .Alif, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 117 ∧ verseTotal .Arabic v0_24 = 9457 := ⟨rfl, rfl⟩

/-- 29:26 (Pym 44, 1252). -/
def v0_25 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Nun],
    [.Lam, .Ha],
    [.Lam, .Waw, .Tta],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Mim, .Ha, .Alif, .Jim, .Ra],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ya],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 44 ∧ verseTotal .Arabic v0_25 = 1252 := ⟨rfl, rfl⟩

/-- 29:27 (Pym 87, 4785). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Waw, .Ha, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Dhal, .Ra, .Ya, .Ta, .Ha],
    [.Alif, .Lam, .Nun, .Ba, .Waw, .Ha],
    [.Waw, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Jim, .Ra, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Nun, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 87 ∧ verseTotal .Arabic v0_26 = 4785 := ⟨rfl, rfl⟩

/-- 29:28 (Pym 57, 3184). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Tta, .Alif],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Fa, .Alif, .Hha, .Shin, .Ha],
    [.Mim, .Alif],
    [.Seen, .Ba, .Qaf, .Kaf, .Mim],
    [.Ba, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 57 ∧ verseTotal .Arabic v0_27 = 3184 := ⟨rfl, rfl⟩

/-- 29:29 (Pym 103, 6242). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Ya, .Nun, .Kaf, .Mim],
    [.Lam, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Jim, .Alif, .Lam],
    [.Waw, .Ta, .Qaf, .Tta, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Waw, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Fa, .Ya],
    [.Nun, .Alif, .Dal, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Jim, .Waw, .Alif, .Ba],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ya, .Ta, .Nun, .Alif],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 103 ∧ verseTotal .Arabic v0_28 = 6242 := ⟨rfl, rfl⟩

/-- 29:30 (Pym 27, 1296). -/
def v0_29 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Sad, .Ra, .Nun, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 27 ∧ verseTotal .Arabic v0_29 = 1296 := ⟨rfl, rfl⟩

/-- 29:31 (Pym 70, 4212). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Shin, .Ra, .Ya],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Ha, .Lam, .Kaf, .Waw],
    [.Alif, .Ha, .Lam],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Nun],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 70 ∧ verseTotal .Arabic v0_30 = 4212 := ⟨rfl, rfl⟩

/-- 29:32 (Pym 67, 3678). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Waw, .Tta, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Hha, .Nun],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Nun, .Nun, .Jim, .Ya, .Nun, .Ha],
    [.Waw, .Alif, .Ha, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Ha],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 67 ∧ verseTotal .Arabic v0_31 = 3678 := ⟨rfl, rfl⟩

/-- 29:33 (Pym 90, 7502). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif, .Ta],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Lam, .Waw, .Tta, .Alif],
    [.Seen, .Ya, .Alif],
    [.Ba, .Ha, .Mim],
    [.Waw, .Dad, .Alif, .Qaf],
    [.Ba, .Ha, .Mim],
    [.Dhal, .Ra, .Ain, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Kha, .Fa],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun],
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun, .Jim, .Waw, .Kaf],
    [.Waw, .Alif, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Kaf],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 90 ∧ verseTotal .Arabic v0_32 = 7502 := ⟨rfl, rfl⟩

/-- 29:34 (Pym 50, 2298). -/
def v0_33 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Mim, .Nun, .Zay, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ha, .Lam],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Ra, .Jim, .Zay, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 50 ∧ verseTotal .Arabic v0_33 = 2298 := ⟨rfl, rfl⟩

/-- 29:35 (Pym 30, 1432). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ta, .Ra, .Kaf, .Nun, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Ya, .Ha],
    [.Ba, .Ya, .Nun, .Ha],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 30 ∧ verseTotal .Arabic v0_34 = 1432 := ⟨rfl, rfl⟩

/-- 29:36 (Pym 74, 5215). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ya],
    [.Mim, .Dal, .Ya, .Nun],
    [.Alif, .Kha, .Alif, .Ha, .Mim],
    [.Shin, .Ain, .Ya, .Ba, .Alif],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ra, .Jim, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Tha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 74 ∧ verseTotal .Arabic v0_35 = 5215 := ⟨rfl, rfl⟩

/-- 29:37 (Pym 39, 4090). -/
def v0_36 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Dhal, .Ba, .Waw, .Ha],
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Jim, .Fa, .Ha],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Dal, .Alif, .Ra, .Ha, .Mim],
    [.Jim, .Alif, .Tha, .Mim, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 39 ∧ verseTotal .Arabic v0_36 = 4090 := ⟨rfl, rfl⟩

/-- 29:38 (Pym 77, 3750). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Ain, .Alif, .Dal, .Alif],
    [.Waw, .Tha, .Mim, .Waw, .Dal],
    [.Waw, .Qaf, .Dal],
    [.Ta, .Ba, .Ya, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Mim, .Seen, .Alif, .Kaf, .Nun, .Ha, .Mim],
    [.Waw, .Zay, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Sad, .Dal, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Seen, .Ta, .Ba, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 77 ∧ verseTotal .Arabic v0_37 = 3750 := ⟨rfl, rfl⟩

/-- 29:39 (Pym 69, 3920). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Ra, .Waw, .Nun],
    [.Waw, .Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Ha, .Alif, .Mim, .Alif, .Nun],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Seen, .Alif, .Ba, .Qaf, .Ya, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 69 ∧ verseTotal .Arabic v0_38 = 3920 := ⟨rfl, rfl⟩

/-- 29:40 (Pym 124, 11526). -/
def v0_39 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Lam, .Alif],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Ba, .Dhal, .Nun, .Ba, .Ha],
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Hha, .Alif, .Sad, .Ba, .Alif],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Kha, .Dhal, .Ta, .Ha],
    [.Alif, .Lam, .Sad, .Ya, .Hha, .Ha],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Seen, .Fa, .Nun, .Alif],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Zah, .Lam, .Mim, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 124 ∧ verseTotal .Arabic v0_39 = 11526 := ⟨rfl, rfl⟩

/-- 29:41 (Pym 88, 8926). -/
def v0_40 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Ain, .Nun, .Kaf, .Ba, .Waw, .Ta],
    [.Alif, .Ta, .Kha, .Dhal, .Ta],
    [.Ba, .Ya, .Ta, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Waw, .Ha, .Nun],
    [.Alif, .Lam, .Ba, .Ya, .Waw, .Ta],
    [.Lam, .Ba, .Ya, .Ta],
    [.Alif, .Lam, .Ain, .Nun, .Kaf, .Ba, .Waw, .Ta],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 88 ∧ verseTotal .Arabic v0_40 = 8926 := ⟨rfl, rfl⟩

/-- 29:42 (Pym 43, 1255). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 43 ∧ verseTotal .Arabic v0_41 = 1255 := ⟨rfl, rfl⟩

/-- 29:43 (Pym 42, 2811). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Ta, .Lam, .Kaf],
    [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam],
    [.Nun, .Dad, .Ra, .Ba, .Ha, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 42 ∧ verseTotal .Arabic v0_42 = 2811 := ⟨rfl, rfl⟩

/-- 29:44 (Pym 45, 3707). -/
def v0_43 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 45 ∧ verseTotal .Arabic v0_43 = 3707 := ⟨rfl, rfl⟩

/-- 29:45 (Pym 89, 5141). -/
def v0_44 : VerseOf .Arabic := [
    [.Alif, .Ta, .Lam],
    [.Mim, .Alif],
    [.Alif, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Qaf, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Ta, .Nun, .Ha, .Ya],
    [.Ain, .Nun],
    [.Alif, .Lam, .Fa, .Hha, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Lam, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Sad, .Nun, .Ain, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 89 ∧ verseTotal .Arabic v0_44 = 5141 := ⟨rfl, rfl⟩

/-- 29:46 (Pym 112, 5464). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Alif, .Dal, .Lam, .Waw, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Ta, .Ya],
    [.Ha, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Ha, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Waw, .Alif, .Hha, .Dal],
    [.Waw, .Nun, .Hha, .Nun],
    [.Lam, .Ha],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 112 ∧ verseTotal .Arabic v0_45 = 5464 := ⟨rfl, rfl⟩

/-- 29:47 (Pym 89, 4730). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ya, .Jim, .Hha, .Dal],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 89 ∧ verseTotal .Arabic v0_46 = 4730 := ⟨rfl, rfl⟩

/-- 29:48 (Pym 52, 4780). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Ta, .Ta, .Lam, .Waw],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Mim, .Nun],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Tta, .Ha],
    [.Ba, .Ya, .Mim, .Ya, .Nun, .Kaf],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Alif, .Ra, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ba, .Tta, .Lam, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 52 ∧ verseTotal .Arabic v0_47 = 4780 := ⟨rfl, rfl⟩

/-- 29:49 (Pym 59, 4311). -/
def v0_48 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ha, .Waw],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Jim, .Hha, .Dal],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 59 ∧ verseTotal .Arabic v0_48 = 4311 := ⟨rfl, rfl⟩

/-- 29:50 (Pym 62, 3190). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ya, .Alif, .Ta],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 62 ∧ verseTotal .Arabic v0_49 = 3190 := ⟨rfl, rfl⟩

/-- 29:51 (Pym 64, 4060). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Fa, .Ha, .Mim],
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Ra, .Hha, .Mim, .Ha],
    [.Waw, .Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 64 ∧ verseTotal .Arabic v0_50 = 4060 := ⟨rfl, rfl⟩

/-- 29:52 (Pym 91, 5097). -/
def v0_51 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Kaf, .Fa, .Ya],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 91 ∧ verseTotal .Arabic v0_51 = 5097 := ⟨rfl, rfl⟩

/-- 29:53 (Pym 65, 5279). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun, .Kaf],
    [.Ba, .Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Lam, .Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Lam, .Ya, .Alif, .Ta, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 65 ∧ verseTotal .Arabic v0_52 = 5279 := ⟨rfl, rfl⟩

/-- 29:54 (Pym 38, 2106). -/
def v0_53 : VerseOf .Arabic := [
    [.Ya, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun, .Kaf],
    [.Ba, .Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Alif, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Lam, .Mim, .Hha, .Ya, .Tta, .Ha],
    [.Ba, .Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 38 ∧ verseTotal .Arabic v0_53 = 2106 := ⟨rfl, rfl⟩

/-- 29:55 (Pym 56, 5832). -/
def v0_54 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Ghain, .Shin, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Ta, .Hha, .Ta],
    [.Alif, .Ra, .Jim, .Lam, .Ha, .Mim],
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 56 ∧ verseTotal .Arabic v0_54 = 5832 := ⟨rfl, rfl⟩

/-- 29:56 (Pym 40, 2506). -/
def v0_55 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ra, .Dad, .Ya],
    [.Waw, .Alif, .Seen, .Ain, .Ha],
    [.Fa, .Alif, .Ya, .Alif, .Ya],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 40 ∧ verseTotal .Arabic v0_55 = 2506 := ⟨rfl, rfl⟩

/-- 29:57 (Pym 28, 2894). -/
def v0_56 : VerseOf .Arabic := [
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Dhal, .Alif, .Ya, .Qaf, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 28 ∧ verseTotal .Arabic v0_56 = 2894 := ⟨rfl, rfl⟩

/-- 29:58 (Pym 86, 6454). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Nun, .Ba, .Waw, .Ya, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ghain, .Ra, .Fa, .Alif],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Nun, .Ain, .Mim],
    [.Alif, .Jim, .Ra],
    [.Alif, .Lam, .Ain, .Alif, .Mim, .Lam, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 86 ∧ verseTotal .Arabic v0_57 = 6454 := ⟨rfl, rfl⟩

/-- 29:59 (Pym 25, 1975). -/
def v0_58 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ain, .Lam, .Ya],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ya, .Ta, .Waw, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 25 ∧ verseTotal .Arabic v0_58 = 1975 := ⟨rfl, rfl⟩

/-- 29:60 (Pym 53, 1887). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Ya, .Nun],
    [.Mim, .Nun],
    [.Dal, .Alif, .Ba, .Ha],
    [.Lam, .Alif],
    [.Ta, .Hha, .Mim, .Lam],
    [.Ra, .Zay, .Qaf, .Ha, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Zay, .Qaf, .Ha, .Alif],
    [.Waw, .Alif, .Ya, .Alif, .Kaf, .Mim],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 53 ∧ verseTotal .Arabic v0_59 = 1887 := ⟨rfl, rfl⟩

/-- 29:61 (Pym 64, 5308). -/
def v0_60 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Seen, .Alif, .Lam, .Ta, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Seen, .Kha, .Ra],
    [.Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun, .Ya],
    [.Ya, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 64 ∧ verseTotal .Arabic v0_60 = 5308 := ⟨rfl, rfl⟩

/-- 29:62 (Pym 50, 2074). -/
def v0_61 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Seen, .Tta],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Ya, .Qaf, .Dal, .Ra],
    [.Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 50 ∧ verseTotal .Arabic v0_61 = 2074 := ⟨rfl, rfl⟩

/-- 29:63 (Pym 84, 4496). -/
def v0_62 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Seen, .Alif, .Lam, .Ta, .Ha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Hha, .Ya, .Alif],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Lam, .Lam, .Ha],
    [.Ba, .Lam],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 84 ∧ verseTotal .Arabic v0_62 = 4496 := ⟨rfl, rfl⟩

/-- 29:64 (Pym 65, 2690). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ha, .Waw],
    [.Waw, .Lam, .Ain, .Ba],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Lam, .Ha, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Waw, .Alif, .Nun],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 65 ∧ verseTotal .Arabic v0_63 = 2690 := ⟨rfl, rfl⟩

/-- 29:65 (Pym 64, 4216). -/
def v0_64 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ra, .Kaf, .Ba, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Ya, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Lam, .Mim, .Alif],
    [.Nun, .Jim, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ba, .Ra],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 64 ∧ verseTotal .Arabic v0_64 = 4216 := ⟨rfl, rfl⟩

/-- 29:66 (Pym 36, 2292). -/
def v0_65 : VerseOf .Arabic := [
    [.Lam, .Ya, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Ta, .Mim, .Ta, .Ain, .Waw, .Alif],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 36 ∧ verseTotal .Arabic v0_65 = 2292 := ⟨rfl, rfl⟩

/-- 29:67 (Pym 73, 3190). -/
def v0_66 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Hha, .Ra, .Mim, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Ya, .Ta, .Kha, .Tta, .Fa],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Hha, .Waw, .Lam, .Ha, .Mim],
    [.Alif, .Fa, .Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Waw, .Ba, .Nun, .Ain, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 73 ∧ verseTotal .Arabic v0_66 = 3190 := ⟨rfl, rfl⟩

/-- 29:68 (Pym 65, 5004). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Ba, .Alif],
    [.Alif, .Waw],
    [.Kaf, .Dhal, .Ba],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha],
    [.Alif, .Lam, .Ya, .Seen],
    [.Fa, .Ya],
    [.Jim, .Ha, .Nun, .Mim],
    [.Mim, .Tha, .Waw, .Ya],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 65 ∧ verseTotal .Arabic v0_67 = 5004 := ⟨rfl, rfl⟩

/-- 29:69 (Pym 47, 1807). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Fa, .Ya, .Nun, .Alif],
    [.Lam, .Nun, .Ha, .Dal, .Ya, .Nun, .Ha, .Mim],
    [.Seen, .Ba, .Lam, .Nun, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Mim, .Ain],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 47 ∧ verseTotal .Arabic v0_68 = 1807 := ⟨rfl, rfl⟩
