/-!
# The Tapestry — Quran 002, part 1 of 1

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


/-- 2:1 (Pym 22, 857). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 22 ∧ verseTotal .Arabic v0_0 = 857 := ⟨rfl, rfl⟩

/-- 2:2 (Pym 27, 2221). -/
def v0_1 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Alif],
    [.Ra, .Ya, .Ba],
    [.Fa, .Ya, .Ha],
    [.Ha, .Dal, .Ya],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 27 ∧ verseTotal .Arabic v0_1 = 2221 := ⟨rfl, rfl⟩

/-- 2:3 (Pym 47, 3163). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Ya, .Qaf, .Ya, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 47 ∧ verseTotal .Arabic v0_2 = 3163 := ⟨rfl, rfl⟩

/-- 2:4 (Pym 52, 2640). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Waw, .Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Mim],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 52 ∧ verseTotal .Arabic v0_3 = 2640 := ⟨rfl, rfl⟩

/-- 2:5 (Pym 33, 896). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 33 ∧ verseTotal .Arabic v0_4 = 896 := ⟨rfl, rfl⟩

/-- 2:6 (Pym 47, 4468). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Seen, .Waw, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Alif, .Nun, .Dhal, .Ra, .Ta, .Ha, .Mim],
    [.Alif, .Mim],
    [.Lam, .Mim],
    [.Ta, .Nun, .Dhal, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 47 ∧ verseTotal .Arabic v0_5 = 4468 := ⟨rfl, rfl⟩

/-- 2:7 (Pym 53, 5371). -/
def v0_6 : VerseOf .Arabic := [
    [.Kha, .Ta, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Ain, .Lam, .Ya],
    [.Seen, .Mim, .Ain, .Ha, .Mim],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Ghain, .Shin, .Alif, .Waw, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 53 ∧ verseTotal .Arabic v0_6 = 5371 := ⟨rfl, rfl⟩

/-- 2:8 (Pym 47, 1851). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ba, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Mim, .Alif],
    [.Ha, .Mim],
    [.Ba, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 47 ∧ verseTotal .Arabic v0_7 = 1851 := ⟨rfl, rfl⟩

/-- 2:9 (Pym 49, 3440). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Kha, .Alif, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Kha, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 49 ∧ verseTotal .Arabic v0_8 = 3440 := ⟨rfl, rfl⟩

/-- 2:10 (Pym 51, 4401). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Fa, .Zay, .Alif, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ra, .Dad, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 51 ∧ verseTotal .Arabic v0_9 = 4401 := ⟨rfl, rfl⟩

/-- 2:11 (Pym 43, 3189). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ta, .Fa, .Seen, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Mim, .Sad, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 43 ∧ verseTotal .Arabic v0_10 = 3189 := ⟨rfl, rfl⟩

/-- 2:12 (Pym 29, 1217). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Waw, .Nun],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 29 ∧ verseTotal .Arabic v0_11 = 1217 := ⟨rfl, rfl⟩

/-- 2:13 (Pym 77, 2624). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Waw, .Mim, .Nun],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Mim, .Nun],
    [.Alif, .Lam, .Seen, .Fa, .Ha, .Alif, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Ha, .Mim],
    [.Alif, .Lam, .Seen, .Fa, .Ha, .Alif, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 77 ∧ verseTotal .Arabic v0_12 = 2624 := ⟨rfl, rfl⟩

/-- 2:14 (Pym 73, 4913). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Shin, .Ya, .Alif, .Tta, .Ya, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Mim, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 73 ∧ verseTotal .Arabic v0_13 = 4913 := ⟨rfl, rfl⟩

/-- 2:15 (Pym 34, 2096). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya],
    [.Ba, .Ha, .Mim],
    [.Waw, .Ya, .Mim, .Dal, .Ha, .Mim],
    [.Fa, .Ya],
    [.Tta, .Ghain, .Ya, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Ain, .Mim, .Ha, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 34 ∧ verseTotal .Arabic v0_14 = 2096 := ⟨rfl, rfl⟩

/-- 2:16 (Pym 57, 5129). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Dad, .Lam, .Alif, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Ha, .Dal, .Ya],
    [.Fa, .Mim, .Alif],
    [.Ra, .Ba, .Hha, .Ta],
    [.Ta, .Jim, .Alif, .Ra, .Ta, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Ha, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 57 ∧ verseTotal .Arabic v0_15 = 5129 := ⟨rfl, rfl⟩

/-- 2:17 (Pym 72, 7810). -/
def v0_16 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam, .Ha, .Mim],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Seen, .Ta, .Waw, .Qaf, .Dal],
    [.Nun, .Alif, .Ra, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Dad, .Alif, .Alif, .Ta],
    [.Mim, .Alif],
    [.Hha, .Waw, .Lam, .Ha],
    [.Dhal, .Ha, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Nun, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Ta, .Ra, .Kaf, .Ha, .Mim],
    [.Fa, .Ya],
    [.Zah, .Lam, .Mim, .Alif, .Ta],
    [.Lam, .Alif],
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 72 ∧ verseTotal .Arabic v0_16 = 7810 := ⟨rfl, rfl⟩

/-- 2:18 (Pym 19, 807). -/
def v0_17 : VerseOf .Arabic := [
    [.Sad, .Mim],
    [.Ba, .Kaf, .Mim],
    [.Ain, .Mim, .Ya],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 19 ∧ verseTotal .Arabic v0_17 = 807 := ⟨rfl, rfl⟩

/-- 2:19 (Pym 86, 5977). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Kaf, .Sad, .Ya, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Ya, .Ha],
    [.Zah, .Lam, .Mim, .Alif, .Ta],
    [.Waw, .Ra, .Ain, .Dal],
    [.Waw, .Ba, .Ra, .Qaf],
    [.Ya, .Jim, .Ain, .Lam, .Waw, .Nun],
    [.Alif, .Sad, .Alif, .Ba, .Ain, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Dhal, .Alif, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Waw, .Alif, .Ain, .Qaf],
    [.Hha, .Dhal, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Hha, .Ya, .Tta],
    [.Ba, .Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 86 ∧ verseTotal .Arabic v0_18 = 5977 := ⟨rfl, rfl⟩

/-- 2:20 (Pym 102, 7410). -/
def v0_19 : VerseOf .Arabic := [
    [.Ya, .Kaf, .Alif, .Dal],
    [.Alif, .Lam, .Ba, .Ra, .Qaf],
    [.Ya, .Kha, .Tta, .Fa],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Alif, .Dad, .Alif, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Shin, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Zah, .Lam, .Mim],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Dhal, .Ha, .Ba],
    [.Ba, .Seen, .Mim, .Ain, .Ha, .Mim],
    [.Waw, .Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 102 ∧ verseTotal .Arabic v0_19 = 7410 := ⟨rfl, rfl⟩

/-- 2:21 (Pym 53, 4272). -/
def v0_20 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 53 ∧ verseTotal .Arabic v0_20 = 4272 := ⟨rfl, rfl⟩

/-- 2:22 (Pym 99, 7491). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ra, .Alif, .Shin, .Alif],
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Nun, .Alif, .Alif],
    [.Waw, .Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Jim],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Alif, .Nun, .Dal, .Alif, .Dal, .Alif],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 99 ∧ verseTotal .Arabic v0_21 = 7491 := ⟨rfl, rfl⟩

/-- 2:23 (Pym 78, 4242). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Ya],
    [.Ra, .Ya, .Ba],
    [.Mim, .Mim, .Alif],
    [.Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ain, .Ba, .Dal, .Nun, .Alif],
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Seen, .Waw, .Ra, .Ha],
    [.Mim, .Nun],
    [.Mim, .Tha, .Lam, .Ha],
    [.Waw, .Alif, .Dal, .Ain, .Waw, .Alif],
    [.Shin, .Ha, .Dal, .Alif, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 78 ∧ verseTotal .Arabic v0_22 = 4242 := ⟨rfl, rfl⟩

/-- 2:24 (Pym 66, 4186). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Waw, .Lam, .Nun],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Lam, .Ta, .Ya],
    [.Waw, .Qaf, .Waw, .Dal, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Hha, .Jim, .Alif, .Ra, .Ha],
    [.Alif, .Ain, .Dal, .Ta],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 66 ∧ verseTotal .Arabic v0_23 = 4186 := ⟨rfl, rfl⟩

/-- 2:25 (Pym 145, 10767). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kaf, .Lam, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Mim, .Nun],
    [.Tha, .Mim, .Ra, .Ha],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ra, .Zay, .Qaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Ha],
    [.Mim, .Ta, .Shin, .Alif, .Ba, .Ha, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Zay, .Waw, .Alif, .Jim],
    [.Mim, .Tta, .Ha, .Ra, .Ha],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 145 ∧ verseTotal .Arabic v0_24 = 10767 := ⟨rfl, rfl⟩

/-- 2:26 (Pym 155, 12676). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Hha, .Ya, .Ya],
    [.Alif, .Nun],
    [.Ya, .Dad, .Ra, .Ba],
    [.Mim, .Tha, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ba, .Ain, .Waw, .Dad, .Ha],
    [.Fa, .Mim, .Alif],
    [.Fa, .Waw, .Qaf, .Ha, .Alif],
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Alif, .Ra, .Alif, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Mim, .Tha, .Lam, .Alif],
    [.Ya, .Dad, .Lam],
    [.Ba, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Ya, .Ha, .Dal, .Ya],
    [.Ba, .Ha],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Dad, .Lam],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 155 ∧ verseTotal .Arabic v0_25 = 12676 := ⟨rfl, rfl⟩

/-- 2:27 (Pym 82, 5965). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Qaf, .Dad, .Waw, .Nun],
    [.Ain, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Ha],
    [.Waw, .Ya, .Qaf, .Tta, .Ain, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Alif, .Nun],
    [.Ya, .Waw, .Sad, .Lam],
    [.Waw, .Ya, .Fa, .Seen, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 82 ∧ verseTotal .Arabic v0_26 = 5965 := ⟨rfl, rfl⟩

/-- 2:28 (Pym 60, 5072). -/
def v0_27 : VerseOf .Arabic := [
    [.Kaf, .Ya, .Fa],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Mim, .Waw, .Alif, .Ta, .Alif],
    [.Fa, .Alif, .Hha, .Ya, .Alif, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Mim, .Ya, .Ta, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Hha, .Ya, .Ya, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 60 ∧ verseTotal .Arabic v0_27 = 5072 := ⟨rfl, rfl⟩

/-- 2:29 (Pym 70, 5422). -/
def v0_28 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Seen, .Waw, .Alif, .Ha, .Nun],
    [.Seen, .Ba, .Ain],
    [.Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Ha, .Waw],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 70 ∧ verseTotal .Arabic v0_28 = 5422 := ⟨rfl, rfl⟩

/-- 2:30 (Pym 111, 6148). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Nun, .Ya],
    [.Jim, .Alif, .Ain, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kha, .Lam, .Ya, .Fa, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Jim, .Ain, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ya, .Fa, .Seen, .Dal],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ya, .Seen, .Fa, .Kaf],
    [.Alif, .Lam, .Dal, .Mim, .Alif, .Alif],
    [.Waw, .Nun, .Hha, .Nun],
    [.Nun, .Seen, .Ba, .Hha],
    [.Ba, .Hha, .Mim, .Dal, .Kaf],
    [.Waw, .Nun, .Qaf, .Dal, .Seen],
    [.Lam, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 111 ∧ verseTotal .Arabic v0_29 = 6148 := ⟨rfl, rfl⟩

/-- 2:31 (Pym 70, 3587). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Ain, .Lam, .Mim],
    [.Alif, .Dal, .Mim],
    [.Alif, .Lam, .Alif, .Seen, .Mim, .Alif, .Alif],
    [.Kaf, .Lam, .Ha, .Alif],
    [.Tha, .Mim],
    [.Ain, .Ra, .Dad, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ba, .Ya, .Waw, .Nun, .Ya],
    [.Ba, .Alif, .Seen, .Mim, .Alif, .Alif],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 70 ∧ verseTotal .Arabic v0_30 = 3587 := ⟨rfl, rfl⟩

/-- 2:32 (Pym 48, 2007). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Kaf],
    [.Lam, .Alif],
    [.Ain, .Lam, .Mim],
    [.Lam, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ain, .Lam, .Mim, .Ta, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 48 ∧ verseTotal .Arabic v0_31 = 2007 := ⟨rfl, rfl⟩

/-- 2:33 (Pym 101, 6200). -/
def v0_32 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Alif, .Dal, .Mim],
    [.Alif, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Ba, .Alif, .Seen, .Mim, .Alif, .Ya, .Ha, .Mim],
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Nun, .Ba, .Alif, .Ha, .Mim],
    [.Ba, .Alif, .Seen, .Mim, .Alif, .Ya, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Mim],
    [.Alif, .Qaf, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ghain, .Ya, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Ba, .Dal, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Ta, .Mim, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 101 ∧ verseTotal .Arabic v0_32 = 6200 := ⟨rfl, rfl⟩

/-- 2:34 (Pym 63, 2754). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Alif, .Dal, .Mim],
    [.Fa, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Lam, .Ya, .Seen],
    [.Alif, .Ba, .Ya],
    [.Waw, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 63 ∧ verseTotal .Arabic v0_33 = 2754 := ⟨rfl, rfl⟩

/-- 2:35 (Pym 80, 7281). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Lam, .Nun, .Alif],
    [.Ya, .Alif],
    [.Alif, .Dal, .Mim],
    [.Alif, .Seen, .Kaf, .Nun],
    [.Alif, .Nun, .Ta],
    [.Waw, .Zay, .Waw, .Jim, .Kaf],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Kaf, .Lam, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ra, .Ghain, .Dal, .Alif],
    [.Hha, .Ya, .Tha],
    [.Shin, .Ya, .Ta, .Mim, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ra, .Ba, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Shin, .Jim, .Ra, .Ha],
    [.Fa, .Ta, .Kaf, .Waw, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 80 ∧ verseTotal .Arabic v0_34 = 7281 := ⟨rfl, rfl⟩

/-- 2:36 (Pym 86, 6638). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Alif, .Zay, .Lam, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ain, .Nun, .Ha, .Alif],
    [.Fa, .Alif, .Kha, .Ra, .Jim, .Ha, .Mim, .Alif],
    [.Mim, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Qaf, .Lam, .Nun, .Alif],
    [.Alif, .Ha, .Ba, .Tta, .Waw, .Alif],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Lam, .Ba, .Ain, .Dad],
    [.Ain, .Dal, .Waw],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Seen, .Ta, .Qaf, .Ra],
    [.Waw, .Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 86 ∧ verseTotal .Arabic v0_35 = 6638 := ⟨rfl, rfl⟩

/-- 2:37 (Pym 43, 2847). -/
def v0_36 : VerseOf .Arabic := [
    [.Fa, .Ta, .Lam, .Qaf, .Ya],
    [.Alif, .Dal, .Mim],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Kaf, .Lam, .Mim, .Alif, .Ta],
    [.Fa, .Ta, .Alif, .Ba],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ta, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 43 ∧ verseTotal .Arabic v0_36 = 2847 := ⟨rfl, rfl⟩

/-- 2:38 (Pym 68, 3024). -/
def v0_37 : VerseOf .Arabic := [
    [.Qaf, .Lam, .Nun, .Alif],
    [.Alif, .Ha, .Ba, .Tta, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Fa, .Alif, .Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Nun, .Kaf, .Mim],
    [.Mim, .Nun, .Ya],
    [.Ha, .Dal, .Ya],
    [.Fa, .Mim, .Nun],
    [.Ta, .Ba, .Ain],
    [.Ha, .Dal, .Alif, .Ya],
    [.Fa, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 68 ∧ verseTotal .Arabic v0_37 = 3024 := ⟨rfl, rfl⟩

/-- 2:39 (Pym 51, 3587). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 51 ∧ verseTotal .Arabic v0_38 = 3587 := ⟨rfl, rfl⟩

/-- 2:40 (Pym 69, 3846). -/
def v0_39 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ta, .Ya],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Nun, .Ain, .Mim, .Ta],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Waw, .Fa, .Waw, .Alif],
    [.Ba, .Ain, .Ha, .Dal, .Ya],
    [.Alif, .Waw, .Fa],
    [.Ba, .Ain, .Ha, .Dal, .Kaf, .Mim],
    [.Waw, .Alif, .Ya, .Alif, .Ya],
    [.Fa, .Alif, .Ra, .Ha, .Ba, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 69 ∧ verseTotal .Arabic v0_39 = 3846 := ⟨rfl, rfl⟩

/-- 2:41 (Pym 79, 5171). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Ta],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Alif, .Waw, .Lam],
    [.Kaf, .Alif, .Fa, .Ra],
    [.Ba, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Ya],
    [.Tha, .Mim, .Nun, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Waw, .Alif, .Ya, .Alif, .Ya],
    [.Fa, .Alif, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 79 ∧ verseTotal .Arabic v0_40 = 5171 := ⟨rfl, rfl⟩

/-- 2:42 (Pym 42, 2855). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Lam, .Ba, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Ta, .Kaf, .Ta, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 42 ∧ verseTotal .Arabic v0_41 = 2855 := ⟨rfl, rfl⟩

/-- 2:43 (Pym 41, 1595). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Alif, .Ra, .Kaf, .Ain, .Waw, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Ra, .Alif, .Kaf, .Ain, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 41 ∧ verseTotal .Arabic v0_42 = 1595 := ⟨rfl, rfl⟩

/-- 2:44 (Pym 55, 4503). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Ta, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Ba, .Ra],
    [.Waw, .Ta, .Nun, .Seen, .Waw, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Ta, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 55 ∧ verseTotal .Arabic v0_43 = 4503 := ⟨rfl, rfl⟩

/-- 2:45 (Pym 47, 2626). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Ta, .Ain, .Ya, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Sad, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Nun, .Ha, .Alif],
    [.Lam, .Kaf, .Ba, .Ya, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kha, .Alif, .Shin, .Ain, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 47 ∧ verseTotal .Arabic v0_44 = 2626 := ⟨rfl, rfl⟩

/-- 2:46 (Pym 38, 2805). -/
def v0_45 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Zah, .Nun, .Waw, .Nun],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Lam, .Alif, .Qaf, .Waw],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ra, .Alif, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 38 ∧ verseTotal .Arabic v0_45 = 2805 := ⟨rfl, rfl⟩

/-- 2:47 (Pym 58, 4834). -/
def v0_46 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ta, .Ya],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Nun, .Ain, .Mim, .Ta],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Ya],
    [.Fa, .Dad, .Lam, .Ta, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 58 ∧ verseTotal .Arabic v0_46 = 4834 := ⟨rfl, rfl⟩

/-- 2:48 (Pym 69, 4615). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ya, .Waw, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Jim, .Zay, .Ya],
    [.Nun, .Fa, .Seen],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Qaf, .Ba, .Lam],
    [.Mim, .Nun, .Ha, .Alif],
    [.Shin, .Fa, .Alif, .Ain, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Waw, .Kha, .Dhal],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ain, .Dal, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 69 ∧ verseTotal .Arabic v0_47 = 4615 := ⟨rfl, rfl⟩

/-- 2:49 (Pym 84, 6416). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Nun, .Jim, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ya, .Seen, .Waw, .Mim, .Waw, .Nun, .Kaf, .Mim],
    [.Seen, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Dhal, .Ba, .Hha, .Waw, .Nun],
    [.Alif, .Ba, .Nun, .Alif, .Alif, .Kaf, .Mim],
    [.Waw, .Ya, .Seen, .Ta, .Hha, .Ya, .Waw, .Nun],
    [.Nun, .Seen, .Alif, .Alif, .Kaf, .Mim],
    [.Waw, .Fa, .Ya],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Ba, .Lam, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 84 ∧ verseTotal .Arabic v0_48 = 6416 := ⟨rfl, rfl⟩

/-- 2:50 (Pym 50, 5594). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Fa, .Ra, .Qaf, .Nun, .Alif],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Fa, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Waw, .Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 50 ∧ verseTotal .Arabic v0_49 = 5594 := ⟨rfl, rfl⟩

/-- 2:51 (Pym 53, 5873). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Waw, .Alif, .Ain, .Dal, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Ra, .Ba, .Ain, .Ya, .Nun],
    [.Lam, .Ya, .Lam, .Ha],
    [.Tha, .Mim],
    [.Alif, .Ta, .Kha, .Dhal, .Ta, .Mim],
    [.Alif, .Lam, .Ain, .Jim, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 53 ∧ verseTotal .Arabic v0_50 = 5873 := ⟨rfl, rfl⟩

/-- 2:52 (Pym 30, 3009). -/
def v0_51 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ain, .Fa, .Waw, .Nun, .Alif],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 30 ∧ verseTotal .Arabic v0_51 = 3009 := ⟨rfl, rfl⟩

/-- 2:53 (Pym 37, 3262). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Fa, .Ra, .Qaf, .Alif, .Nun],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 37 ∧ verseTotal .Arabic v0_52 = 3262 := ⟨rfl, rfl⟩

/-- 2:54 (Pym 121, 10176). -/
def v0_53 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Zah, .Lam, .Mim, .Ta, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Ba, .Alif, .Ta, .Kha, .Alif, .Dhal, .Kaf, .Mim],
    [.Alif, .Lam, .Ain, .Jim, .Lam],
    [.Fa, .Ta, .Waw, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ba, .Alif, .Ra, .Ya, .Kaf, .Mim],
    [.Fa, .Alif, .Qaf, .Ta, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ba, .Alif, .Ra, .Ya, .Kaf, .Mim],
    [.Fa, .Ta, .Alif, .Ba],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ta, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 121 ∧ verseTotal .Arabic v0_53 = 10176 := ⟨rfl, rfl⟩

/-- 2:55 (Pym 60, 6878). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Lam, .Ta, .Mim],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Nun],
    [.Nun, .Waw, .Mim, .Nun],
    [.Lam, .Kaf],
    [.Hha, .Ta, .Ya],
    [.Nun, .Ra, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ha, .Ra, .Ha],
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Kaf, .Mim],
    [.Alif, .Lam, .Sad, .Alif, .Ain, .Qaf, .Ha],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 60 ∧ verseTotal .Arabic v0_54 = 6878 := ⟨rfl, rfl⟩

/-- 2:56 (Pym 30, 3061). -/
def v0_55 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ba, .Ain, .Tha, .Nun, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 30 ∧ verseTotal .Arabic v0_55 = 3061 := ⟨rfl, rfl⟩

/-- 2:57 (Pym 90, 6436). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Zah, .Lam, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ghain, .Mim, .Alif, .Mim],
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Nun],
    [.Waw, .Alif, .Lam, .Seen, .Lam, .Waw, .Ya],
    [.Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Tta, .Ya, .Ba, .Alif, .Ta],
    [.Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Zah, .Lam, .Mim, .Waw, .Nun, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 90 ∧ verseTotal .Arabic v0_56 = 6436 := ⟨rfl, rfl⟩

/-- 2:58 (Pym 95, 8702). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Lam, .Nun, .Alif],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Fa, .Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Alif],
    [.Hha, .Ya, .Tha],
    [.Shin, .Ya, .Ta, .Mim],
    [.Ra, .Ghain, .Dal, .Alif],
    [.Waw, .Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ba, .Alif, .Ba],
    [.Seen, .Jim, .Dal, .Alif],
    [.Waw, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Hha, .Tta, .Ha],
    [.Nun, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Kha, .Tta, .Alif, .Ya, .Alif, .Kaf, .Mim],
    [.Waw, .Seen, .Nun, .Zay, .Ya, .Dal],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 95 ∧ verseTotal .Arabic v0_57 = 8702 := ⟨rfl, rfl⟩

/-- 2:59 (Pym 77, 7145). -/
def v0_58 : VerseOf .Arabic := [
    [.Fa, .Ba, .Dal, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Ra, .Jim, .Zay, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 77 ∧ verseTotal .Arabic v0_58 = 7145 := ⟨rfl, rfl⟩

/-- 2:60 (Pym 118, 10300). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Seen, .Ta, .Seen, .Qaf, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Fa, .Qaf, .Lam, .Nun, .Alif],
    [.Alif, .Dad, .Ra, .Ba],
    [.Ba, .Ain, .Sad, .Alif, .Kaf],
    [.Alif, .Lam, .Hha, .Jim, .Ra],
    [.Fa, .Alif, .Nun, .Fa, .Jim, .Ra, .Ta],
    [.Mim, .Nun, .Ha],
    [.Alif, .Tha, .Nun, .Ta, .Alif],
    [.Ain, .Shin, .Ra, .Ha],
    [.Ain, .Ya, .Nun, .Alif],
    [.Qaf, .Dal],
    [.Ain, .Lam, .Mim],
    [.Kaf, .Lam],
    [.Alif, .Nun, .Alif, .Seen],
    [.Mim, .Shin, .Ra, .Ba, .Ha, .Mim],
    [.Kaf, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Shin, .Ra, .Ba, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ra, .Zay, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Tha, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 118 ∧ verseTotal .Arabic v0_59 = 10300 := ⟨rfl, rfl⟩

/-- 2:61 (Pym 257, 21254) — word-decomposed (long verse). -/
def v0_60_w0 : WordOf .Arabic := [.Waw, .Alif, .Dhal]
def v0_60_w1 : WordOf .Arabic := [.Qaf, .Lam, .Ta, .Mim]
def v0_60_w2 : WordOf .Arabic := [.Ya, .Alif]
def v0_60_w3 : WordOf .Arabic := [.Mim, .Waw, .Seen, .Ya]
def v0_60_w4 : WordOf .Arabic := [.Lam, .Nun]
def v0_60_w5 : WordOf .Arabic := [.Nun, .Sad, .Ba, .Ra]
def v0_60_w6 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_60_w7 : WordOf .Arabic := [.Tta, .Ain, .Alif, .Mim]
def v0_60_w8 : WordOf .Arabic := [.Waw, .Alif, .Hha, .Dal]
def v0_60_w9 : WordOf .Arabic := [.Fa, .Alif, .Dal, .Ain]
def v0_60_w10 : WordOf .Arabic := [.Lam, .Nun, .Alif]
def v0_60_w11 : WordOf .Arabic := [.Ra, .Ba, .Kaf]
def v0_60_w12 : WordOf .Arabic := [.Ya, .Kha, .Ra, .Jim]
def v0_60_w13 : WordOf .Arabic := [.Lam, .Nun, .Alif]
def v0_60_w14 : WordOf .Arabic := [.Mim, .Mim, .Alif]
def v0_60_w15 : WordOf .Arabic := [.Ta, .Nun, .Ba, .Ta]
def v0_60_w16 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ra, .Dad]
def v0_60_w17 : WordOf .Arabic := [.Mim, .Nun]
def v0_60_w18 : WordOf .Arabic := [.Ba, .Qaf, .Lam, .Ha, .Alif]
def v0_60_w19 : WordOf .Arabic := [.Waw, .Qaf, .Tha, .Alif, .Ya, .Ha, .Alif]
def v0_60_w20 : WordOf .Arabic := [.Waw, .Fa, .Waw, .Mim, .Ha, .Alif]
def v0_60_w21 : WordOf .Arabic := [.Waw, .Ain, .Dal, .Seen, .Ha, .Alif]
def v0_60_w22 : WordOf .Arabic := [.Waw, .Ba, .Sad, .Lam, .Ha, .Alif]
def v0_60_w23 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_60_w24 : WordOf .Arabic := [.Alif, .Ta, .Seen, .Ta, .Ba, .Dal, .Lam, .Waw, .Nun]
def v0_60_w25 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya]
def v0_60_w26 : WordOf .Arabic := [.Ha, .Waw]
def v0_60_w27 : WordOf .Arabic := [.Alif, .Dal, .Nun, .Ya]
def v0_60_w28 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Dhal, .Ya]
def v0_60_w29 : WordOf .Arabic := [.Ha, .Waw]
def v0_60_w30 : WordOf .Arabic := [.Kha, .Ya, .Ra]
def v0_60_w31 : WordOf .Arabic := [.Alif, .Ha, .Ba, .Tta, .Waw, .Alif]
def v0_60_w32 : WordOf .Arabic := [.Mim, .Sad, .Ra, .Alif]
def v0_60_w33 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_60_w34 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_60_w35 : WordOf .Arabic := [.Mim, .Alif]
def v0_60_w36 : WordOf .Arabic := [.Seen, .Alif, .Lam, .Ta, .Mim]
def v0_60_w37 : WordOf .Arabic := [.Waw, .Dad, .Ra, .Ba, .Ta]
def v0_60_w38 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim]
def v0_60_w39 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Lam, .Ha]
def v0_60_w40 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Seen, .Kaf, .Nun, .Ha]
def v0_60_w41 : WordOf .Arabic := [.Waw, .Ba, .Alif, .Alif, .Waw, .Alif]
def v0_60_w42 : WordOf .Arabic := [.Ba, .Ghain, .Dad, .Ba]
def v0_60_w43 : WordOf .Arabic := [.Mim, .Nun]
def v0_60_w44 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_60_w45 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_60_w46 : WordOf .Arabic := [.Ba, .Alif, .Nun, .Ha, .Mim]
def v0_60_w47 : WordOf .Arabic := [.Kaf, .Alif, .Nun, .Waw, .Alif]
def v0_60_w48 : WordOf .Arabic := [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun]
def v0_60_w49 : WordOf .Arabic := [.Ba, .Alif, .Ya, .Alif, .Ta]
def v0_60_w50 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_60_w51 : WordOf .Arabic := [.Waw, .Ya, .Qaf, .Ta, .Lam, .Waw, .Nun]
def v0_60_w52 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun]
def v0_60_w53 : WordOf .Arabic := [.Ba, .Ghain, .Ya, .Ra]
def v0_60_w54 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_60_w55 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_60_w56 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_60_w57 : WordOf .Arabic := [.Ain, .Sad, .Waw, .Alif]
def v0_60_w58 : WordOf .Arabic := [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif]
def v0_60_w59 : WordOf .Arabic := [.Ya, .Ain, .Ta, .Dal, .Waw, .Nun]
def v0_60 : VerseOf .Arabic := [v0_60_w0, v0_60_w1, v0_60_w2, v0_60_w3, v0_60_w4, v0_60_w5, v0_60_w6, v0_60_w7, v0_60_w8, v0_60_w9, v0_60_w10, v0_60_w11, v0_60_w12, v0_60_w13, v0_60_w14, v0_60_w15, v0_60_w16, v0_60_w17, v0_60_w18, v0_60_w19, v0_60_w20, v0_60_w21, v0_60_w22, v0_60_w23, v0_60_w24, v0_60_w25, v0_60_w26, v0_60_w27, v0_60_w28, v0_60_w29, v0_60_w30, v0_60_w31, v0_60_w32, v0_60_w33, v0_60_w34, v0_60_w35, v0_60_w36, v0_60_w37, v0_60_w38, v0_60_w39, v0_60_w40, v0_60_w41, v0_60_w42, v0_60_w43, v0_60_w44, v0_60_w45, v0_60_w46, v0_60_w47, v0_60_w48, v0_60_w49, v0_60_w50, v0_60_w51, v0_60_w52, v0_60_w53, v0_60_w54, v0_60_w55, v0_60_w56, v0_60_w57, v0_60_w58, v0_60_w59]
theorem v0_60_pair : verseCount .Arabic v0_60 = 257 ∧ verseTotal .Arabic v0_60 = 21254 := ⟨rfl, rfl⟩

/-- 2:62 (Pym 108, 5658). -/
def v0_61 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Dal, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Ba, .Ya, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 108 ∧ verseTotal .Arabic v0_61 = 5658 := ⟨rfl, rfl⟩

/-- 2:63 (Pym 70, 7868). -/
def v0_62 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Kaf, .Mim],
    [.Waw, .Ra, .Fa, .Ain, .Nun, .Alif],
    [.Fa, .Waw, .Qaf, .Kaf, .Mim],
    [.Alif, .Lam, .Tta, .Waw, .Ra],
    [.Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Ba, .Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 70 ∧ verseTotal .Arabic v0_62 = 7868 := ⟨rfl, rfl⟩

/-- 2:64 (Pym 54, 5876). -/
def v0_63 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Ta, .Waw, .Lam, .Ya, .Ta, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Lam, .Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 54 ∧ verseTotal .Arabic v0_63 = 5876 := ⟨rfl, rfl⟩

/-- 2:65 (Pym 54, 4185). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Ta, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ain, .Ta, .Dal, .Waw, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Ba, .Ta],
    [.Fa, .Qaf, .Lam, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Qaf, .Ra, .Dal, .Ha],
    [.Kha, .Alif, .Seen, .Ya, .Ya, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 54 ∧ verseTotal .Arabic v0_64 = 4185 := ⟨rfl, rfl⟩

/-- 2:66 (Pym 45, 2955). -/
def v0_65 : VerseOf .Arabic := [
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Nun, .Kaf, .Alif, .Lam, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Ha, .Alif],
    [.Waw, .Mim, .Waw, .Ain, .Zah, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 45 ∧ verseTotal .Arabic v0_65 = 2955 := ⟨rfl, rfl⟩

/-- 2:67 (Pym 83, 6671). -/
def v0_66 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Lam, .Qaf, .Waw, .Mim, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Dhal, .Ba, .Hha, .Waw, .Alif],
    [.Ba, .Qaf, .Ra, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Ta, .Kha, .Dhal, .Nun, .Alif],
    [.Ha, .Zay, .Waw, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ain, .Waw, .Dhal],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 83 ∧ verseTotal .Arabic v0_66 = 6671 := ⟨rfl, rfl⟩

/-- 2:68 (Pym 80, 4743). -/
def v0_67 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Dal, .Ain],
    [.Lam, .Nun, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Ba, .Ya, .Nun],
    [.Lam, .Nun, .Alif],
    [.Mim, .Alif],
    [.Ha, .Ya],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ha],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Nun, .Ha, .Alif],
    [.Ba, .Qaf, .Ra, .Ha],
    [.Lam, .Alif],
    [.Fa, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Ba, .Kaf, .Ra],
    [.Ain, .Waw, .Alif, .Nun],
    [.Ba, .Ya, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Alif, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ta, .Waw, .Mim, .Ra, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 80 ∧ verseTotal .Arabic v0_67 = 4743 := ⟨rfl, rfl⟩

/-- 2:69 (Pym 71, 4116). -/
def v0_68 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Dal, .Ain],
    [.Lam, .Nun, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Ba, .Ya, .Nun],
    [.Lam, .Nun, .Alif],
    [.Mim, .Alif],
    [.Lam, .Waw, .Nun, .Ha, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ha],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Nun, .Ha, .Alif],
    [.Ba, .Qaf, .Ra, .Ha],
    [.Sad, .Fa, .Ra, .Alif, .Alif],
    [.Fa, .Alif, .Qaf, .Ain],
    [.Lam, .Waw, .Nun, .Ha, .Alif],
    [.Ta, .Seen, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Zah, .Ra, .Ya, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 71 ∧ verseTotal .Arabic v0_68 = 4116 := ⟨rfl, rfl⟩

/-- 2:70 (Pym 62, 2990). -/
def v0_69 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Dal, .Ain],
    [.Lam, .Nun, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Ba, .Ya, .Nun],
    [.Lam, .Nun, .Alif],
    [.Mim, .Alif],
    [.Ha, .Ya],
    [.Alif, .Nun],
    [.Alif, .Lam, .Ba, .Qaf, .Ra],
    [.Ta, .Shin, .Alif, .Ba, .Ha],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Mim, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 62 ∧ verseTotal .Arabic v0_69 = 2990 := ⟨rfl, rfl⟩

/-- 2:71 (Pym 97, 7500). -/
def v0_70 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ha],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Nun, .Ha, .Alif],
    [.Ba, .Qaf, .Ra, .Ha],
    [.Lam, .Alif],
    [.Dhal, .Lam, .Waw, .Lam],
    [.Ta, .Tha, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Qaf, .Ya],
    [.Alif, .Lam, .Hha, .Ra, .Tha],
    [.Mim, .Seen, .Lam, .Mim, .Ha],
    [.Lam, .Alif],
    [.Shin, .Ya, .Ha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Nun],
    [.Jim, .Ya, .Ta],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Dhal, .Ba, .Hha, .Waw, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Dal, .Waw, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 97 ∧ verseTotal .Arabic v0_70 = 7500 := ⟨rfl, rfl⟩

/-- 2:72 (Pym 45, 5073). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Ta, .Lam, .Ta, .Mim],
    [.Nun, .Fa, .Seen, .Alif],
    [.Fa, .Alif, .Dal, .Alif, .Ra, .Alif, .Ta, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Mim, .Kha, .Ra, .Jim],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Ta, .Mim, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 45 ∧ verseTotal .Arabic v0_71 = 5073 := ⟨rfl, rfl⟩

/-- 2:73 (Pym 57, 5065). -/
def v0_72 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Lam, .Nun, .Alif],
    [.Alif, .Dad, .Ra, .Ba, .Waw, .Ha],
    [.Ba, .Ba, .Ain, .Dad, .Ha, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Waw, .Ya, .Ra, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 57 ∧ verseTotal .Arabic v0_72 = 5065 := ⟨rfl, rfl⟩

/-- 2:74 (Pym 141, 9651). -/
def v0_73 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Qaf, .Seen, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Ha, .Ya],
    [.Kaf, .Alif, .Lam, .Hha, .Jim, .Alif, .Ra, .Ha],
    [.Alif, .Waw],
    [.Alif, .Shin, .Dal],
    [.Qaf, .Seen, .Waw, .Ha],
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Jim, .Alif, .Ra, .Ha],
    [.Lam, .Mim, .Alif],
    [.Ya, .Ta, .Fa, .Jim, .Ra],
    [.Mim, .Nun, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ya, .Shin, .Qaf, .Qaf],
    [.Fa, .Ya, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Nun],
    [.Mim, .Nun, .Ha, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ya, .Ha, .Ba, .Tta],
    [.Mim, .Nun],
    [.Kha, .Shin, .Ya, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Alif, .Fa, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 141 ∧ verseTotal .Arabic v0_73 = 9651 := ⟨rfl, rfl⟩

/-- 2:75 (Pym 77, 3583). -/
def v0_74 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ta, .Tta, .Mim, .Ain, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Qaf, .Dal],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Kaf, .Lam, .Alif, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ya, .Hha, .Ra, .Fa, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Ain, .Qaf, .Lam, .Waw, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 77 ∧ verseTotal .Arabic v0_74 = 3583 := ⟨rfl, rfl⟩

/-- 2:76 (Pym 101, 8331). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Kha, .Lam, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Hha, .Dal, .Tha, .Waw, .Nun, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Fa, .Ta, .Hha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Lam, .Ya, .Hha, .Alif, .Jim, .Waw, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 101 ∧ verseTotal .Arabic v0_75 = 8331 := ⟨rfl, rfl⟩

/-- 2:77 (Pym 36, 1141). -/
def v0_76 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ya, .Seen, .Ra, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Nun, .Waw, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 36 ∧ verseTotal .Arabic v0_76 = 1141 := ⟨rfl, rfl⟩

/-- 2:78 (Pym 45, 2223). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Ya, .Waw, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Alif],
    [.Alif, .Mim, .Alif, .Nun, .Ya],
    [.Waw, .Alif, .Nun],
    [.Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ya, .Zah, .Nun, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 45 ∧ verseTotal .Arabic v0_77 = 2223 := ⟨rfl, rfl⟩

/-- 2:79 (Pym 102, 6934). -/
def v0_78 : VerseOf .Arabic := [
    [.Fa, .Waw, .Ya, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kaf, .Ta, .Ba, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ba, .Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Tha, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Tha, .Mim, .Nun, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Fa, .Waw, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Mim, .Mim, .Alif],
    [.Kaf, .Ta, .Ba, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Waw, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Mim, .Mim, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 102 ∧ verseTotal .Arabic v0_78 = 6934 := ⟨rfl, rfl⟩

/-- 2:80 (Pym 91, 6319). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Nun],
    [.Ta, .Mim, .Seen, .Nun, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ya, .Alif, .Mim, .Alif],
    [.Mim, .Ain, .Dal, .Waw, .Dal, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Ta, .Kha, .Dhal, .Ta, .Mim],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Ha, .Dal, .Alif],
    [.Fa, .Lam, .Nun],
    [.Ya, .Kha, .Lam, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Ha, .Dal, .Ha],
    [.Alif, .Mim],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 91 ∧ verseTotal .Arabic v0_79 = 6319 := ⟨rfl, rfl⟩

/-- 2:81 (Pym 54, 3128). -/
def v0_80 : VerseOf .Arabic := [
    [.Ba, .Lam, .Ya],
    [.Mim, .Nun],
    [.Kaf, .Seen, .Ba],
    [.Seen, .Ya, .Ya, .Ha],
    [.Waw, .Alif, .Hha, .Alif, .Tta, .Ta],
    [.Ba, .Ha],
    [.Kha, .Tta, .Ya, .Ya, .Ta, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 54 ∧ verseTotal .Arabic v0_80 = 3128 := ⟨rfl, rfl⟩

/-- 2:82 (Pym 52, 2699). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 52 ∧ verseTotal .Arabic v0_81 = 2699 := ⟨rfl, rfl⟩

/-- 2:83 (Pym 150, 10461). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Ya, .Tha, .Alif, .Qaf],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Lam, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ba, .Alif, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Hha, .Seen, .Alif, .Nun, .Alif],
    [.Waw, .Dhal, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Waw, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Hha, .Seen, .Nun, .Alif],
    [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Tha, .Mim],
    [.Ta, .Waw, .Lam, .Ya, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 150 ∧ verseTotal .Arabic v0_82 = 10461 := ⟨rfl, rfl⟩

/-- 2:84 (Pym 71, 8178). -/
def v0_83 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Seen, .Fa, .Kaf, .Waw, .Nun],
    [.Dal, .Mim, .Alif, .Alif, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Ra, .Jim, .Waw, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Alif, .Qaf, .Ra, .Ra, .Ta, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Shin, .Ha, .Dal, .Waw, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 71 ∧ verseTotal .Arabic v0_83 = 8178 := ⟨rfl, rfl⟩

/-- 2:85 (Pym 231, 18995) — word-decomposed (long verse). -/
def v0_84_w0 : WordOf .Arabic := [.Tha, .Mim]
def v0_84_w1 : WordOf .Arabic := [.Alif, .Nun, .Ta, .Mim]
def v0_84_w2 : WordOf .Arabic := [.Ha, .Waw, .Lam, .Alif, .Alif]
def v0_84_w3 : WordOf .Arabic := [.Ta, .Qaf, .Ta, .Lam, .Waw, .Nun]
def v0_84_w4 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim]
def v0_84_w5 : WordOf .Arabic := [.Waw, .Ta, .Kha, .Ra, .Jim, .Waw, .Nun]
def v0_84_w6 : WordOf .Arabic := [.Fa, .Ra, .Ya, .Qaf, .Alif]
def v0_84_w7 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_84_w8 : WordOf .Arabic := [.Mim, .Nun]
def v0_84_w9 : WordOf .Arabic := [.Dal, .Ya, .Alif, .Ra, .Ha, .Mim]
def v0_84_w10 : WordOf .Arabic := [.Ta, .Zah, .Alif, .Ha, .Ra, .Waw, .Nun]
def v0_84_w11 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim]
def v0_84_w12 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Alif, .Tha, .Mim]
def v0_84_w13 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ain, .Dal, .Waw, .Alif, .Nun]
def v0_84_w14 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_84_w15 : WordOf .Arabic := [.Ya, .Alif, .Ta, .Waw, .Kaf, .Mim]
def v0_84_w16 : WordOf .Arabic := [.Alif, .Seen, .Alif, .Ra, .Ya]
def v0_84_w17 : WordOf .Arabic := [.Ta, .Fa, .Alif, .Dal, .Waw, .Ha, .Mim]
def v0_84_w18 : WordOf .Arabic := [.Waw, .Ha, .Waw]
def v0_84_w19 : WordOf .Arabic := [.Mim, .Hha, .Ra, .Mim]
def v0_84_w20 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_84_w21 : WordOf .Arabic := [.Alif, .Kha, .Ra, .Alif, .Jim, .Ha, .Mim]
def v0_84_w22 : WordOf .Arabic := [.Alif, .Fa, .Ta, .Waw, .Mim, .Nun, .Waw, .Nun]
def v0_84_w23 : WordOf .Arabic := [.Ba, .Ba, .Ain, .Dad]
def v0_84_w24 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_84_w25 : WordOf .Arabic := [.Waw, .Ta, .Kaf, .Fa, .Ra, .Waw, .Nun]
def v0_84_w26 : WordOf .Arabic := [.Ba, .Ba, .Ain, .Dad]
def v0_84_w27 : WordOf .Arabic := [.Fa, .Mim, .Alif]
def v0_84_w28 : WordOf .Arabic := [.Jim, .Zay, .Alif, .Alif]
def v0_84_w29 : WordOf .Arabic := [.Mim, .Nun]
def v0_84_w30 : WordOf .Arabic := [.Ya, .Fa, .Ain, .Lam]
def v0_84_w31 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_84_w32 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_84_w33 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_84_w34 : WordOf .Arabic := [.Kha, .Zay, .Ya]
def v0_84_w35 : WordOf .Arabic := [.Fa, .Ya]
def v0_84_w36 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha]
def v0_84_w37 : WordOf .Arabic := [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif]
def v0_84_w38 : WordOf .Arabic := [.Waw, .Ya, .Waw, .Mim]
def v0_84_w39 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha]
def v0_84_w40 : WordOf .Arabic := [.Ya, .Ra, .Dal, .Waw, .Nun]
def v0_84_w41 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_84_w42 : WordOf .Arabic := [.Alif, .Shin, .Dal]
def v0_84_w43 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba]
def v0_84_w44 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_84_w45 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_84_w46 : WordOf .Arabic := [.Ba, .Ghain, .Alif, .Fa, .Lam]
def v0_84_w47 : WordOf .Arabic := [.Ain, .Mim, .Alif]
def v0_84_w48 : WordOf .Arabic := [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
def v0_84 : VerseOf .Arabic := [v0_84_w0, v0_84_w1, v0_84_w2, v0_84_w3, v0_84_w4, v0_84_w5, v0_84_w6, v0_84_w7, v0_84_w8, v0_84_w9, v0_84_w10, v0_84_w11, v0_84_w12, v0_84_w13, v0_84_w14, v0_84_w15, v0_84_w16, v0_84_w17, v0_84_w18, v0_84_w19, v0_84_w20, v0_84_w21, v0_84_w22, v0_84_w23, v0_84_w24, v0_84_w25, v0_84_w26, v0_84_w27, v0_84_w28, v0_84_w29, v0_84_w30, v0_84_w31, v0_84_w32, v0_84_w33, v0_84_w34, v0_84_w35, v0_84_w36, v0_84_w37, v0_84_w38, v0_84_w39, v0_84_w40, v0_84_w41, v0_84_w42, v0_84_w43, v0_84_w44, v0_84_w45, v0_84_w46, v0_84_w47, v0_84_w48]
theorem v0_84_pair : verseCount .Arabic v0_84 = 231 ∧ verseTotal .Arabic v0_84 = 18995 := ⟨rfl, rfl⟩

/-- 2:86 (Pym 63, 5094). -/
def v0_85 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ya, .Kha, .Fa, .Fa],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 63 ∧ verseTotal .Arabic v0_85 = 5094 := ⟨rfl, rfl⟩

/-- 2:87 (Pym 138, 9274). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Qaf, .Fa, .Ya, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Ba, .Alif, .Lam, .Ra, .Seen, .Lam],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Ya, .Dal, .Nun, .Alif, .Ha],
    [.Ba, .Ra, .Waw, .Hha],
    [.Alif, .Lam, .Qaf, .Dal, .Seen],
    [.Alif, .Fa, .Kaf, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Ba, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ha, .Waw, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Ta, .Mim],
    [.Fa, .Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Kaf, .Dhal, .Ba, .Ta, .Mim],
    [.Waw, .Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 138 ∧ verseTotal .Arabic v0_86 = 9274 := ⟨rfl, rfl⟩

/-- 2:88 (Pym 46, 2537). -/
def v0_87 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Qaf, .Lam, .Waw, .Ba, .Nun, .Alif],
    [.Ghain, .Lam, .Fa],
    [.Ba, .Lam],
    [.Lam, .Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Fa, .Ra, .Ha, .Mim],
    [.Fa, .Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 46 ∧ verseTotal .Arabic v0_87 = 2537 := ⟨rfl, rfl⟩

/-- 2:89 (Pym 108, 5534). -/
def v0_88 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Sad, .Dal, .Qaf],
    [.Lam, .Mim, .Alif],
    [.Mim, .Ain, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Ya, .Seen, .Ta, .Fa, .Ta, .Hha, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ain, .Ra, .Fa, .Waw, .Alif],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Fa, .Lam, .Ain, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 108 ∧ verseTotal .Arabic v0_88 = 5534 := ⟨rfl, rfl⟩

/-- 2:90 (Pym 107, 9857). -/
def v0_89 : VerseOf .Arabic := [
    [.Ba, .Ya, .Seen, .Mim, .Alif],
    [.Alif, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Ba, .Ha],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Ya, .Alif],
    [.Alif, .Nun],
    [.Ya, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Fa, .Ba, .Alif, .Alif, .Waw, .Alif],
    [.Ba, .Ghain, .Dad, .Ba],
    [.Ain, .Lam, .Ya],
    [.Ghain, .Dad, .Ba],
    [.Waw, .Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 107 ∧ verseTotal .Arabic v0_89 = 9857 := ⟨rfl, rfl⟩

/-- 2:91 (Pym 119, 5415). -/
def v0_90 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Waw, .Mim, .Nun],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Ya, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Waw, .Ra, .Alif, .Alif, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Mim, .Ain, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Fa, .Lam, .Mim],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Nun],
    [.Alif, .Nun, .Ba, .Ya, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 119 ∧ verseTotal .Arabic v0_90 = 5415 := ⟨rfl, rfl⟩

/-- 2:92 (Pym 51, 5327). -/
def v0_91 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Jim, .Alif, .Alif, .Kaf, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Tha, .Mim],
    [.Alif, .Ta, .Kha, .Dhal, .Ta, .Mim],
    [.Alif, .Lam, .Ain, .Jim, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 51 ∧ verseTotal .Arabic v0_91 = 5327 := ⟨rfl, rfl⟩

/-- 2:93 (Pym 131, 9172). -/
def v0_92 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Kaf, .Mim],
    [.Waw, .Ra, .Fa, .Ain, .Nun, .Alif],
    [.Fa, .Waw, .Qaf, .Kaf, .Mim],
    [.Alif, .Lam, .Tta, .Waw, .Ra],
    [.Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Ba, .Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Seen, .Mim, .Ain, .Waw, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Waw, .Ain, .Sad, .Ya, .Nun, .Alif],
    [.Waw, .Alif, .Shin, .Ra, .Ba, .Waw, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Jim, .Lam],
    [.Ba, .Kaf, .Fa, .Ra, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Ba, .Ya, .Seen, .Mim, .Alif],
    [.Ya, .Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 131 ∧ verseTotal .Arabic v0_92 = 9172 := ⟨rfl, rfl⟩

/-- 2:94 (Pym 67, 4893). -/
def v0_93 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Alif, .Lam, .Sad, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Ta, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 67 ∧ verseTotal .Arabic v0_93 = 4893 := ⟨rfl, rfl⟩

/-- 2:95 (Pym 44, 2548). -/
def v0_94 : VerseOf .Arabic := [
    [.Waw, .Lam, .Nun],
    [.Ya, .Ta, .Mim, .Nun, .Waw, .Ha],
    [.Alif, .Ba, .Dal, .Alif],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 44 ∧ verseTotal .Arabic v0_94 = 2548 := ⟨rfl, rfl⟩

/-- 2:96 (Pym 102, 5211). -/
def v0_95 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ta, .Jim, .Dal, .Nun, .Ha, .Mim],
    [.Alif, .Hha, .Ra, .Sad],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Lam, .Ya],
    [.Hha, .Ya, .Alif, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ra, .Kaf, .Waw, .Alif],
    [.Ya, .Waw, .Dal],
    [.Alif, .Hha, .Dal, .Ha, .Mim],
    [.Lam, .Waw],
    [.Ya, .Ain, .Mim, .Ra],
    [.Alif, .Lam, .Fa],
    [.Seen, .Nun, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ha, .Waw],
    [.Ba, .Mim, .Zay, .Hha, .Zay, .Hha, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Nun],
    [.Ya, .Ain, .Mim, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Sad, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 102 ∧ verseTotal .Arabic v0_95 = 5211 := ⟨rfl, rfl⟩

/-- 2:97 (Pym 72, 3152). -/
def v0_96 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Dal, .Waw, .Alif],
    [.Lam, .Jim, .Ba, .Ra, .Ya, .Lam],
    [.Fa, .Alif, .Nun, .Ha],
    [.Nun, .Zay, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Ba, .Kaf],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ba, .Shin, .Ra, .Ya],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 72 ∧ verseTotal .Arabic v0_96 = 3152 := ⟨rfl, rfl⟩

/-- 2:98 (Pym 55, 2176). -/
def v0_97 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Dal, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ta, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Waw, .Jim, .Ba, .Ra, .Ya, .Lam],
    [.Waw, .Mim, .Ya, .Kaf, .Alif, .Lam],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Dal, .Waw],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 55 ∧ verseTotal .Arabic v0_97 = 2176 := ⟨rfl, rfl⟩

/-- 2:99 (Pym 44, 1940). -/
def v0_98 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 44 ∧ verseTotal .Arabic v0_98 = 1940 := ⟨rfl, rfl⟩

/-- 2:100 (Pym 44, 2538). -/
def v0_99 : VerseOf .Arabic := [
    [.Alif, .Waw, .Kaf, .Lam, .Mim, .Alif],
    [.Ain, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Ain, .Ha, .Dal, .Alif],
    [.Nun, .Ba, .Dhal, .Ha],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ba, .Lam],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 44 ∧ verseTotal .Arabic v0_99 = 2538 := ⟨rfl, rfl⟩

/-- 2:101 (Pym 89, 6260). -/
def v0_100 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ra, .Seen, .Waw, .Lam],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Sad, .Dal, .Qaf],
    [.Lam, .Mim, .Alif],
    [.Mim, .Ain, .Ha, .Mim],
    [.Nun, .Ba, .Dhal],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Alif, .Alif],
    [.Zah, .Ha, .Waw, .Ra, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 89 ∧ verseTotal .Arabic v0_100 = 6260 := ⟨rfl, rfl⟩

/-- 2:102 (Pym 308, 18514) — word-decomposed (long verse). -/
def v0_101_w0 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Ba, .Ain, .Waw, .Alif]
def v0_101_w1 : WordOf .Arabic := [.Mim, .Alif]
def v0_101_w2 : WordOf .Arabic := [.Ta, .Ta, .Lam, .Waw]
def v0_101_w3 : WordOf .Arabic := [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun]
def v0_101_w4 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_101_w5 : WordOf .Arabic := [.Mim, .Lam, .Kaf]
def v0_101_w6 : WordOf .Arabic := [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun]
def v0_101_w7 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_101_w8 : WordOf .Arabic := [.Kaf, .Fa, .Ra]
def v0_101_w9 : WordOf .Arabic := [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun]
def v0_101_w10 : WordOf .Arabic := [.Waw, .Lam, .Kaf, .Nun]
def v0_101_w11 : WordOf .Arabic := [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun]
def v0_101_w12 : WordOf .Arabic := [.Kaf, .Fa, .Ra, .Waw, .Alif]
def v0_101_w13 : WordOf .Arabic := [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
def v0_101_w14 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Alif, .Seen]
def v0_101_w15 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Hha, .Ra]
def v0_101_w16 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_101_w17 : WordOf .Arabic := [.Alif, .Nun, .Zay, .Lam]
def v0_101_w18 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_101_w19 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Lam, .Kaf, .Ya, .Nun]
def v0_101_w20 : WordOf .Arabic := [.Ba, .Ba, .Alif, .Ba, .Lam]
def v0_101_w21 : WordOf .Arabic := [.Ha, .Alif, .Ra, .Waw, .Ta]
def v0_101_w22 : WordOf .Arabic := [.Waw, .Mim, .Alif, .Ra, .Waw, .Ta]
def v0_101_w23 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_101_w24 : WordOf .Arabic := [.Ya, .Ain, .Lam, .Mim, .Alif, .Nun]
def v0_101_w25 : WordOf .Arabic := [.Mim, .Nun]
def v0_101_w26 : WordOf .Arabic := [.Alif, .Hha, .Dal]
def v0_101_w27 : WordOf .Arabic := [.Hha, .Ta, .Ya]
def v0_101_w28 : WordOf .Arabic := [.Ya, .Qaf, .Waw, .Lam, .Alif]
def v0_101_w29 : WordOf .Arabic := [.Alif, .Nun, .Mim, .Alif]
def v0_101_w30 : WordOf .Arabic := [.Nun, .Hha, .Nun]
def v0_101_w31 : WordOf .Arabic := [.Fa, .Ta, .Nun, .Ha]
def v0_101_w32 : WordOf .Arabic := [.Fa, .Lam, .Alif]
def v0_101_w33 : WordOf .Arabic := [.Ta, .Kaf, .Fa, .Ra]
def v0_101_w34 : WordOf .Arabic := [.Fa, .Ya, .Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
def v0_101_w35 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim, .Alif]
def v0_101_w36 : WordOf .Arabic := [.Mim, .Alif]
def v0_101_w37 : WordOf .Arabic := [.Ya, .Fa, .Ra, .Qaf, .Waw, .Nun]
def v0_101_w38 : WordOf .Arabic := [.Ba, .Ha]
def v0_101_w39 : WordOf .Arabic := [.Ba, .Ya, .Nun]
def v0_101_w40 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Ra, .Alif]
def v0_101_w41 : WordOf .Arabic := [.Waw, .Zay, .Waw, .Jim, .Ha]
def v0_101_w42 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_101_w43 : WordOf .Arabic := [.Ha, .Mim]
def v0_101_w44 : WordOf .Arabic := [.Ba, .Dad, .Alif, .Ra, .Ya, .Nun]
def v0_101_w45 : WordOf .Arabic := [.Ba, .Ha]
def v0_101_w46 : WordOf .Arabic := [.Mim, .Nun]
def v0_101_w47 : WordOf .Arabic := [.Alif, .Hha, .Dal]
def v0_101_w48 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_101_w49 : WordOf .Arabic := [.Ba, .Alif, .Dhal, .Nun]
def v0_101_w50 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_101_w51 : WordOf .Arabic := [.Waw, .Ya, .Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
def v0_101_w52 : WordOf .Arabic := [.Mim, .Alif]
def v0_101_w53 : WordOf .Arabic := [.Ya, .Dad, .Ra, .Ha, .Mim]
def v0_101_w54 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_101_w55 : WordOf .Arabic := [.Ya, .Nun, .Fa, .Ain, .Ha, .Mim]
def v0_101_w56 : WordOf .Arabic := [.Waw, .Lam, .Qaf, .Dal]
def v0_101_w57 : WordOf .Arabic := [.Ain, .Lam, .Mim, .Waw, .Alif]
def v0_101_w58 : WordOf .Arabic := [.Lam, .Mim, .Nun]
def v0_101_w59 : WordOf .Arabic := [.Alif, .Shin, .Ta, .Ra, .Alif, .Ha]
def v0_101_w60 : WordOf .Arabic := [.Mim, .Alif]
def v0_101_w61 : WordOf .Arabic := [.Lam, .Ha]
def v0_101_w62 : WordOf .Arabic := [.Fa, .Ya]
def v0_101_w63 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha]
def v0_101_w64 : WordOf .Arabic := [.Mim, .Nun]
def v0_101_w65 : WordOf .Arabic := [.Kha, .Lam, .Alif, .Qaf]
def v0_101_w66 : WordOf .Arabic := [.Waw, .Lam, .Ba, .Ya, .Seen]
def v0_101_w67 : WordOf .Arabic := [.Mim, .Alif]
def v0_101_w68 : WordOf .Arabic := [.Shin, .Ra, .Waw, .Alif]
def v0_101_w69 : WordOf .Arabic := [.Ba, .Ha]
def v0_101_w70 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim]
def v0_101_w71 : WordOf .Arabic := [.Lam, .Waw]
def v0_101_w72 : WordOf .Arabic := [.Kaf, .Alif, .Nun, .Waw, .Alif]
def v0_101_w73 : WordOf .Arabic := [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
def v0_101 : VerseOf .Arabic := [v0_101_w0, v0_101_w1, v0_101_w2, v0_101_w3, v0_101_w4, v0_101_w5, v0_101_w6, v0_101_w7, v0_101_w8, v0_101_w9, v0_101_w10, v0_101_w11, v0_101_w12, v0_101_w13, v0_101_w14, v0_101_w15, v0_101_w16, v0_101_w17, v0_101_w18, v0_101_w19, v0_101_w20, v0_101_w21, v0_101_w22, v0_101_w23, v0_101_w24, v0_101_w25, v0_101_w26, v0_101_w27, v0_101_w28, v0_101_w29, v0_101_w30, v0_101_w31, v0_101_w32, v0_101_w33, v0_101_w34, v0_101_w35, v0_101_w36, v0_101_w37, v0_101_w38, v0_101_w39, v0_101_w40, v0_101_w41, v0_101_w42, v0_101_w43, v0_101_w44, v0_101_w45, v0_101_w46, v0_101_w47, v0_101_w48, v0_101_w49, v0_101_w50, v0_101_w51, v0_101_w52, v0_101_w53, v0_101_w54, v0_101_w55, v0_101_w56, v0_101_w57, v0_101_w58, v0_101_w59, v0_101_w60, v0_101_w61, v0_101_w62, v0_101_w63, v0_101_w64, v0_101_w65, v0_101_w66, v0_101_w67, v0_101_w68, v0_101_w69, v0_101_w70, v0_101_w71, v0_101_w72, v0_101_w73]
theorem v0_101_pair : verseCount .Arabic v0_101 = 308 ∧ verseTotal .Arabic v0_101 = 18514 := ⟨rfl, rfl⟩

/-- 2:103 (Pym 49, 2743). -/
def v0_102 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Lam, .Mim, .Tha, .Waw, .Ba, .Ha],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 49 ∧ verseTotal .Arabic v0_102 = 2743 := ⟨rfl, rfl⟩

/-- 2:104 (Pym 65, 4629). -/
def v0_103 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ra, .Alif, .Ain, .Nun, .Alif],
    [.Waw, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Zah, .Ra, .Nun, .Alif],
    [.Waw, .Alif, .Seen, .Mim, .Ain, .Waw, .Alif],
    [.Waw, .Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 65 ∧ verseTotal .Arabic v0_103 = 4629 := ⟨rfl, rfl⟩

/-- 2:105 (Pym 98, 8996). -/
def v0_104 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ya, .Waw, .Dal],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Alif, .Nun],
    [.Ya, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Kha, .Ta, .Sad],
    [.Ba, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 98 ∧ verseTotal .Arabic v0_104 = 8996 := ⟨rfl, rfl⟩

/-- 2:106 (Pym 61, 4535). -/
def v0_105 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Nun, .Nun, .Seen, .Kha],
    [.Mim, .Nun],
    [.Alif, .Ya, .Ha],
    [.Alif, .Waw],
    [.Nun, .Nun, .Seen, .Ha, .Alif],
    [.Nun, .Alif, .Ta],
    [.Ba, .Kha, .Ya, .Ra],
    [.Mim, .Nun, .Ha, .Alif],
    [.Alif, .Waw],
    [.Mim, .Tha, .Lam, .Ha, .Alif],
    [.Alif, .Lam, .Mim],
    [.Ta, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 61 ∧ verseTotal .Arabic v0_105 = 4535 := ⟨rfl, rfl⟩

/-- 2:107 (Pym 59, 3306). -/
def v0_106 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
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
theorem v0_106_pair : verseCount .Arabic v0_106 = 59 ∧ verseTotal .Arabic v0_106 = 3306 := ⟨rfl, rfl⟩

/-- 2:108 (Pym 73, 4338). -/
def v0_107 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ta, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Seen, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Kaf, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Seen, .Ya, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Ba, .Dal, .Lam],
    [.Alif, .Lam, .Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Fa, .Qaf, .Dal],
    [.Dad, .Lam],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 73 ∧ verseTotal .Arabic v0_107 = 4338 := ⟨rfl, rfl⟩

/-- 2:109 (Pym 123, 6207). -/
def v0_108 : VerseOf .Arabic := [
    [.Waw, .Dal],
    [.Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Waw],
    [.Ya, .Ra, .Dal, .Waw, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Kaf, .Fa, .Alif, .Ra, .Alif],
    [.Hha, .Seen, .Dal, .Alif],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Ta, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Alif, .Ain, .Fa, .Waw, .Alif],
    [.Waw, .Alif, .Sad, .Fa, .Hha, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Alif, .Ta, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 123 ∧ verseTotal .Arabic v0_108 = 6207 := ⟨rfl, rfl⟩

/-- 2:110 (Pym 76, 4244). -/
def v0_109 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ta, .Qaf, .Dal, .Mim, .Waw, .Alif],
    [.Lam, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Ta, .Jim, .Dal, .Waw, .Ha],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 76 ∧ verseTotal .Arabic v0_109 = 4244 := ⟨rfl, rfl⟩

/-- 2:111 (Pym 72, 3798). -/
def v0_110 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Nun],
    [.Ya, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Ha, .Waw, .Dal, .Alif],
    [.Alif, .Waw],
    [.Nun, .Sad, .Alif, .Ra, .Ya],
    [.Ta, .Lam, .Kaf],
    [.Alif, .Mim, .Alif, .Nun, .Ya, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Ha, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Ra, .Ha, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 72 ∧ verseTotal .Arabic v0_110 = 3798 := ⟨rfl, rfl⟩

/-- 2:112 (Pym 58, 2268). -/
def v0_111 : VerseOf .Arabic := [
    [.Ba, .Lam, .Ya],
    [.Mim, .Nun],
    [.Alif, .Seen, .Lam, .Mim],
    [.Waw, .Jim, .Ha, .Ha],
    [.Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Mim, .Hha, .Seen, .Nun],
    [.Fa, .Lam, .Ha],
    [.Alif, .Jim, .Ra, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha],
    [.Waw, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 58 ∧ verseTotal .Arabic v0_111 = 2268 := ⟨rfl, rfl⟩

/-- 2:113 (Pym 141, 9527). -/
def v0_112 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Lam, .Ya, .Ha, .Waw, .Dal],
    [.Lam, .Ya, .Seen, .Ta],
    [.Alif, .Lam, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Lam, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Lam, .Ya, .Seen, .Ta],
    [.Alif, .Lam, .Ya, .Ha, .Waw, .Dal],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ya, .Ta, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Mim, .Tha, .Lam],
    [.Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Fa, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Ya, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Ya, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_112_pair : verseCount .Arabic v0_112 = 141 ∧ verseTotal .Arabic v0_112 = 9527 := ⟨rfl, rfl⟩

/-- 2:114 (Pym 113, 9182). -/
def v0_113 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Mim, .Nun, .Ain],
    [.Mim, .Seen, .Alif, .Jim, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ya, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Seen, .Mim, .Ha],
    [.Waw, .Seen, .Ain, .Ya],
    [.Fa, .Ya],
    [.Kha, .Ra, .Alif, .Ba, .Ha, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Dal, .Kha, .Lam, .Waw, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Kha, .Alif, .Ya, .Fa, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Kha, .Zay, .Ya],
    [.Waw, .Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_113_pair : verseCount .Arabic v0_113 = 113 ∧ verseTotal .Arabic v0_113 = 9182 := ⟨rfl, rfl⟩

/-- 2:115 (Pym 52, 3750). -/
def v0_114 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Qaf],
    [.Waw, .Alif, .Lam, .Mim, .Ghain, .Ra, .Ba],
    [.Fa, .Alif, .Ya, .Nun, .Mim, .Alif],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Tha, .Mim],
    [.Waw, .Jim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_114_pair : verseCount .Arabic v0_114 = 52 ∧ verseTotal .Arabic v0_114 = 3750 := ⟨rfl, rfl⟩

/-- 2:116 (Pym 56, 4545). -/
def v0_115 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Dal, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Ba, .Lam],
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Lam],
    [.Lam, .Ha],
    [.Qaf, .Alif, .Nun, .Ta, .Waw, .Nun]
  ]
theorem v0_115_pair : verseCount .Arabic v0_115 = 56 ∧ verseTotal .Arabic v0_115 = 4545 := ⟨rfl, rfl⟩

/-- 2:117 (Pym 47, 4112). -/
def v0_116 : VerseOf .Arabic := [
    [.Ba, .Dal, .Ya, .Ain],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Dad, .Ya],
    [.Alif, .Mim, .Ra, .Alif],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Lam, .Ha],
    [.Kaf, .Nun],
    [.Fa, .Ya, .Kaf, .Waw, .Nun]
  ]
theorem v0_116_pair : verseCount .Arabic v0_116 = 47 ∧ verseTotal .Arabic v0_116 = 4112 := ⟨rfl, rfl⟩

/-- 2:118 (Pym 103, 7343). -/
def v0_117 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Lam, .Waw, .Lam, .Alif],
    [.Ya, .Kaf, .Lam, .Mim, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw],
    [.Ta, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Alif, .Ya, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Tha, .Lam],
    [.Qaf, .Waw, .Lam, .Ha, .Mim],
    [.Ta, .Shin, .Alif, .Ba, .Ha, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Qaf, .Dal],
    [.Ba, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_117_pair : verseCount .Arabic v0_117 = 103 ∧ verseTotal .Arabic v0_117 = 7343 := ⟨rfl, rfl⟩

/-- 2:119 (Pym 46, 2877). -/
def v0_118 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Ba, .Shin, .Ya, .Ra, .Alif],
    [.Waw, .Nun, .Dhal, .Ya, .Ra, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Alif, .Lam],
    [.Ain, .Nun],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_118_pair : verseCount .Arabic v0_118 = 46 ∧ verseTotal .Arabic v0_118 = 2877 := ⟨rfl, rfl⟩

/-- 2:120 (Pym 112, 7144). -/
def v0_119 : VerseOf .Arabic := [
    [.Waw, .Lam, .Nun],
    [.Ta, .Ra, .Dad, .Ya],
    [.Ain, .Nun, .Kaf],
    [.Alif, .Lam, .Ya, .Ha, .Waw, .Dal],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Nun, .Sad, .Alif, .Ra, .Ya],
    [.Hha, .Ta, .Ya],
    [.Ta, .Ta, .Ba, .Ain],
    [.Mim, .Lam, .Ta, .Ha, .Mim],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Ha, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Ta],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Waw, .Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ya, .Ra]
  ]
theorem v0_119_pair : verseCount .Arabic v0_119 = 112 ∧ verseTotal .Arabic v0_119 = 7144 := ⟨rfl, rfl⟩

/-- 2:121 (Pym 70, 4992). -/
def v0_120 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Ta, .Lam, .Waw, .Nun, .Ha],
    [.Hha, .Qaf],
    [.Ta, .Lam, .Alif, .Waw, .Ta, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_120_pair : verseCount .Arabic v0_120 = 70 ∧ verseTotal .Arabic v0_120 = 4992 := ⟨rfl, rfl⟩

/-- 2:122 (Pym 58, 4834). -/
def v0_121 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Nun, .Ain, .Mim, .Ta, .Ya],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Nun, .Ain, .Mim, .Ta],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Ya],
    [.Fa, .Dad, .Lam, .Ta, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_121_pair : verseCount .Arabic v0_121 = 58 ∧ verseTotal .Arabic v0_121 = 4834 := ⟨rfl, rfl⟩

/-- 2:123 (Pym 67, 3809). -/
def v0_122 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ya, .Waw, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Jim, .Zay, .Ya],
    [.Nun, .Fa, .Seen],
    [.Ain, .Nun],
    [.Nun, .Fa, .Seen],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Qaf, .Ba, .Lam],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ain, .Dal, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Fa, .Ain, .Ha, .Alif],
    [.Shin, .Fa, .Alif, .Ain, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_122_pair : verseCount .Arabic v0_122 = 67 ∧ verseTotal .Arabic v0_122 = 3809 := ⟨rfl, rfl⟩

/-- 2:124 (Pym 83, 6206). -/
def v0_123 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Alif, .Ba, .Ta, .Lam, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ra, .Ba, .Ha],
    [.Ba, .Kaf, .Lam, .Mim, .Alif, .Ta],
    [.Fa, .Alif, .Ta, .Mim, .Ha, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Jim, .Alif, .Ain, .Lam, .Kaf],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Mim, .Alif, .Mim, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Waw, .Mim, .Nun],
    [.Dhal, .Ra, .Ya, .Ta, .Ya],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ya, .Nun, .Alif, .Lam],
    [.Ain, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_123_pair : verseCount .Arabic v0_123 = 83 ∧ verseTotal .Arabic v0_123 = 6206 := ⟨rfl, rfl⟩

/-- 2:125 (Pym 115, 6796). -/
def v0_124 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Mim, .Tha, .Alif, .Ba, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Mim, .Qaf, .Alif, .Mim],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Mim, .Sad, .Lam, .Ya],
    [.Waw, .Ain, .Ha, .Dal, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Alif, .Nun],
    [.Tta, .Ha, .Ra, .Alif],
    [.Ba, .Ya, .Ta, .Ya],
    [.Lam, .Lam, .Tta, .Alif, .Ya, .Fa, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Ain, .Alif, .Kaf, .Fa, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Ra, .Kaf, .Ain],
    [.Alif, .Lam, .Seen, .Jim, .Waw, .Dal]
  ]
theorem v0_124_pair : verseCount .Arabic v0_124 = 115 ∧ verseTotal .Arabic v0_124 = 6796 := ⟨rfl, rfl⟩

/-- 2:126 (Pym 122, 9558). -/
def v0_125 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ra, .Ba],
    [.Alif, .Jim, .Ain, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Lam, .Dal, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Ra, .Zay, .Qaf],
    [.Alif, .Ha, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Qaf, .Alif, .Lam],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Fa, .Ra],
    [.Fa, .Alif, .Mim, .Ta, .Ain, .Ha],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Tha, .Mim],
    [.Alif, .Dad, .Tta, .Ra, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_125_pair : verseCount .Arabic v0_125 = 122 ∧ verseTotal .Arabic v0_125 = 9558 := ⟨rfl, rfl⟩

/-- 2:127 (Pym 65, 4079). -/
def v0_126 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Ya, .Ra, .Fa, .Ain],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Alif, .Lam, .Qaf, .Waw, .Alif, .Ain, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Waw, .Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ta, .Qaf, .Ba, .Lam],
    [.Mim, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_126_pair : verseCount .Arabic v0_126 = 65 ∧ verseTotal .Arabic v0_126 = 4079 := ⟨rfl, rfl⟩

/-- 2:128 (Pym 76, 4722). -/
def v0_127 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Alif, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Seen, .Lam, .Mim, .Ya, .Nun],
    [.Lam, .Kaf],
    [.Waw, .Mim, .Nun],
    [.Dhal, .Ra, .Ya, .Ta, .Nun, .Alif],
    [.Alif, .Mim, .Ha],
    [.Mim, .Seen, .Lam, .Mim, .Ha],
    [.Lam, .Kaf],
    [.Waw, .Alif, .Ra, .Nun, .Alif],
    [.Mim, .Nun, .Alif, .Seen, .Kaf, .Nun, .Alif],
    [.Waw, .Ta, .Ba],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Ta, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_127_pair : verseCount .Arabic v0_127 = 76 ∧ verseTotal .Arabic v0_127 = 4722 := ⟨rfl, rfl⟩

/-- 2:129 (Pym 81, 4051). -/
def v0_128 : VerseOf .Arabic := [
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Alif, .Ba, .Ain, .Tha],
    [.Fa, .Ya, .Ha, .Mim],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ya, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Kaf],
    [.Waw, .Ya, .Ain, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Ya, .Zay, .Kaf, .Ya, .Ha, .Mim],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ta],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_128_pair : verseCount .Arabic v0_128 = 81 ∧ verseTotal .Arabic v0_128 = 4051 := ⟨rfl, rfl⟩

/-- 2:130 (Pym 74, 4125). -/
def v0_129 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Ra, .Ghain, .Ba],
    [.Ain, .Nun],
    [.Mim, .Lam, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Seen, .Fa, .Ha],
    [.Nun, .Fa, .Seen, .Ha],
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Sad, .Tta, .Fa, .Ya, .Nun, .Alif, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Nun, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_129_pair : verseCount .Arabic v0_129 = 74 ∧ verseTotal .Arabic v0_129 = 4125 := ⟨rfl, rfl⟩

/-- 2:131 (Pym 33, 2331). -/
def v0_130 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha],
    [.Ra, .Ba, .Ha],
    [.Alif, .Seen, .Lam, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Seen, .Lam, .Mim, .Ta],
    [.Lam, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_130_pair : verseCount .Arabic v0_130 = 33 ∧ verseTotal .Arabic v0_130 = 2331 := ⟨rfl, rfl⟩

/-- 2:132 (Pym 70, 2967). -/
def v0_131 : VerseOf .Arabic := [
    [.Waw, .Waw, .Sad, .Ya],
    [.Ba, .Ha, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ba, .Nun, .Ya, .Ha],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Ya, .Alif],
    [.Ba, .Nun, .Ya],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Sad, .Tta, .Fa, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Lam, .Alif],
    [.Ta, .Mim, .Waw, .Ta, .Nun],
    [.Alif, .Lam, .Alif],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_131_pair : verseCount .Arabic v0_131 = 70 ∧ verseTotal .Arabic v0_131 = 2967 := ⟨rfl, rfl⟩

/-- 2:133 (Pym 114, 6395). -/
def v0_132 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Alif, .Dhal],
    [.Hha, .Dad, .Ra],
    [.Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ba, .Nun, .Ya, .Ha],
    [.Mim, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ya],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Nun, .Ain, .Ba, .Dal],
    [.Alif, .Lam, .Ha, .Kaf],
    [.Waw, .Alif, .Lam, .Ha],
    [.Alif, .Ba, .Alif, .Ya, .Kaf],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Waw, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Alif, .Lam, .Ha, .Alif],
    [.Waw, .Alif, .Hha, .Dal, .Alif],
    [.Waw, .Nun, .Hha, .Nun],
    [.Lam, .Ha],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_132_pair : verseCount .Arabic v0_132 = 114 ∧ verseTotal .Arabic v0_132 = 6395 := ⟨rfl, rfl⟩

/-- 2:134 (Pym 54, 3827). -/
def v0_133 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Mim, .Ha],
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Lam, .Ha, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Alif, .Lam, .Waw, .Nun],
    [.Ain, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_133_pair : verseCount .Arabic v0_133 = 54 ∧ verseTotal .Arabic v0_133 = 3827 := ⟨rfl, rfl⟩

/-- 2:135 (Pym 63, 2921). -/
def v0_134 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ha, .Waw, .Dal, .Alif],
    [.Alif, .Waw],
    [.Nun, .Sad, .Alif, .Ra, .Ya],
    [.Ta, .Ha, .Ta, .Dal, .Waw, .Alif],
    [.Qaf, .Lam],
    [.Ba, .Lam],
    [.Mim, .Lam, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_134_pair : verseCount .Arabic v0_134 = 63 ∧ verseTotal .Arabic v0_134 = 2921 := ⟨rfl, rfl⟩

/-- 2:136 (Pym 135, 4395). -/
def v0_135 : VerseOf .Arabic := [
    [.Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Waw, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Waw, .Alif, .Lam, .Alif, .Seen, .Ba, .Alif, .Tta],
    [.Waw, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ain, .Ya, .Seen, .Ya],
    [.Waw, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya],
    [.Alif, .Lam, .Nun, .Ba, .Ya, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Alif],
    [.Nun, .Fa, .Ra, .Qaf],
    [.Ba, .Ya, .Nun],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Nun, .Hha, .Nun],
    [.Lam, .Ha],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_135_pair : verseCount .Arabic v0_135 = 135 ∧ verseTotal .Arabic v0_135 = 4395 := ⟨rfl, rfl⟩

/-- 2:137 (Pym 79, 4089). -/
def v0_136 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Ha, .Ta, .Dal, .Waw, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ha, .Mim],
    [.Fa, .Ya],
    [.Shin, .Qaf, .Alif, .Qaf],
    [.Fa, .Seen, .Ya, .Kaf, .Fa, .Ya, .Kaf, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_136_pair : verseCount .Arabic v0_136 = 79 ∧ verseTotal .Arabic v0_136 = 4089 := ⟨rfl, rfl⟩

/-- 2:138 (Pym 37, 2913). -/
def v0_137 : VerseOf .Arabic := [
    [.Sad, .Ba, .Ghain, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Hha, .Seen, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Sad, .Ba, .Ghain, .Ha],
    [.Waw, .Nun, .Hha, .Nun],
    [.Lam, .Ha],
    [.Ain, .Alif, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_137_pair : verseCount .Arabic v0_137 = 37 ∧ verseTotal .Arabic v0_137 = 2913 := ⟨rfl, rfl⟩

/-- 2:139 (Pym 63, 2887). -/
def v0_138 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ta, .Hha, .Alif, .Jim, .Waw, .Nun, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ha, .Waw],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Lam, .Nun, .Alif],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Nun, .Alif],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Kaf, .Mim],
    [.Waw, .Nun, .Hha, .Nun],
    [.Lam, .Ha],
    [.Mim, .Kha, .Lam, .Sad, .Waw, .Nun]
  ]
theorem v0_138_pair : verseCount .Arabic v0_138 = 63 ∧ verseTotal .Arabic v0_138 = 2887 := ⟨rfl, rfl⟩

/-- 2:140 (Pym 127, 7153). -/
def v0_139 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Nun],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Waw, .Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Waw, .Alif, .Lam, .Alif, .Seen, .Ba, .Alif, .Tta],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ha, .Waw, .Dal, .Alif],
    [.Alif, .Waw],
    [.Nun, .Sad, .Alif, .Ra, .Ya],
    [.Qaf, .Lam],
    [.Alif, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Ain, .Lam, .Mim],
    [.Alif, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Zah, .Lam, .Mim],
    [.Mim, .Mim, .Nun],
    [.Kaf, .Ta, .Mim],
    [.Shin, .Ha, .Alif, .Dal, .Ha],
    [.Ain, .Nun, .Dal, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Alif, .Fa, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_139_pair : verseCount .Arabic v0_139 = 127 ∧ verseTotal .Arabic v0_139 = 7153 := ⟨rfl, rfl⟩

/-- 2:141 (Pym 54, 3827). -/
def v0_140 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Mim, .Ha],
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Lam, .Ha, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Alif, .Lam, .Waw, .Nun],
    [.Ain, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_140_pair : verseCount .Arabic v0_140 = 54 ∧ verseTotal .Arabic v0_140 = 3827 := ⟨rfl, rfl⟩

/-- 2:142 (Pym 89, 5638). -/
def v0_141 : VerseOf .Arabic := [
    [.Seen, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Seen, .Fa, .Ha, .Alif, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Alif],
    [.Waw, .Lam, .Alif, .Ha, .Mim],
    [.Ain, .Nun],
    [.Qaf, .Ba, .Lam, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Qaf, .Lam],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Qaf],
    [.Waw, .Alif, .Lam, .Mim, .Ghain, .Ra, .Ba],
    [.Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_141_pair : verseCount .Arabic v0_141 = 89 ∧ verseTotal .Arabic v0_141 = 5638 := ⟨rfl, rfl⟩

/-- 2:143 (Pym 196, 10178). -/
def v0_142 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Kaf, .Mim],
    [.Alif, .Mim, .Ha],
    [.Waw, .Seen, .Tta, .Alif],
    [.Lam, .Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ya, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Qaf, .Ba, .Lam, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Nun, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Lam, .Nun, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Ya, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Mim, .Mim, .Nun],
    [.Ya, .Nun, .Qaf, .Lam, .Ba],
    [.Ain, .Lam, .Ya],
    [.Ain, .Qaf, .Ba, .Ya, .Ha],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Lam, .Kaf, .Ba, .Ya, .Ra, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Dal, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Dad, .Ya, .Ain],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ra, .Alif, .Waw, .Fa],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_142_pair : verseCount .Arabic v0_142 = 196 ∧ verseTotal .Arabic v0_142 = 10178 := ⟨rfl, rfl⟩

/-- 2:144 (Pym 146, 9869). -/
def v0_143 : VerseOf .Arabic := [
    [.Qaf, .Dal],
    [.Nun, .Ra, .Ya],
    [.Ta, .Qaf, .Lam, .Ba],
    [.Waw, .Jim, .Ha, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Lam, .Nun, .Waw, .Lam, .Ya, .Nun, .Kaf],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Ta, .Ra, .Dad, .Alif, .Ha, .Alif],
    [.Fa, .Waw, .Lam],
    [.Waw, .Jim, .Ha, .Kaf],
    [.Shin, .Tta, .Ra],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Waw, .Hha, .Ya, .Tha],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Waw, .Lam, .Waw, .Alif],
    [.Waw, .Jim, .Waw, .Ha, .Kaf, .Mim],
    [.Shin, .Tta, .Ra, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Alif, .Fa, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_143_pair : verseCount .Arabic v0_143 = 146 ∧ verseTotal .Arabic v0_143 = 9869 := ⟨rfl, rfl⟩

/-- 2:145 (Pym 130, 11180). -/
def v0_144 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Ta],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ba, .Kaf, .Lam],
    [.Alif, .Ya, .Ha],
    [.Mim, .Alif],
    [.Ta, .Ba, .Ain, .Waw, .Alif],
    [.Qaf, .Ba, .Lam, .Ta, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ba, .Ta, .Alif, .Ba, .Ain],
    [.Qaf, .Ba, .Lam, .Ta, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ba, .Ta, .Alif, .Ba, .Ain],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Ba, .Ain, .Dad],
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Ta],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Kaf],
    [.Alif, .Dhal, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_144_pair : verseCount .Arabic v0_144 = 130 ∧ verseTotal .Arabic v0_144 = 11180 := ⟨rfl, rfl⟩

/-- 2:146 (Pym 73, 4285). -/
def v0_145 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ya, .Ain, .Ra, .Fa, .Waw, .Nun, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Ya, .Ain, .Ra, .Fa, .Waw, .Nun],
    [.Alif, .Ba, .Nun, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Kaf, .Ta, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ha, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_145_pair : verseCount .Arabic v0_145 = 73 ∧ verseTotal .Arabic v0_145 = 4285 := ⟨rfl, rfl⟩

/-- 2:147 (Pym 27, 1949). -/
def v0_146 : VerseOf .Arabic := [
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Mim, .Ta, .Ra, .Ya, .Nun]
  ]
theorem v0_146_pair : verseCount .Arabic v0_146 = 27 ∧ verseTotal .Arabic v0_146 = 1949 := ⟨rfl, rfl⟩

/-- 2:148 (Pym 75, 4250). -/
def v0_147 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Lam],
    [.Waw, .Jim, .Ha, .Ha],
    [.Ha, .Waw],
    [.Mim, .Waw, .Lam, .Ya, .Ha, .Alif],
    [.Fa, .Alif, .Seen, .Ta, .Ba, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Kha, .Ya, .Ra, .Alif, .Ta],
    [.Alif, .Ya, .Nun],
    [.Mim, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ya, .Alif, .Ta],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_147_pair : verseCount .Arabic v0_147 = 75 ∧ verseTotal .Arabic v0_147 = 4250 := ⟨rfl, rfl⟩

/-- 2:149 (Pym 66, 5369). -/
def v0_148 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Kha, .Ra, .Jim, .Ta],
    [.Fa, .Waw, .Lam],
    [.Waw, .Jim, .Ha, .Kaf],
    [.Shin, .Tta, .Ra],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ghain, .Alif, .Fa, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_148_pair : verseCount .Arabic v0_148 = 66 ∧ verseTotal .Arabic v0_148 = 5369 := ⟨rfl, rfl⟩

/-- 2:150 (Pym 138, 11848). -/
def v0_149 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Kha, .Ra, .Jim, .Ta],
    [.Fa, .Waw, .Lam],
    [.Waw, .Jim, .Ha, .Kaf],
    [.Shin, .Tta, .Ra],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Waw, .Hha, .Ya, .Tha],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Waw, .Lam, .Waw, .Alif],
    [.Waw, .Jim, .Waw, .Ha, .Kaf, .Mim],
    [.Shin, .Tta, .Ra, .Ha],
    [.Lam, .Ya, .Lam, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Hha, .Jim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kha, .Shin, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Kha, .Shin, .Waw, .Nun, .Ya],
    [.Waw, .Lam, .Alif, .Ta, .Mim],
    [.Nun, .Ain, .Mim, .Ta, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_149_pair : verseCount .Arabic v0_149 = 138 ∧ verseTotal .Arabic v0_149 = 11848 := ⟨rfl, rfl⟩

/-- 2:151 (Pym 87, 4378). -/
def v0_150 : VerseOf .Arabic := [
    [.Kaf, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ya, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Ya, .Zay, .Kaf, .Ya, .Kaf, .Mim],
    [.Waw, .Ya, .Ain, .Lam, .Mim, .Kaf, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Ya, .Ain, .Lam, .Mim, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_150_pair : verseCount .Arabic v0_150 = 87 ∧ verseTotal .Arabic v0_150 = 4378 := ⟨rfl, rfl⟩

/-- 2:152 (Pym 32, 3415). -/
def v0_151 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Nun, .Ya],
    [.Alif, .Dhal, .Kaf, .Ra, .Kaf, .Mim],
    [.Waw, .Alif, .Shin, .Kaf, .Ra, .Waw, .Alif],
    [.Lam, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_151_pair : verseCount .Arabic v0_151 = 32 ∧ verseTotal .Arabic v0_151 = 3415 := ⟨rfl, rfl⟩

/-- 2:153 (Pym 53, 2614). -/
def v0_152 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Seen, .Ta, .Ain, .Ya, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Sad, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_152_pair : verseCount .Arabic v0_152 = 53 ∧ verseTotal .Arabic v0_152 = 2614 := ⟨rfl, rfl⟩

/-- 2:154 (Pym 50, 3162). -/
def v0_153 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Lam, .Mim, .Nun],
    [.Ya, .Qaf, .Ta, .Lam],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Mim, .Waw, .Alif, .Ta],
    [.Ba, .Lam],
    [.Alif, .Hha, .Ya, .Alif, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Alif],
    [.Ta, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_153_pair : verseCount .Arabic v0_153 = 50 ∧ verseTotal .Arabic v0_153 = 3162 := ⟨rfl, rfl⟩

/-- 2:155 (Pym 66, 4213). -/
def v0_154 : VerseOf .Arabic := [
    [.Waw, .Lam, .Nun, .Ba, .Lam, .Waw, .Nun, .Kaf, .Mim],
    [.Ba, .Shin, .Ya, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Waw, .Fa],
    [.Waw, .Alif, .Lam, .Jim, .Waw, .Ain],
    [.Waw, .Nun, .Qaf, .Sad],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Fa, .Seen],
    [.Waw, .Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_154_pair : verseCount .Arabic v0_154 = 66 ∧ verseTotal .Arabic v0_154 = 4213 := ⟨rfl, rfl⟩

/-- 2:156 (Pym 45, 2868). -/
def v0_155 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Sad, .Alif, .Ba, .Ta, .Ha, .Mim],
    [.Mim, .Sad, .Ya, .Ba, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ra, .Alif, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_155_pair : verseCount .Arabic v0_155 = 45 ∧ verseTotal .Arabic v0_155 = 2868 := ⟨rfl, rfl⟩

/-- 2:157 (Pym 42, 1999). -/
def v0_156 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Sad, .Lam, .Waw, .Alif, .Ta],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_156_pair : verseCount .Arabic v0_156 = 42 ∧ verseTotal .Arabic v0_156 = 1999 := ⟨rfl, rfl⟩

/-- 2:158 (Pym 89, 5372). -/
def v0_157 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Sad, .Fa, .Alif],
    [.Waw, .Alif, .Lam, .Mim, .Ra, .Waw, .Ha],
    [.Mim, .Nun],
    [.Shin, .Ain, .Alif, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Nun],
    [.Hha, .Jim],
    [.Alif, .Lam, .Ba, .Ya, .Ta],
    [.Alif, .Waw],
    [.Alif, .Ain, .Ta, .Mim, .Ra],
    [.Fa, .Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Ya, .Tta, .Waw, .Fa],
    [.Ba, .Ha, .Mim, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ta, .Tta, .Waw, .Ain],
    [.Kha, .Ya, .Ra, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Alif, .Kaf, .Ra],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_157_pair : verseCount .Arabic v0_157 = 89 ∧ verseTotal .Arabic v0_157 = 5372 := ⟨rfl, rfl⟩

/-- 2:159 (Pym 91, 3965). -/
def v0_158 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kaf, .Ta, .Mim, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Ba, .Ya, .Nun, .Alif, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Lam, .Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Lam, .Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Alif, .Ain, .Nun, .Waw, .Nun]
  ]
theorem v0_158_pair : verseCount .Arabic v0_158 = 91 ∧ verseTotal .Arabic v0_158 = 3965 := ⟨rfl, rfl⟩

/-- 2:160 (Pym 57, 2948). -/
def v0_159 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Waw, .Ba, .Ya, .Nun, .Waw, .Alif],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Ta, .Waw, .Ba],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ta, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_159_pair : verseCount .Arabic v0_159 = 57 ∧ verseTotal .Arabic v0_159 = 2948 := ⟨rfl, rfl⟩

/-- 2:161 (Pym 64, 2863). -/
def v0_160 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Mim, .Alif, .Ta, .Waw, .Alif],
    [.Waw, .Ha, .Mim],
    [.Kaf, .Fa, .Alif, .Ra],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Lam, .Ain, .Nun, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_160_pair : verseCount .Arabic v0_160 = 64 ∧ verseTotal .Arabic v0_160 = 2863 := ⟨rfl, rfl⟩

/-- 2:162 (Pym 37, 3859). -/
def v0_161 : VerseOf .Arabic := [
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Alif],
    [.Ya, .Kha, .Fa, .Fa],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_161_pair : verseCount .Arabic v0_161 = 37 ∧ verseTotal .Arabic v0_161 = 3859 := ⟨rfl, rfl⟩

/-- 2:163 (Pym 35, 885). -/
def v0_162 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_162_pair : verseCount .Arabic v0_162 = 35 ∧ verseTotal .Arabic v0_162 = 885 := ⟨rfl, rfl⟩

/-- 2:164 (Pym 187, 13078). -/
def v0_163 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Kha, .Ta, .Lam, .Alif, .Fa],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ta, .Jim, .Ra, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ya, .Nun, .Fa, .Ain],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Nun],
    [.Mim, .Alif, .Alif],
    [.Fa, .Alif, .Hha, .Ya, .Alif],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Waw, .Ba, .Tha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Dal, .Alif, .Ba, .Ha],
    [.Waw, .Ta, .Sad, .Ra, .Ya, .Fa],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Waw, .Alif, .Lam, .Seen, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Seen, .Kha, .Ra],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_163_pair : verseCount .Arabic v0_163 = 187 ∧ verseTotal .Arabic v0_163 = 13078 := ⟨rfl, rfl⟩

/-- 2:165 (Pym 123, 9236). -/
def v0_164 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Ta, .Kha, .Dhal],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Dal, .Alif, .Dal, .Alif],
    [.Ya, .Hha, .Ba, .Waw, .Nun, .Ha, .Mim],
    [.Kaf, .Hha, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Shin, .Dal],
    [.Hha, .Ba, .Alif],
    [.Lam, .Lam, .Ha],
    [.Waw, .Lam, .Waw],
    [.Ya, .Ra, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Dhal],
    [.Ya, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Ha],
    [.Lam, .Lam, .Ha],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba]
  ]
theorem v0_164_pair : verseCount .Arabic v0_164 = 123 ∧ verseTotal .Arabic v0_164 = 9236 := ⟨rfl, rfl⟩

/-- 2:166 (Pym 57, 6083). -/
def v0_165 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ta, .Ba, .Ra, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Waw, .Ra, .Alif, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Ta, .Qaf, .Tta, .Ain, .Ta],
    [.Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Seen, .Ba, .Alif, .Ba]
  ]
theorem v0_165_pair : verseCount .Arabic v0_165 = 57 ∧ verseTotal .Arabic v0_165 = 6083 := ⟨rfl, rfl⟩

/-- 2:167 (Pym 96, 6873). -/
def v0_166 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Lam, .Waw],
    [.Alif, .Nun],
    [.Lam, .Nun, .Alif],
    [.Kaf, .Ra, .Ha],
    [.Fa, .Nun, .Ta, .Ba, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Ta, .Ba, .Ra, .Alif, .Waw, .Alif],
    [.Mim, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Ra, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Hha, .Seen, .Ra, .Alif, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ha, .Mim],
    [.Ba, .Kha, .Alif, .Ra, .Jim, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_166_pair : verseCount .Arabic v0_166 = 96 ∧ verseTotal .Arabic v0_166 = 6873 := ⟨rfl, rfl⟩

/-- 2:168 (Pym 68, 4183). -/
def v0_167 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Hha, .Lam, .Alif, .Lam, .Alif],
    [.Tta, .Ya, .Ba, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Kha, .Tta, .Waw, .Alif, .Ta],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Dal, .Waw],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_167_pair : verseCount .Arabic v0_167 = 68 ∧ verseTotal .Arabic v0_167 = 4183 := ⟨rfl, rfl⟩

/-- 2:169 (Pym 50, 2374). -/
def v0_168 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Seen, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Fa, .Hha, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_168_pair : verseCount .Arabic v0_168 = 50 ∧ verseTotal .Arabic v0_168 = 2374 := ⟨rfl, rfl⟩

/-- 2:170 (Pym 89, 3973). -/
def v0_169 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam],
    [.Nun, .Ta, .Ba, .Ain],
    [.Mim, .Alif],
    [.Alif, .Lam, .Fa, .Ya, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Ba, .Alif, .Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_169_pair : verseCount .Arabic v0_169 = 89 ∧ verseTotal .Arabic v0_169 = 3973 := ⟨rfl, rfl⟩

/-- 2:171 (Pym 66, 4393). -/
def v0_170 : VerseOf .Arabic := [
    [.Waw, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Nun, .Ain, .Qaf],
    [.Ba, .Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Alif],
    [.Dal, .Ain, .Alif, .Alif],
    [.Waw, .Nun, .Dal, .Alif, .Alif],
    [.Sad, .Mim],
    [.Ba, .Kaf, .Mim],
    [.Ain, .Mim, .Ya],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_170_pair : verseCount .Arabic v0_170 = 66 ∧ verseTotal .Arabic v0_170 = 4393 := ⟨rfl, rfl⟩

/-- 2:172 (Pym 62, 3654). -/
def v0_171 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Tta, .Ya, .Ba, .Alif, .Ta],
    [.Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Waw, .Alif, .Shin, .Kaf, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Ya, .Alif, .Ha],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_171_pair : verseCount .Arabic v0_171 = 62 ∧ verseTotal .Arabic v0_171 = 3654 := ⟨rfl, rfl⟩

/-- 2:173 (Pym 93, 9388). -/
def v0_172 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Hha, .Ra, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Ya, .Ta, .Ha],
    [.Waw, .Alif, .Lam, .Dal, .Mim],
    [.Waw, .Lam, .Hha, .Mim],
    [.Alif, .Lam, .Kha, .Nun, .Zay, .Ya, .Ra],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ha, .Lam],
    [.Ba, .Ha],
    [.Lam, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Nun],
    [.Alif, .Dad, .Tta, .Ra],
    [.Ghain, .Ya, .Ra],
    [.Ba, .Alif, .Ghain],
    [.Waw, .Lam, .Alif],
    [.Ain, .Alif, .Dal],
    [.Fa, .Lam, .Alif],
    [.Alif, .Tha, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_172_pair : verseCount .Arabic v0_172 = 93 ∧ verseTotal .Arabic v0_172 = 9388 := ⟨rfl, rfl⟩

/-- 2:174 (Pym 122, 6144). -/
def v0_173 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kaf, .Ta, .Mim, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Ya, .Shin, .Ta, .Ra, .Waw, .Nun],
    [.Ba, .Ha],
    [.Tha, .Mim, .Nun, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Alif],
    [.Ya, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Fa, .Ya],
    [.Ba, .Tta, .Waw, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kaf, .Lam, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Zay, .Kaf, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_173_pair : verseCount .Arabic v0_173 = 122 ∧ verseTotal .Arabic v0_173 = 6144 := ⟨rfl, rfl⟩

/-- 2:175 (Pym 61, 5734). -/
def v0_174 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Shin, .Ta, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Dad, .Lam, .Alif, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Alif, .Lam, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Fa, .Mim, .Alif],
    [.Alif, .Sad, .Ba, .Ra, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_174_pair : verseCount .Arabic v0_174 = 61 ∧ verseTotal .Arabic v0_174 = 5734 := ⟨rfl, rfl⟩

/-- 2:176 (Pym 58, 4768). -/
def v0_175 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Zay, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Fa, .Ya],
    [.Shin, .Qaf, .Alif, .Qaf],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_175_pair : verseCount .Arabic v0_175 = 58 ∧ verseTotal .Arabic v0_175 = 4768 := ⟨rfl, rfl⟩

/-- 2:177 (Pym 266, 14010) — word-decomposed (long verse). -/
def v0_176_w0 : WordOf .Arabic := [.Lam, .Ya, .Seen]
def v0_176_w1 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Ra]
def v0_176_w2 : WordOf .Arabic := [.Alif, .Nun]
def v0_176_w3 : WordOf .Arabic := [.Ta, .Waw, .Lam, .Waw, .Alif]
def v0_176_w4 : WordOf .Arabic := [.Waw, .Jim, .Waw, .Ha, .Kaf, .Mim]
def v0_176_w5 : WordOf .Arabic := [.Qaf, .Ba, .Lam]
def v0_176_w6 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Shin, .Ra, .Qaf]
def v0_176_w7 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Ghain, .Ra, .Ba]
def v0_176_w8 : WordOf .Arabic := [.Waw, .Lam, .Kaf, .Nun]
def v0_176_w9 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Ra]
def v0_176_w10 : WordOf .Arabic := [.Mim, .Nun]
def v0_176_w11 : WordOf .Arabic := [.Alif, .Mim, .Nun]
def v0_176_w12 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Lam, .Ha]
def v0_176_w13 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim]
def v0_176_w14 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kha, .Ra]
def v0_176_w15 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha]
def v0_176_w16 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_176_w17 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun]
def v0_176_w18 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Ya]
def v0_176_w19 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Alif, .Lam]
def v0_176_w20 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_176_w21 : WordOf .Arabic := [.Hha, .Ba, .Ha]
def v0_176_w22 : WordOf .Arabic := [.Dhal, .Waw, .Ya]
def v0_176_w23 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya]
def v0_176_w24 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya]
def v0_176_w25 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun]
def v0_176_w26 : WordOf .Arabic := [.Waw, .Alif, .Ba, .Nun]
def v0_176_w27 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
def v0_176_w28 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Seen, .Alif, .Ya, .Lam, .Ya, .Nun]
def v0_176_w29 : WordOf .Arabic := [.Waw, .Fa, .Ya]
def v0_176_w30 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Qaf, .Alif, .Ba]
def v0_176_w31 : WordOf .Arabic := [.Waw, .Alif, .Qaf, .Alif, .Mim]
def v0_176_w32 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha]
def v0_176_w33 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Ya]
def v0_176_w34 : WordOf .Arabic := [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha]
def v0_176_w35 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Waw, .Fa, .Waw, .Nun]
def v0_176_w36 : WordOf .Arabic := [.Ba, .Ain, .Ha, .Dal, .Ha, .Mim]
def v0_176_w37 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_176_w38 : WordOf .Arabic := [.Ain, .Alif, .Ha, .Dal, .Waw, .Alif]
def v0_176_w39 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
def v0_176_w40 : WordOf .Arabic := [.Fa, .Ya]
def v0_176_w41 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Alif, .Seen, .Alif, .Alif]
def v0_176_w42 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dad, .Ra, .Alif, .Alif]
def v0_176_w43 : WordOf .Arabic := [.Waw, .Hha, .Ya, .Nun]
def v0_176_w44 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Alif, .Seen]
def v0_176_w45 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Ya, .Kaf]
def v0_176_w46 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_176_w47 : WordOf .Arabic := [.Sad, .Dal, .Qaf, .Waw, .Alif]
def v0_176_w48 : WordOf .Arabic := [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf]
def v0_176_w49 : WordOf .Arabic := [.Ha, .Mim]
def v0_176_w50 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Ta, .Qaf, .Waw, .Nun]
def v0_176 : VerseOf .Arabic := [v0_176_w0, v0_176_w1, v0_176_w2, v0_176_w3, v0_176_w4, v0_176_w5, v0_176_w6, v0_176_w7, v0_176_w8, v0_176_w9, v0_176_w10, v0_176_w11, v0_176_w12, v0_176_w13, v0_176_w14, v0_176_w15, v0_176_w16, v0_176_w17, v0_176_w18, v0_176_w19, v0_176_w20, v0_176_w21, v0_176_w22, v0_176_w23, v0_176_w24, v0_176_w25, v0_176_w26, v0_176_w27, v0_176_w28, v0_176_w29, v0_176_w30, v0_176_w31, v0_176_w32, v0_176_w33, v0_176_w34, v0_176_w35, v0_176_w36, v0_176_w37, v0_176_w38, v0_176_w39, v0_176_w40, v0_176_w41, v0_176_w42, v0_176_w43, v0_176_w44, v0_176_w45, v0_176_w46, v0_176_w47, v0_176_w48, v0_176_w49, v0_176_w50]
theorem v0_176_pair : verseCount .Arabic v0_176 = 266 ∧ verseTotal .Arabic v0_176 = 14010 := ⟨rfl, rfl⟩

/-- 2:178 (Pym 163, 11903). -/
def v0_177 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Ta, .Ba],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Qaf, .Sad, .Alif, .Sad],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Ta, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Ra],
    [.Ba, .Alif, .Lam, .Hha, .Ra],
    [.Waw, .Alif, .Lam, .Ain, .Ba, .Dal],
    [.Ba, .Alif, .Lam, .Ain, .Ba, .Dal],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Tha, .Ya],
    [.Ba, .Alif, .Lam, .Alif, .Nun, .Tha, .Ya],
    [.Fa, .Mim, .Nun],
    [.Ain, .Fa, .Ya],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Kha, .Ya, .Ha],
    [.Shin, .Ya, .Alif],
    [.Fa, .Alif, .Ta, .Ba, .Alif, .Ain],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Alif, .Dal, .Alif, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ba, .Alif, .Hha, .Seen, .Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ta, .Kha, .Fa, .Ya, .Fa],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Fa, .Mim, .Nun],
    [.Alif, .Ain, .Ta, .Dal, .Ya],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Lam, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_177_pair : verseCount .Arabic v0_177 = 163 ∧ verseTotal .Arabic v0_177 = 11903 := ⟨rfl, rfl⟩

/-- 2:179 (Pym 39, 1793). -/
def v0_178 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Qaf, .Sad, .Alif, .Sad],
    [.Hha, .Ya, .Alif, .Ha],
    [.Ya, .Alif],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_178_pair : verseCount .Arabic v0_178 = 39 ∧ verseTotal .Arabic v0_178 = 1793 := ⟨rfl, rfl⟩

/-- 2:180 (Pym 77, 6316). -/
def v0_179 : VerseOf .Arabic := [
    [.Kaf, .Ta, .Ba],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Hha, .Dad, .Ra],
    [.Alif, .Hha, .Dal, .Kaf, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Alif, .Nun],
    [.Ta, .Ra, .Kaf],
    [.Kha, .Ya, .Ra, .Alif],
    [.Alif, .Lam, .Waw, .Sad, .Ya, .Ha],
    [.Lam, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Qaf, .Ra, .Ba, .Ya, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Hha, .Qaf, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_179_pair : verseCount .Arabic v0_179 = 77 ∧ verseTotal .Arabic v0_179 = 6316 := ⟨rfl, rfl⟩

/-- 2:181 (Pym 54, 2676). -/
def v0_180 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Ba, .Dal, .Lam, .Ha],
    [.Ba, .Ain, .Dal, .Mim, .Alif],
    [.Seen, .Mim, .Ain, .Ha],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Alif, .Tha, .Mim, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ba, .Dal, .Lam, .Waw, .Nun, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_180_pair : verseCount .Arabic v0_180 = 54 ∧ verseTotal .Arabic v0_180 = 2676 := ⟨rfl, rfl⟩

/-- 2:182 (Pym 55, 4504). -/
def v0_181 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Kha, .Alif, .Fa],
    [.Mim, .Nun],
    [.Mim, .Waw, .Sad],
    [.Jim, .Nun, .Fa, .Alif],
    [.Alif, .Waw],
    [.Alif, .Tha, .Mim, .Alif],
    [.Fa, .Alif, .Sad, .Lam, .Hha],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Alif, .Tha, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_181_pair : verseCount .Arabic v0_181 = 55 ∧ verseTotal .Arabic v0_181 = 4504 := ⟨rfl, rfl⟩

/-- 2:183 (Pym 61, 4493). -/
def v0_182 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Kaf, .Ta, .Ba],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Sad, .Ya, .Alif, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Kaf, .Ta, .Ba],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_182_pair : verseCount .Arabic v0_182 = 61 ∧ verseTotal .Arabic v0_182 = 4493 := ⟨rfl, rfl⟩

/-- 2:184 (Pym 123, 10134). -/
def v0_183 : VerseOf .Arabic := [
    [.Alif, .Ya, .Alif, .Mim, .Alif],
    [.Mim, .Ain, .Dal, .Waw, .Dal, .Alif, .Ta],
    [.Fa, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Ra, .Ya, .Dad, .Alif],
    [.Alif, .Waw],
    [.Ain, .Lam, .Ya],
    [.Seen, .Fa, .Ra],
    [.Fa, .Ain, .Dal, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Mim],
    [.Alif, .Kha, .Ra],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Tta, .Ya, .Qaf, .Waw, .Nun, .Ha],
    [.Fa, .Dal, .Ya, .Ha],
    [.Tta, .Ain, .Alif, .Mim],
    [.Mim, .Seen, .Kaf, .Ya, .Nun],
    [.Fa, .Mim, .Nun],
    [.Ta, .Tta, .Waw, .Ain],
    [.Kha, .Ya, .Ra, .Alif],
    [.Fa, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Waw, .Mim, .Waw, .Alif],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_183_pair : verseCount .Arabic v0_183 = 123 ∧ verseTotal .Arabic v0_183 = 10134 := ⟨rfl, rfl⟩

/-- 2:185 (Pym 185, 12470). -/
def v0_184 : VerseOf .Arabic := [
    [.Shin, .Ha, .Ra],
    [.Ra, .Mim, .Dad, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Zay, .Lam],
    [.Fa, .Ya, .Ha],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Ha, .Dal, .Ya],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Alif, .Lam, .Fa, .Ra, .Qaf, .Alif, .Nun],
    [.Fa, .Mim, .Nun],
    [.Shin, .Ha, .Dal],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Shin, .Ha, .Ra],
    [.Fa, .Lam, .Ya, .Sad, .Mim, .Ha],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Ra, .Ya, .Dad, .Alif],
    [.Alif, .Waw],
    [.Ain, .Lam, .Ya],
    [.Seen, .Fa, .Ra],
    [.Fa, .Ain, .Dal, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ya, .Alif, .Mim],
    [.Alif, .Kha, .Ra],
    [.Ya, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Ya, .Seen, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ra, .Ya, .Dal],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Lam, .Ain, .Seen, .Ra],
    [.Waw, .Lam, .Ta, .Kaf, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dal, .Ha],
    [.Waw, .Lam, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ha, .Dal, .Alif, .Kaf, .Mim],
    [.Waw, .Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_184_pair : verseCount .Arabic v0_184 = 185 ∧ verseTotal .Arabic v0_184 = 12470 := ⟨rfl, rfl⟩

/-- 2:186 (Pym 77, 4071). -/
def v0_185 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Seen, .Alif, .Lam, .Kaf],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Ain, .Nun, .Ya],
    [.Fa, .Alif, .Nun, .Ya],
    [.Qaf, .Ra, .Ya, .Ba],
    [.Alif, .Jim, .Ya, .Ba],
    [.Dal, .Ain, .Waw, .Ha],
    [.Alif, .Lam, .Dal, .Alif, .Ain],
    [.Alif, .Dhal, .Alif],
    [.Dal, .Ain, .Alif, .Nun],
    [.Fa, .Lam, .Ya, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Lam, .Ya],
    [.Waw, .Lam, .Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ya],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Shin, .Dal, .Waw, .Nun]
  ]
theorem v0_185_pair : verseCount .Arabic v0_185 = 77 ∧ verseTotal .Arabic v0_185 = 4071 := ⟨rfl, rfl⟩

/-- 2:187 (Pym 286, 19813) — word-decomposed (long verse). -/
def v0_186_w0 : WordOf .Arabic := [.Alif, .Hha, .Lam]
def v0_186_w1 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_186_w2 : WordOf .Arabic := [.Lam, .Ya, .Lam, .Ha]
def v0_186_w3 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Ya, .Alif, .Mim]
def v0_186_w4 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Fa, .Tha]
def v0_186_w5 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_186_w6 : WordOf .Arabic := [.Nun, .Seen, .Alif, .Ya, .Kaf, .Mim]
def v0_186_w7 : WordOf .Arabic := [.Ha, .Nun]
def v0_186_w8 : WordOf .Arabic := [.Lam, .Ba, .Alif, .Seen]
def v0_186_w9 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_186_w10 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Ta, .Mim]
def v0_186_w11 : WordOf .Arabic := [.Lam, .Ba, .Alif, .Seen]
def v0_186_w12 : WordOf .Arabic := [.Lam, .Ha, .Nun]
def v0_186_w13 : WordOf .Arabic := [.Ain, .Lam, .Mim]
def v0_186_w14 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_186_w15 : WordOf .Arabic := [.Alif, .Nun, .Kaf, .Mim]
def v0_186_w16 : WordOf .Arabic := [.Kaf, .Nun, .Ta, .Mim]
def v0_186_w17 : WordOf .Arabic := [.Ta, .Kha, .Ta, .Alif, .Nun, .Waw, .Nun]
def v0_186_w18 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim]
def v0_186_w19 : WordOf .Arabic := [.Fa, .Ta, .Alif, .Ba]
def v0_186_w20 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_186_w21 : WordOf .Arabic := [.Waw, .Ain, .Fa, .Alif]
def v0_186_w22 : WordOf .Arabic := [.Ain, .Nun, .Kaf, .Mim]
def v0_186_w23 : WordOf .Arabic := [.Fa, .Alif, .Lam, .Alif, .Nun]
def v0_186_w24 : WordOf .Arabic := [.Ba, .Alif, .Shin, .Ra, .Waw, .Ha, .Nun]
def v0_186_w25 : WordOf .Arabic := [.Waw, .Alif, .Ba, .Ta, .Ghain, .Waw, .Alif]
def v0_186_w26 : WordOf .Arabic := [.Mim, .Alif]
def v0_186_w27 : WordOf .Arabic := [.Kaf, .Ta, .Ba]
def v0_186_w28 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_186_w29 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_186_w30 : WordOf .Arabic := [.Waw, .Kaf, .Lam, .Waw, .Alif]
def v0_186_w31 : WordOf .Arabic := [.Waw, .Alif, .Shin, .Ra, .Ba, .Waw, .Alif]
def v0_186_w32 : WordOf .Arabic := [.Hha, .Ta, .Ya]
def v0_186_w33 : WordOf .Arabic := [.Ya, .Ta, .Ba, .Ya, .Nun]
def v0_186_w34 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_186_w35 : WordOf .Arabic := [.Alif, .Lam, .Kha, .Ya, .Tta]
def v0_186_w36 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ba, .Ya, .Dad]
def v0_186_w37 : WordOf .Arabic := [.Mim, .Nun]
def v0_186_w38 : WordOf .Arabic := [.Alif, .Lam, .Kha, .Ya, .Tta]
def v0_186_w39 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Seen, .Waw, .Dal]
def v0_186_w40 : WordOf .Arabic := [.Mim, .Nun]
def v0_186_w41 : WordOf .Arabic := [.Alif, .Lam, .Fa, .Jim, .Ra]
def v0_186_w42 : WordOf .Arabic := [.Tha, .Mim]
def v0_186_w43 : WordOf .Arabic := [.Alif, .Ta, .Mim, .Waw, .Alif]
def v0_186_w44 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Ya, .Alif, .Mim]
def v0_186_w45 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_186_w46 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ya, .Lam]
def v0_186_w47 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_186_w48 : WordOf .Arabic := [.Ta, .Ba, .Alif, .Shin, .Ra, .Waw, .Ha, .Nun]
def v0_186_w49 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Ta, .Mim]
def v0_186_w50 : WordOf .Arabic := [.Ain, .Alif, .Kaf, .Fa, .Waw, .Nun]
def v0_186_w51 : WordOf .Arabic := [.Fa, .Ya]
def v0_186_w52 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Seen, .Alif, .Jim, .Dal]
def v0_186_w53 : WordOf .Arabic := [.Ta, .Lam, .Kaf]
def v0_186_w54 : WordOf .Arabic := [.Hha, .Dal, .Waw, .Dal]
def v0_186_w55 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_186_w56 : WordOf .Arabic := [.Fa, .Lam, .Alif]
def v0_186_w57 : WordOf .Arabic := [.Ta, .Qaf, .Ra, .Ba, .Waw, .Ha, .Alif]
def v0_186_w58 : WordOf .Arabic := [.Kaf, .Dhal, .Lam, .Kaf]
def v0_186_w59 : WordOf .Arabic := [.Ya, .Ba, .Ya, .Nun]
def v0_186_w60 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_186_w61 : WordOf .Arabic := [.Alif, .Ya, .Alif, .Ta, .Ha]
def v0_186_w62 : WordOf .Arabic := [.Lam, .Lam, .Nun, .Alif, .Seen]
def v0_186_w63 : WordOf .Arabic := [.Lam, .Ain, .Lam, .Ha, .Mim]
def v0_186_w64 : WordOf .Arabic := [.Ya, .Ta, .Qaf, .Waw, .Nun]
def v0_186 : VerseOf .Arabic := [v0_186_w0, v0_186_w1, v0_186_w2, v0_186_w3, v0_186_w4, v0_186_w5, v0_186_w6, v0_186_w7, v0_186_w8, v0_186_w9, v0_186_w10, v0_186_w11, v0_186_w12, v0_186_w13, v0_186_w14, v0_186_w15, v0_186_w16, v0_186_w17, v0_186_w18, v0_186_w19, v0_186_w20, v0_186_w21, v0_186_w22, v0_186_w23, v0_186_w24, v0_186_w25, v0_186_w26, v0_186_w27, v0_186_w28, v0_186_w29, v0_186_w30, v0_186_w31, v0_186_w32, v0_186_w33, v0_186_w34, v0_186_w35, v0_186_w36, v0_186_w37, v0_186_w38, v0_186_w39, v0_186_w40, v0_186_w41, v0_186_w42, v0_186_w43, v0_186_w44, v0_186_w45, v0_186_w46, v0_186_w47, v0_186_w48, v0_186_w49, v0_186_w50, v0_186_w51, v0_186_w52, v0_186_w53, v0_186_w54, v0_186_w55, v0_186_w56, v0_186_w57, v0_186_w58, v0_186_w59, v0_186_w60, v0_186_w61, v0_186_w62, v0_186_w63, v0_186_w64]
theorem v0_186_pair : verseCount .Arabic v0_186 = 286 ∧ verseTotal .Arabic v0_186 = 19813 := ⟨rfl, rfl⟩

/-- 2:188 (Pym 87, 4282). -/
def v0_187 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Waw, .Ta, .Dal, .Lam, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Kaf, .Alif, .Mim],
    [.Lam, .Ta, .Alif, .Kaf, .Lam, .Waw, .Alif],
    [.Fa, .Ra, .Ya, .Qaf, .Alif],
    [.Mim, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_187_pair : verseCount .Arabic v0_187 = 87 ∧ verseTotal .Arabic v0_187 = 4282 := ⟨rfl, rfl⟩

/-- 2:189 (Pym 120, 7401). -/
def v0_188 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Alif, .Ha, .Lam, .Ha],
    [.Qaf, .Lam],
    [.Ha, .Ya],
    [.Mim, .Waw, .Alif, .Qaf, .Ya, .Ta],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Hha, .Jim],
    [.Waw, .Lam, .Ya, .Seen],
    [.Alif, .Lam, .Ba, .Ra],
    [.Ba, .Alif, .Nun],
    [.Ta, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ba, .Ya, .Waw, .Ta],
    [.Mim, .Nun],
    [.Zah, .Ha, .Waw, .Ra, .Ha, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Ba, .Ra],
    [.Mim, .Nun],
    [.Alif, .Ta, .Qaf, .Ya],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ba, .Ya, .Waw, .Ta],
    [.Mim, .Nun],
    [.Alif, .Ba, .Waw, .Alif, .Ba, .Ha, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_188_pair : verseCount .Arabic v0_188 = 120 ∧ verseTotal .Arabic v0_188 = 7401 := ⟨rfl, rfl⟩

/-- 2:190 (Pym 59, 3941). -/
def v0_189 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Ta, .Dal, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Ain, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_189_pair : verseCount .Arabic v0_189 = 59 ∧ verseTotal .Arabic v0_189 = 3941 := ⟨rfl, rfl⟩

/-- 2:191 (Pym 130, 11389). -/
def v0_190 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Ta, .Lam, .Waw, .Ha, .Mim],
    [.Hha, .Ya, .Tha],
    [.Tha, .Qaf, .Fa, .Ta, .Mim, .Waw, .Ha, .Mim],
    [.Waw, .Alif, .Kha, .Ra, .Jim, .Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Alif, .Kha, .Ra, .Jim, .Waw, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Fa, .Ta, .Nun, .Ha],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ta, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Alif, .Ta, .Lam, .Waw, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Kaf, .Mim],
    [.Fa, .Ya, .Ha],
    [.Fa, .Alif, .Nun],
    [.Qaf, .Alif, .Ta, .Lam, .Waw, .Kaf, .Mim],
    [.Fa, .Alif, .Qaf, .Ta, .Lam, .Waw, .Ha, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_190_pair : verseCount .Arabic v0_190 = 130 ∧ verseTotal .Arabic v0_190 = 11389 := ⟨rfl, rfl⟩

/-- 2:192 (Pym 24, 2335). -/
def v0_191 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Alif, .Nun, .Ta, .Ha, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_191_pair : verseCount .Arabic v0_191 = 24 ∧ verseTotal .Arabic v0_191 = 2335 := ⟨rfl, rfl⟩

/-- 2:193 (Pym 65, 4340). -/
def v0_192 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Ta, .Lam, .Waw, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Fa, .Ta, .Nun, .Ha],
    [.Waw, .Ya, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Nun, .Ta, .Ha, .Waw, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ain, .Dal, .Waw, .Alif, .Nun],
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_192_pair : verseCount .Arabic v0_192 = 65 ∧ verseTotal .Arabic v0_192 = 4340 := ⟨rfl, rfl⟩

/-- 2:194 (Pym 107, 6963). -/
def v0_193 : VerseOf .Arabic := [
    [.Alif, .Lam, .Shin, .Ha, .Ra],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Ba, .Alif, .Lam, .Shin, .Ha, .Ra],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Waw, .Alif, .Lam, .Hha, .Ra, .Mim, .Alif, .Ta],
    [.Qaf, .Sad, .Alif, .Sad],
    [.Fa, .Mim, .Nun],
    [.Alif, .Ain, .Ta, .Dal, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Alif, .Ain, .Ta, .Dal, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ba, .Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Alif, .Ain, .Ta, .Dal, .Ya],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Ain],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_193_pair : verseCount .Arabic v0_193 = 107 ∧ verseTotal .Arabic v0_193 = 6963 := ⟨rfl, rfl⟩

/-- 2:195 (Pym 66, 2213). -/
def v0_194 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Lam, .Qaf, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Dal, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ta, .Ha, .Lam, .Kaf, .Ha],
    [.Waw, .Alif, .Hha, .Seen, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_194_pair : verseCount .Arabic v0_194 = 66 ∧ verseTotal .Arabic v0_194 = 2213 := ⟨rfl, rfl⟩

/-- 2:196 (Pym 290, 20617) — word-decomposed (long verse). -/
def v0_195_w0 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Mim, .Waw, .Alif]
def v0_195_w1 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Jim]
def v0_195_w2 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Ain, .Mim, .Ra, .Ha]
def v0_195_w3 : WordOf .Arabic := [.Lam, .Lam, .Ha]
def v0_195_w4 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_195_w5 : WordOf .Arabic := [.Alif, .Hha, .Sad, .Ra, .Ta, .Mim]
def v0_195_w6 : WordOf .Arabic := [.Fa, .Mim, .Alif]
def v0_195_w7 : WordOf .Arabic := [.Alif, .Seen, .Ta, .Ya, .Seen, .Ra]
def v0_195_w8 : WordOf .Arabic := [.Mim, .Nun]
def v0_195_w9 : WordOf .Arabic := [.Alif, .Lam, .Ha, .Dal, .Ya]
def v0_195_w10 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_195_w11 : WordOf .Arabic := [.Ta, .Hha, .Lam, .Qaf, .Waw, .Alif]
def v0_195_w12 : WordOf .Arabic := [.Ra, .Alif, .Waw, .Seen, .Kaf, .Mim]
def v0_195_w13 : WordOf .Arabic := [.Hha, .Ta, .Ya]
def v0_195_w14 : WordOf .Arabic := [.Ya, .Ba, .Lam, .Ghain]
def v0_195_w15 : WordOf .Arabic := [.Alif, .Lam, .Ha, .Dal, .Ya]
def v0_195_w16 : WordOf .Arabic := [.Mim, .Hha, .Lam, .Ha]
def v0_195_w17 : WordOf .Arabic := [.Fa, .Mim, .Nun]
def v0_195_w18 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_195_w19 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_195_w20 : WordOf .Arabic := [.Mim, .Ra, .Ya, .Dad, .Alif]
def v0_195_w21 : WordOf .Arabic := [.Alif, .Waw]
def v0_195_w22 : WordOf .Arabic := [.Ba, .Ha]
def v0_195_w23 : WordOf .Arabic := [.Alif, .Dhal, .Ya]
def v0_195_w24 : WordOf .Arabic := [.Mim, .Nun]
def v0_195_w25 : WordOf .Arabic := [.Ra, .Alif, .Seen, .Ha]
def v0_195_w26 : WordOf .Arabic := [.Fa, .Fa, .Dal, .Ya, .Ha]
def v0_195_w27 : WordOf .Arabic := [.Mim, .Nun]
def v0_195_w28 : WordOf .Arabic := [.Sad, .Ya, .Alif, .Mim]
def v0_195_w29 : WordOf .Arabic := [.Alif, .Waw]
def v0_195_w30 : WordOf .Arabic := [.Sad, .Dal, .Qaf, .Ha]
def v0_195_w31 : WordOf .Arabic := [.Alif, .Waw]
def v0_195_w32 : WordOf .Arabic := [.Nun, .Seen, .Kaf]
def v0_195_w33 : WordOf .Arabic := [.Fa, .Alif, .Dhal, .Alif]
def v0_195_w34 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Ta, .Mim]
def v0_195_w35 : WordOf .Arabic := [.Fa, .Mim, .Nun]
def v0_195_w36 : WordOf .Arabic := [.Ta, .Mim, .Ta, .Ain]
def v0_195_w37 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Ain, .Mim, .Ra, .Ha]
def v0_195_w38 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_195_w39 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Jim]
def v0_195_w40 : WordOf .Arabic := [.Fa, .Mim, .Alif]
def v0_195_w41 : WordOf .Arabic := [.Alif, .Seen, .Ta, .Ya, .Seen, .Ra]
def v0_195_w42 : WordOf .Arabic := [.Mim, .Nun]
def v0_195_w43 : WordOf .Arabic := [.Alif, .Lam, .Ha, .Dal, .Ya]
def v0_195_w44 : WordOf .Arabic := [.Fa, .Mim, .Nun]
def v0_195_w45 : WordOf .Arabic := [.Lam, .Mim]
def v0_195_w46 : WordOf .Arabic := [.Ya, .Jim, .Dal]
def v0_195_w47 : WordOf .Arabic := [.Fa, .Sad, .Ya, .Alif, .Mim]
def v0_195_w48 : WordOf .Arabic := [.Tha, .Lam, .Alif, .Tha, .Ha]
def v0_195_w49 : WordOf .Arabic := [.Alif, .Ya, .Alif, .Mim]
def v0_195_w50 : WordOf .Arabic := [.Fa, .Ya]
def v0_195_w51 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Jim]
def v0_195_w52 : WordOf .Arabic := [.Waw, .Seen, .Ba, .Ain, .Ha]
def v0_195_w53 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_195_w54 : WordOf .Arabic := [.Ra, .Jim, .Ain, .Ta, .Mim]
def v0_195_w55 : WordOf .Arabic := [.Ta, .Lam, .Kaf]
def v0_195_w56 : WordOf .Arabic := [.Ain, .Shin, .Ra, .Ha]
def v0_195_w57 : WordOf .Arabic := [.Kaf, .Alif, .Mim, .Lam, .Ha]
def v0_195_w58 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_195_w59 : WordOf .Arabic := [.Lam, .Mim, .Nun]
def v0_195_w60 : WordOf .Arabic := [.Lam, .Mim]
def v0_195_w61 : WordOf .Arabic := [.Ya, .Kaf, .Nun]
def v0_195_w62 : WordOf .Arabic := [.Alif, .Ha, .Lam, .Ha]
def v0_195_w63 : WordOf .Arabic := [.Hha, .Alif, .Dad, .Ra, .Ya]
def v0_195_w64 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Seen, .Jim, .Dal]
def v0_195_w65 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim]
def v0_195_w66 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif]
def v0_195_w67 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_195_w68 : WordOf .Arabic := [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif]
def v0_195_w69 : WordOf .Arabic := [.Alif, .Nun]
def v0_195_w70 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_195_w71 : WordOf .Arabic := [.Shin, .Dal, .Ya, .Dal]
def v0_195_w72 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
def v0_195 : VerseOf .Arabic := [v0_195_w0, v0_195_w1, v0_195_w2, v0_195_w3, v0_195_w4, v0_195_w5, v0_195_w6, v0_195_w7, v0_195_w8, v0_195_w9, v0_195_w10, v0_195_w11, v0_195_w12, v0_195_w13, v0_195_w14, v0_195_w15, v0_195_w16, v0_195_w17, v0_195_w18, v0_195_w19, v0_195_w20, v0_195_w21, v0_195_w22, v0_195_w23, v0_195_w24, v0_195_w25, v0_195_w26, v0_195_w27, v0_195_w28, v0_195_w29, v0_195_w30, v0_195_w31, v0_195_w32, v0_195_w33, v0_195_w34, v0_195_w35, v0_195_w36, v0_195_w37, v0_195_w38, v0_195_w39, v0_195_w40, v0_195_w41, v0_195_w42, v0_195_w43, v0_195_w44, v0_195_w45, v0_195_w46, v0_195_w47, v0_195_w48, v0_195_w49, v0_195_w50, v0_195_w51, v0_195_w52, v0_195_w53, v0_195_w54, v0_195_w55, v0_195_w56, v0_195_w57, v0_195_w58, v0_195_w59, v0_195_w60, v0_195_w61, v0_195_w62, v0_195_w63, v0_195_w64, v0_195_w65, v0_195_w66, v0_195_w67, v0_195_w68, v0_195_w69, v0_195_w70, v0_195_w71, v0_195_w72]
theorem v0_195_pair : verseCount .Arabic v0_195 = 290 ∧ verseTotal .Arabic v0_195 = 20617 := ⟨rfl, rfl⟩

/-- 2:197 (Pym 121, 8357). -/
def v0_196 : VerseOf .Arabic := [
    [.Alif, .Lam, .Hha, .Jim],
    [.Alif, .Shin, .Ha, .Ra],
    [.Mim, .Ain, .Lam, .Waw, .Mim, .Alif, .Ta],
    [.Fa, .Mim, .Nun],
    [.Fa, .Ra, .Dad],
    [.Fa, .Ya, .Ha, .Nun],
    [.Alif, .Lam, .Hha, .Jim],
    [.Fa, .Lam, .Alif],
    [.Ra, .Fa, .Tha],
    [.Waw, .Lam, .Alif],
    [.Fa, .Seen, .Waw, .Qaf],
    [.Waw, .Lam, .Alif],
    [.Jim, .Dal, .Alif, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Jim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Ya, .Ain, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ta, .Zay, .Waw, .Dal, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Zay, .Alif, .Dal],
    [.Alif, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Nun],
    [.Ya, .Alif],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_196_pair : verseCount .Arabic v0_196 = 121 ∧ verseTotal .Arabic v0_196 = 8357 := ⟨rfl, rfl⟩

/-- 2:198 (Pym 110, 11423). -/
def v0_197 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Jim, .Nun, .Alif, .Hha],
    [.Alif, .Nun],
    [.Ta, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Fa, .Dad, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Fa, .Dad, .Ta, .Mim],
    [.Mim, .Nun],
    [.Ain, .Ra, .Fa, .Alif, .Ta],
    [.Fa, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Mim, .Shin, .Ain, .Ra],
    [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim],
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Ha, .Dal, .Alif, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Dad, .Alif, .Lam, .Ya, .Nun]
  ]
theorem v0_197_pair : verseCount .Arabic v0_197 = 110 ∧ verseTotal .Arabic v0_197 = 11423 := ⟨rfl, rfl⟩

/-- 2:199 (Pym 49, 6551). -/
def v0_198 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Fa, .Ya, .Dad, .Waw, .Alif],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Alif, .Fa, .Alif, .Dad],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_198_pair : verseCount .Arabic v0_198 = 49 ∧ verseTotal .Arabic v0_198 = 6551 := ⟨rfl, rfl⟩

/-- 2:200 (Pym 97, 9004). -/
def v0_199 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Qaf, .Dad, .Ya, .Ta, .Mim],
    [.Mim, .Nun, .Alif, .Seen, .Kaf, .Kaf, .Mim],
    [.Fa, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Dhal, .Kaf, .Ra, .Kaf, .Mim],
    [.Alif, .Ba, .Alif, .Alif, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Alif, .Shin, .Dal],
    [.Dhal, .Kaf, .Ra, .Alif],
    [.Fa, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ta, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Mim, .Nun],
    [.Kha, .Lam, .Alif, .Qaf]
  ]
theorem v0_199_pair : verseCount .Arabic v0_199 = 97 ∧ verseTotal .Arabic v0_199 = 9004 := ⟨rfl, rfl⟩

/-- 2:201 (Pym 57, 3659). -/
def v0_200 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ta, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Hha, .Seen, .Nun, .Ha],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Hha, .Seen, .Nun, .Ha],
    [.Waw, .Qaf, .Nun, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_200_pair : verseCount .Arabic v0_200 = 57 ∧ verseTotal .Arabic v0_200 = 3659 := ⟨rfl, rfl⟩

/-- 2:202 (Pym 35, 978). -/
def v0_201 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Lam, .Ha, .Mim],
    [.Nun, .Sad, .Ya, .Ba],
    [.Mim, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_201_pair : verseCount .Arabic v0_201 = 35 ∧ verseTotal .Arabic v0_201 = 978 := ⟨rfl, rfl⟩

/-- 2:203 (Pym 103, 7863). -/
def v0_202 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Mim],
    [.Mim, .Ain, .Dal, .Waw, .Dal, .Alif, .Ta],
    [.Fa, .Mim, .Nun],
    [.Ta, .Ain, .Jim, .Lam],
    [.Fa, .Ya],
    [.Ya, .Waw, .Mim, .Ya, .Nun],
    [.Fa, .Lam, .Alif],
    [.Alif, .Tha, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ta, .Alif, .Kha, .Ra],
    [.Fa, .Lam, .Alif],
    [.Alif, .Tha, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Ta, .Qaf, .Ya],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Hha, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_202_pair : verseCount .Arabic v0_202 = 103 ∧ verseTotal .Arabic v0_202 = 7863 := ⟨rfl, rfl⟩

/-- 2:204 (Pym 65, 2398). -/
def v0_203 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Ain, .Jim, .Ba, .Kaf],
    [.Qaf, .Waw, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Ya, .Shin, .Ha, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Ba, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dal],
    [.Alif, .Lam, .Kha, .Sad, .Alif, .Mim]
  ]
theorem v0_203_pair : verseCount .Arabic v0_203 = 65 ∧ verseTotal .Arabic v0_203 = 2398 := ⟨rfl, rfl⟩

/-- 2:205 (Pym 59, 3982). -/
def v0_204 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Waw, .Lam, .Ya],
    [.Seen, .Ain, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Ya, .Fa, .Seen, .Dal],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ya, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Hha, .Ra, .Tha],
    [.Waw, .Alif, .Lam, .Nun, .Seen, .Lam],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Fa, .Seen, .Alif, .Dal]
  ]
theorem v0_204_pair : verseCount .Arabic v0_204 = 59 ∧ verseTotal .Arabic v0_204 = 3982 := ⟨rfl, rfl⟩

/-- 2:206 (Pym 52, 4285). -/
def v0_205 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha],
    [.Alif, .Ta, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Kha, .Dhal, .Ta, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ha],
    [.Ba, .Alif, .Lam, .Alif, .Tha, .Mim],
    [.Fa, .Hha, .Seen, .Ba, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Waw, .Lam, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Ha, .Alif, .Dal]
  ]
theorem v0_205_pair : verseCount .Arabic v0_205 = 52 ∧ verseTotal .Arabic v0_205 = 4285 := ⟨rfl, rfl⟩

/-- 2:207 (Pym 49, 4424). -/
def v0_206 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Mim, .Nun],
    [.Ya, .Shin, .Ra, .Ya],
    [.Nun, .Fa, .Seen, .Ha],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Mim, .Ra, .Dad, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ra, .Alif, .Waw, .Fa],
    [.Ba, .Alif, .Lam, .Ain, .Ba, .Alif, .Dal]
  ]
theorem v0_206_pair : verseCount .Arabic v0_206 = 49 ∧ verseTotal .Arabic v0_206 = 4424 := ⟨rfl, rfl⟩

/-- 2:208 (Pym 67, 4577). -/
def v0_207 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Lam, .Mim],
    [.Kaf, .Alif, .Fa, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Kha, .Tta, .Waw, .Alif, .Ta],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Ain, .Dal, .Waw],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_207_pair : verseCount .Arabic v0_207 = 67 ∧ verseTotal .Arabic v0_207 = 4577 := ⟨rfl, rfl⟩

/-- 2:209 (Pym 49, 2321). -/
def v0_208 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Zay, .Lam, .Lam, .Ta, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Kaf, .Mim],
    [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_208_pair : verseCount .Arabic v0_208 = 49 ∧ verseTotal .Arabic v0_208 = 2321 := ⟨rfl, rfl⟩

/-- 2:210 (Pym 72, 6513). -/
def v0_209 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Zah, .Lam, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Mim, .Alif, .Mim],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Qaf, .Dad, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_209_pair : verseCount .Arabic v0_209 = 72 ∧ verseTotal .Arabic v0_209 = 6513 := ⟨rfl, rfl⟩

/-- 2:211 (Pym 74, 2913). -/
def v0_210 : VerseOf .Arabic := [
    [.Seen, .Lam],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Kaf, .Mim],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Ya, .Ha],
    [.Ba, .Ya, .Nun, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ba, .Dal, .Lam],
    [.Nun, .Ain, .Mim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ta, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_210_pair : verseCount .Arabic v0_210 = 74 ∧ verseTotal .Arabic v0_210 = 2913 := ⟨rfl, rfl⟩

/-- 2:212 (Pym 93, 7109). -/
def v0_211 : VerseOf .Arabic := [
    [.Zay, .Ya, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Ya, .Seen, .Kha, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Fa, .Waw, .Qaf, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Zay, .Qaf],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_211_pair : verseCount .Arabic v0_211 = 93 ∧ verseTotal .Arabic v0_211 = 7109 := ⟨rfl, rfl⟩

/-- 2:213 (Pym 214, 14896) — word-decomposed (long verse). -/
def v0_212_w0 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_212_w1 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Alif, .Seen]
def v0_212_w2 : WordOf .Arabic := [.Alif, .Mim, .Ha]
def v0_212_w3 : WordOf .Arabic := [.Waw, .Alif, .Hha, .Dal, .Ha]
def v0_212_w4 : WordOf .Arabic := [.Fa, .Ba, .Ain, .Tha]
def v0_212_w5 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_212_w6 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Ba, .Ya, .Ya, .Nun]
def v0_212_w7 : WordOf .Arabic := [.Mim, .Ba, .Shin, .Ra, .Ya, .Nun]
def v0_212_w8 : WordOf .Arabic := [.Waw, .Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
def v0_212_w9 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Zay, .Lam]
def v0_212_w10 : WordOf .Arabic := [.Mim, .Ain, .Ha, .Mim]
def v0_212_w11 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_212_w12 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Hha, .Qaf]
def v0_212_w13 : WordOf .Arabic := [.Lam, .Ya, .Hha, .Kaf, .Mim]
def v0_212_w14 : WordOf .Arabic := [.Ba, .Ya, .Nun]
def v0_212_w15 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Alif, .Seen]
def v0_212_w16 : WordOf .Arabic := [.Fa, .Ya, .Mim, .Alif]
def v0_212_w17 : WordOf .Arabic := [.Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif]
def v0_212_w18 : WordOf .Arabic := [.Fa, .Ya, .Ha]
def v0_212_w19 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_212_w20 : WordOf .Arabic := [.Alif, .Kha, .Ta, .Lam, .Fa]
def v0_212_w21 : WordOf .Arabic := [.Fa, .Ya, .Ha]
def v0_212_w22 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_212_w23 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_212_w24 : WordOf .Arabic := [.Alif, .Waw, .Ta, .Waw, .Ha]
def v0_212_w25 : WordOf .Arabic := [.Mim, .Nun]
def v0_212_w26 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_212_w27 : WordOf .Arabic := [.Mim, .Alif]
def v0_212_w28 : WordOf .Arabic := [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim]
def v0_212_w29 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta]
def v0_212_w30 : WordOf .Arabic := [.Ba, .Ghain, .Ya, .Alif]
def v0_212_w31 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Ha, .Mim]
def v0_212_w32 : WordOf .Arabic := [.Fa, .Ha, .Dal, .Ya]
def v0_212_w33 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_212_w34 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_212_w35 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_212_w36 : WordOf .Arabic := [.Lam, .Mim, .Alif]
def v0_212_w37 : WordOf .Arabic := [.Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif]
def v0_212_w38 : WordOf .Arabic := [.Fa, .Ya, .Ha]
def v0_212_w39 : WordOf .Arabic := [.Mim, .Nun]
def v0_212_w40 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_212_w41 : WordOf .Arabic := [.Ba, .Alif, .Dhal, .Nun, .Ha]
def v0_212_w42 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_212_w43 : WordOf .Arabic := [.Ya, .Ha, .Dal, .Ya]
def v0_212_w44 : WordOf .Arabic := [.Mim, .Nun]
def v0_212_w45 : WordOf .Arabic := [.Ya, .Shin, .Alif, .Alif]
def v0_212_w46 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_212_w47 : WordOf .Arabic := [.Sad, .Ra, .Alif, .Tta]
def v0_212_w48 : WordOf .Arabic := [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
def v0_212 : VerseOf .Arabic := [v0_212_w0, v0_212_w1, v0_212_w2, v0_212_w3, v0_212_w4, v0_212_w5, v0_212_w6, v0_212_w7, v0_212_w8, v0_212_w9, v0_212_w10, v0_212_w11, v0_212_w12, v0_212_w13, v0_212_w14, v0_212_w15, v0_212_w16, v0_212_w17, v0_212_w18, v0_212_w19, v0_212_w20, v0_212_w21, v0_212_w22, v0_212_w23, v0_212_w24, v0_212_w25, v0_212_w26, v0_212_w27, v0_212_w28, v0_212_w29, v0_212_w30, v0_212_w31, v0_212_w32, v0_212_w33, v0_212_w34, v0_212_w35, v0_212_w36, v0_212_w37, v0_212_w38, v0_212_w39, v0_212_w40, v0_212_w41, v0_212_w42, v0_212_w43, v0_212_w44, v0_212_w45, v0_212_w46, v0_212_w47, v0_212_w48]
theorem v0_212_pair : verseCount .Arabic v0_212 = 214 ∧ verseTotal .Arabic v0_212 = 14896 := ⟨rfl, rfl⟩

/-- 2:214 (Pym 127, 9885). -/
def v0_213 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Hha, .Seen, .Ba, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ta, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Lam, .Mim, .Alif],
    [.Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Mim, .Seen, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ba, .Alif, .Seen, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Dad, .Ra, .Alif, .Alif],
    [.Waw, .Zay, .Lam, .Zay, .Lam, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Ha],
    [.Mim, .Ta, .Ya],
    [.Nun, .Sad, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Nun, .Sad, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ra, .Ya, .Ba]
  ]
theorem v0_213_pair : verseCount .Arabic v0_213 = 127 ∧ verseTotal .Arabic v0_213 = 9885 := ⟨rfl, rfl⟩

/-- 2:215 (Pym 104, 6394). -/
def v0_214 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Qaf, .Lam],
    [.Mim, .Alif],
    [.Alif, .Nun, .Fa, .Qaf, .Ta, .Mim],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Fa, .Lam, .Lam, .Waw, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Qaf, .Ra, .Ba, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Ba, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Waw, .Mim, .Alif],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_214_pair : verseCount .Arabic v0_214 = 104 ∧ verseTotal .Arabic v0_214 = 6394 := ⟨rfl, rfl⟩

/-- 2:216 (Pym 93, 6441). -/
def v0_215 : VerseOf .Arabic := [
    [.Kaf, .Ta, .Ba],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Qaf, .Ta, .Alif, .Lam],
    [.Waw, .Ha, .Waw],
    [.Kaf, .Ra, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Ra, .Ha, .Waw, .Alif],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ta, .Hha, .Ba, .Waw, .Alif],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Shin, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_215_pair : verseCount .Arabic v0_215 = 93 ∧ verseTotal .Arabic v0_215 = 6441 := ⟨rfl, rfl⟩

/-- 2:217 (Pym 247, 13969) — word-decomposed (long verse). -/
def v0_216_w0 : WordOf .Arabic := [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf]
def v0_216_w1 : WordOf .Arabic := [.Ain, .Nun]
def v0_216_w2 : WordOf .Arabic := [.Alif, .Lam, .Shin, .Ha, .Ra]
def v0_216_w3 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim]
def v0_216_w4 : WordOf .Arabic := [.Qaf, .Ta, .Alif, .Lam]
def v0_216_w5 : WordOf .Arabic := [.Fa, .Ya, .Ha]
def v0_216_w6 : WordOf .Arabic := [.Qaf, .Lam]
def v0_216_w7 : WordOf .Arabic := [.Qaf, .Ta, .Alif, .Lam]
def v0_216_w8 : WordOf .Arabic := [.Fa, .Ya, .Ha]
def v0_216_w9 : WordOf .Arabic := [.Kaf, .Ba, .Ya, .Ra]
def v0_216_w10 : WordOf .Arabic := [.Waw, .Sad, .Dal]
def v0_216_w11 : WordOf .Arabic := [.Ain, .Nun]
def v0_216_w12 : WordOf .Arabic := [.Seen, .Ba, .Ya, .Lam]
def v0_216_w13 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_216_w14 : WordOf .Arabic := [.Waw, .Kaf, .Fa, .Ra]
def v0_216_w15 : WordOf .Arabic := [.Ba, .Ha]
def v0_216_w16 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Mim, .Seen, .Jim, .Dal]
def v0_216_w17 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Ra, .Alif, .Mim]
def v0_216_w18 : WordOf .Arabic := [.Waw, .Alif, .Kha, .Ra, .Alif, .Jim]
def v0_216_w19 : WordOf .Arabic := [.Alif, .Ha, .Lam, .Ha]
def v0_216_w20 : WordOf .Arabic := [.Mim, .Nun, .Ha]
def v0_216_w21 : WordOf .Arabic := [.Alif, .Kaf, .Ba, .Ra]
def v0_216_w22 : WordOf .Arabic := [.Ain, .Nun, .Dal]
def v0_216_w23 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_216_w24 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Fa, .Ta, .Nun, .Ha]
def v0_216_w25 : WordOf .Arabic := [.Alif, .Kaf, .Ba, .Ra]
def v0_216_w26 : WordOf .Arabic := [.Mim, .Nun]
def v0_216_w27 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ta, .Lam]
def v0_216_w28 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_216_w29 : WordOf .Arabic := [.Ya, .Zay, .Alif, .Lam, .Waw, .Nun]
def v0_216_w30 : WordOf .Arabic := [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun, .Kaf, .Mim]
def v0_216_w31 : WordOf .Arabic := [.Hha, .Ta, .Ya]
def v0_216_w32 : WordOf .Arabic := [.Ya, .Ra, .Dal, .Waw, .Kaf, .Mim]
def v0_216_w33 : WordOf .Arabic := [.Ain, .Nun]
def v0_216_w34 : WordOf .Arabic := [.Dal, .Ya, .Nun, .Kaf, .Mim]
def v0_216_w35 : WordOf .Arabic := [.Alif, .Nun]
def v0_216_w36 : WordOf .Arabic := [.Alif, .Seen, .Ta, .Tta, .Alif, .Ain, .Waw, .Alif]
def v0_216_w37 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_216_w38 : WordOf .Arabic := [.Ya, .Ra, .Ta, .Dal, .Dal]
def v0_216_w39 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_216_w40 : WordOf .Arabic := [.Ain, .Nun]
def v0_216_w41 : WordOf .Arabic := [.Dal, .Ya, .Nun, .Ha]
def v0_216_w42 : WordOf .Arabic := [.Fa, .Ya, .Mim, .Ta]
def v0_216_w43 : WordOf .Arabic := [.Waw, .Ha, .Waw]
def v0_216_w44 : WordOf .Arabic := [.Kaf, .Alif, .Fa, .Ra]
def v0_216_w45 : WordOf .Arabic := [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf]
def v0_216_w46 : WordOf .Arabic := [.Hha, .Ba, .Tta, .Ta]
def v0_216_w47 : WordOf .Arabic := [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim]
def v0_216_w48 : WordOf .Arabic := [.Fa, .Ya]
def v0_216_w49 : WordOf .Arabic := [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif]
def v0_216_w50 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha]
def v0_216_w51 : WordOf .Arabic := [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf]
def v0_216_w52 : WordOf .Arabic := [.Alif, .Sad, .Hha, .Alif, .Ba]
def v0_216_w53 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Alif, .Ra]
def v0_216_w54 : WordOf .Arabic := [.Ha, .Mim]
def v0_216_w55 : WordOf .Arabic := [.Fa, .Ya, .Ha, .Alif]
def v0_216_w56 : WordOf .Arabic := [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
def v0_216 : VerseOf .Arabic := [v0_216_w0, v0_216_w1, v0_216_w2, v0_216_w3, v0_216_w4, v0_216_w5, v0_216_w6, v0_216_w7, v0_216_w8, v0_216_w9, v0_216_w10, v0_216_w11, v0_216_w12, v0_216_w13, v0_216_w14, v0_216_w15, v0_216_w16, v0_216_w17, v0_216_w18, v0_216_w19, v0_216_w20, v0_216_w21, v0_216_w22, v0_216_w23, v0_216_w24, v0_216_w25, v0_216_w26, v0_216_w27, v0_216_w28, v0_216_w29, v0_216_w30, v0_216_w31, v0_216_w32, v0_216_w33, v0_216_w34, v0_216_w35, v0_216_w36, v0_216_w37, v0_216_w38, v0_216_w39, v0_216_w40, v0_216_w41, v0_216_w42, v0_216_w43, v0_216_w44, v0_216_w45, v0_216_w46, v0_216_w47, v0_216_w48, v0_216_w49, v0_216_w50, v0_216_w51, v0_216_w52, v0_216_w53, v0_216_w54, v0_216_w55, v0_216_w56]
theorem v0_216_pair : verseCount .Arabic v0_216 = 247 ∧ verseTotal .Arabic v0_216 = 13969 := ⟨rfl, rfl⟩

/-- 2:218 (Pym 72, 4903). -/
def v0_217 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Alif, .Jim, .Ra, .Waw, .Alif],
    [.Waw, .Jim, .Alif, .Ha, .Dal, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Ra, .Hha, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_217_pair : verseCount .Arabic v0_217 = 72 ∧ verseTotal .Arabic v0_217 = 4903 := ⟨rfl, rfl⟩

/-- 2:219 (Pym 123, 8449). -/
def v0_218 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Kha, .Mim, .Ra],
    [.Waw, .Alif, .Lam, .Mim, .Ya, .Seen, .Ra],
    [.Qaf, .Lam],
    [.Fa, .Ya, .Ha, .Mim, .Alif],
    [.Alif, .Tha, .Mim],
    [.Kaf, .Ba, .Ya, .Ra],
    [.Waw, .Mim, .Nun, .Alif, .Fa, .Ain],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Tha, .Mim, .Ha, .Mim, .Alif],
    [.Alif, .Kaf, .Ba, .Ra],
    [.Mim, .Nun],
    [.Nun, .Fa, .Ain, .Ha, .Mim, .Alif],
    [.Waw, .Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Qaf, .Lam],
    [.Alif, .Lam, .Ain, .Fa, .Waw],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_218_pair : verseCount .Arabic v0_218 = 123 ∧ verseTotal .Arabic v0_218 = 8449 := ⟨rfl, rfl⟩

/-- 2:220 (Pym 118, 6951). -/
def v0_219 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Qaf, .Lam],
    [.Alif, .Sad, .Lam, .Alif, .Hha],
    [.Lam, .Ha, .Mim],
    [.Kha, .Ya, .Ra],
    [.Waw, .Alif, .Nun],
    [.Ta, .Kha, .Alif, .Lam, .Tta, .Waw, .Ha, .Mim],
    [.Fa, .Alif, .Kha, .Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Sad, .Lam, .Hha],
    [.Waw, .Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif, .Ain, .Nun, .Ta, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_219_pair : verseCount .Arabic v0_219 = 118 ∧ verseTotal .Arabic v0_219 = 6951 := ⟨rfl, rfl⟩

/-- 2:221 (Pym 182, 13063). -/
def v0_220 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Kaf, .Hha, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Alif, .Ta],
    [.Hha, .Ta, .Ya],
    [.Ya, .Waw, .Mim, .Nun],
    [.Waw, .Lam, .Alif, .Mim, .Ha],
    [.Mim, .Waw, .Mim, .Nun, .Ha],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Mim, .Shin, .Ra, .Kaf, .Ha],
    [.Waw, .Lam, .Waw],
    [.Alif, .Ain, .Jim, .Ba, .Ta, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Kaf, .Hha, .Waw, .Alif],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun],
    [.Hha, .Ta, .Ya],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Lam, .Ain, .Ba, .Dal],
    [.Mim, .Waw, .Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Mim, .Shin, .Ra, .Kaf],
    [.Waw, .Lam, .Waw],
    [.Alif, .Ain, .Jim, .Ba, .Kaf, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dal, .Ain, .Waw],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Ba, .Alif, .Dhal, .Nun, .Ha],
    [.Waw, .Ya, .Ba, .Ya, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_220_pair : verseCount .Arabic v0_220 = 182 ∧ verseTotal .Arabic v0_220 = 13063 := ⟨rfl, rfl⟩

/-- 2:222 (Pym 122, 9624). -/
def v0_221 : VerseOf .Arabic := [
    [.Waw, .Ya, .Seen, .Alif, .Lam, .Waw, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Ya, .Dad],
    [.Qaf, .Lam],
    [.Ha, .Waw],
    [.Alif, .Dhal, .Ya],
    [.Fa, .Alif, .Ain, .Ta, .Zay, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Ya, .Dad],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ra, .Ba, .Waw, .Ha, .Nun],
    [.Hha, .Ta, .Ya],
    [.Ya, .Tta, .Ha, .Ra, .Nun],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ta, .Tta, .Ha, .Ra, .Nun],
    [.Fa, .Alif, .Ta, .Waw, .Ha, .Nun],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Ta, .Waw, .Alif, .Ba, .Ya, .Nun],
    [.Waw, .Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Ta, .Tta, .Ha, .Ra, .Ya, .Nun]
  ]
theorem v0_221_pair : verseCount .Arabic v0_221 = 122 ∧ verseTotal .Arabic v0_221 = 9624 := ⟨rfl, rfl⟩

/-- 2:223 (Pym 81, 5242). -/
def v0_222 : VerseOf .Arabic := [
    [.Nun, .Seen, .Alif, .Waw, .Kaf, .Mim],
    [.Hha, .Ra, .Tha],
    [.Lam, .Kaf, .Mim],
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Hha, .Ra, .Tha, .Kaf, .Mim],
    [.Alif, .Nun, .Ya],
    [.Shin, .Ya, .Ta, .Mim],
    [.Waw, .Qaf, .Dal, .Mim, .Waw, .Alif],
    [.Lam, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Mim, .Lam, .Alif, .Qaf, .Waw, .Ha],
    [.Waw, .Ba, .Shin, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_222_pair : verseCount .Arabic v0_222 = 81 ∧ verseTotal .Arabic v0_222 = 5242 := ⟨rfl, rfl⟩

/-- 2:224 (Pym 66, 4600). -/
def v0_223 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Ra, .Dad, .Ha],
    [.Lam, .Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ta, .Ta, .Qaf, .Waw, .Alif],
    [.Waw, .Ta, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_223_pair : verseCount .Arabic v0_223 = 66 ∧ verseTotal .Arabic v0_223 = 4600 := ⟨rfl, rfl⟩

/-- 2:225 (Pym 65, 6447). -/
def v0_224 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Waw, .Alif, .Kha, .Dhal, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Lam, .Ghain, .Waw],
    [.Fa, .Ya],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ya, .Waw, .Alif, .Kha, .Dhal, .Kaf, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Hha, .Lam, .Ya, .Mim]
  ]
theorem v0_224_pair : verseCount .Arabic v0_224 = 65 ∧ verseTotal .Arabic v0_224 = 6447 := ⟨rfl, rfl⟩

/-- 2:226 (Pym 54, 4615). -/
def v0_225 : VerseOf .Arabic := [
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Nun],
    [.Nun, .Seen, .Alif, .Ya, .Ha, .Mim],
    [.Ta, .Ra, .Ba, .Sad],
    [.Alif, .Ra, .Ba, .Ain, .Ha],
    [.Alif, .Shin, .Ha, .Ra],
    [.Fa, .Alif, .Nun],
    [.Fa, .Alif, .Alif, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_225_pair : verseCount .Arabic v0_225 = 54 ∧ verseTotal .Arabic v0_225 = 4615 := ⟨rfl, rfl⟩

/-- 2:227 (Pym 29, 879). -/
def v0_226 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ain, .Zay, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Tta, .Lam, .Alif, .Qaf],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_226_pair : verseCount .Arabic v0_226 = 29 ∧ verseTotal .Arabic v0_226 = 879 := ⟨rfl, rfl⟩

/-- 2:228 (Pym 177, 11244). -/
def v0_227 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Mim, .Tta, .Lam, .Qaf, .Alif, .Ta],
    [.Ya, .Ta, .Ra, .Ba, .Sad, .Nun],
    [.Ba, .Alif, .Nun, .Fa, .Seen, .Ha, .Nun],
    [.Tha, .Lam, .Alif, .Tha, .Ha],
    [.Qaf, .Ra, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Lam],
    [.Lam, .Ha, .Nun],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Ta, .Mim, .Nun],
    [.Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya],
    [.Alif, .Ra, .Hha, .Alif, .Mim, .Ha, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Ba, .Ain, .Waw, .Lam, .Ta, .Ha, .Nun],
    [.Alif, .Hha, .Qaf],
    [.Ba, .Ra, .Dal, .Ha, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Nun],
    [.Alif, .Ra, .Alif, .Dal, .Waw, .Alif],
    [.Alif, .Sad, .Lam, .Alif, .Hha, .Alif],
    [.Waw, .Lam, .Ha, .Nun],
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Lam, .Lam, .Ra, .Jim, .Alif, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Dal, .Ra, .Jim, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_227_pair : verseCount .Arabic v0_227 = 177 ∧ verseTotal .Arabic v0_227 = 11244 := ⟨rfl, rfl⟩

/-- 2:229 (Pym 193, 12910). -/
def v0_228 : VerseOf .Arabic := [
    [.Alif, .Lam, .Tta, .Lam, .Alif, .Qaf],
    [.Mim, .Ra, .Ta, .Alif, .Nun],
    [.Fa, .Alif, .Mim, .Seen, .Alif, .Kaf],
    [.Ba, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Alif, .Waw],
    [.Ta, .Seen, .Ra, .Ya, .Hha],
    [.Ba, .Alif, .Hha, .Seen, .Alif, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Alif, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Alif, .Ta, .Ya, .Ta, .Mim, .Waw, .Ha, .Nun],
    [.Shin, .Ya, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Kha, .Alif, .Fa, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ya, .Qaf, .Ya, .Mim, .Alif],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Kha, .Fa, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ya, .Qaf, .Ya, .Mim, .Alif],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Ha, .Mim, .Alif],
    [.Fa, .Ya, .Mim, .Alif],
    [.Alif, .Fa, .Ta, .Dal, .Ta],
    [.Ba, .Ha],
    [.Ta, .Lam, .Kaf],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ta, .Ain, .Ta, .Dal, .Waw, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Ain, .Dal],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_228_pair : verseCount .Arabic v0_228 = 193 ∧ verseTotal .Arabic v0_228 = 12910 := ⟨rfl, rfl⟩

/-- 2:230 (Pym 114, 6801). -/
def v0_229 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Tta, .Lam, .Qaf, .Ha, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Hha, .Lam],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Hha, .Ta, .Ya],
    [.Ta, .Nun, .Kaf, .Hha],
    [.Zay, .Waw, .Jim, .Alif],
    [.Ghain, .Ya, .Ra, .Ha],
    [.Fa, .Alif, .Nun],
    [.Tta, .Lam, .Qaf, .Ha, .Alif],
    [.Fa, .Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Ha, .Mim, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ta, .Ra, .Alif, .Jim, .Ain, .Alif],
    [.Alif, .Nun],
    [.Zah, .Nun, .Alif],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Ya, .Mim, .Alif],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ta, .Lam, .Kaf],
    [.Hha, .Dal, .Waw, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Ya, .Nun, .Ha, .Alif],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_229_pair : verseCount .Arabic v0_229 = 114 ∧ verseTotal .Arabic v0_229 = 6801 := ⟨rfl, rfl⟩

/-- 2:231 (Pym 203, 16932) — word-decomposed (long verse). -/
def v0_230_w0 : WordOf .Arabic := [.Waw, .Alif, .Dhal, .Alif]
def v0_230_w1 : WordOf .Arabic := [.Tta, .Lam, .Qaf, .Ta, .Mim]
def v0_230_w2 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif]
def v0_230_w3 : WordOf .Arabic := [.Fa, .Ba, .Lam, .Ghain, .Nun]
def v0_230_w4 : WordOf .Arabic := [.Alif, .Jim, .Lam, .Ha, .Nun]
def v0_230_w5 : WordOf .Arabic := [.Fa, .Alif, .Mim, .Seen, .Kaf, .Waw, .Ha, .Nun]
def v0_230_w6 : WordOf .Arabic := [.Ba, .Mim, .Ain, .Ra, .Waw, .Fa]
def v0_230_w7 : WordOf .Arabic := [.Alif, .Waw]
def v0_230_w8 : WordOf .Arabic := [.Seen, .Ra, .Hha, .Waw, .Ha, .Nun]
def v0_230_w9 : WordOf .Arabic := [.Ba, .Mim, .Ain, .Ra, .Waw, .Fa]
def v0_230_w10 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_230_w11 : WordOf .Arabic := [.Ta, .Mim, .Seen, .Kaf, .Waw, .Ha, .Nun]
def v0_230_w12 : WordOf .Arabic := [.Dad, .Ra, .Alif, .Ra, .Alif]
def v0_230_w13 : WordOf .Arabic := [.Lam, .Ta, .Ain, .Ta, .Dal, .Waw, .Alif]
def v0_230_w14 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_230_w15 : WordOf .Arabic := [.Ya, .Fa, .Ain, .Lam]
def v0_230_w16 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_230_w17 : WordOf .Arabic := [.Fa, .Qaf, .Dal]
def v0_230_w18 : WordOf .Arabic := [.Zah, .Lam, .Mim]
def v0_230_w19 : WordOf .Arabic := [.Nun, .Fa, .Seen, .Ha]
def v0_230_w20 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_230_w21 : WordOf .Arabic := [.Ta, .Ta, .Kha, .Dhal, .Waw, .Alif]
def v0_230_w22 : WordOf .Arabic := [.Alif, .Ya, .Alif, .Ta]
def v0_230_w23 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_230_w24 : WordOf .Arabic := [.Ha, .Zay, .Waw, .Alif]
def v0_230_w25 : WordOf .Arabic := [.Waw, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif]
def v0_230_w26 : WordOf .Arabic := [.Nun, .Ain, .Mim, .Ta]
def v0_230_w27 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_230_w28 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_230_w29 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_230_w30 : WordOf .Arabic := [.Alif, .Nun, .Zay, .Lam]
def v0_230_w31 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_230_w32 : WordOf .Arabic := [.Mim, .Nun]
def v0_230_w33 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_230_w34 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha]
def v0_230_w35 : WordOf .Arabic := [.Ya, .Ain, .Zah, .Kaf, .Mim]
def v0_230_w36 : WordOf .Arabic := [.Ba, .Ha]
def v0_230_w37 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif]
def v0_230_w38 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_230_w39 : WordOf .Arabic := [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif]
def v0_230_w40 : WordOf .Arabic := [.Alif, .Nun]
def v0_230_w41 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_230_w42 : WordOf .Arabic := [.Ba, .Kaf, .Lam]
def v0_230_w43 : WordOf .Arabic := [.Shin, .Ya, .Alif]
def v0_230_w44 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim]
def v0_230 : VerseOf .Arabic := [v0_230_w0, v0_230_w1, v0_230_w2, v0_230_w3, v0_230_w4, v0_230_w5, v0_230_w6, v0_230_w7, v0_230_w8, v0_230_w9, v0_230_w10, v0_230_w11, v0_230_w12, v0_230_w13, v0_230_w14, v0_230_w15, v0_230_w16, v0_230_w17, v0_230_w18, v0_230_w19, v0_230_w20, v0_230_w21, v0_230_w22, v0_230_w23, v0_230_w24, v0_230_w25, v0_230_w26, v0_230_w27, v0_230_w28, v0_230_w29, v0_230_w30, v0_230_w31, v0_230_w32, v0_230_w33, v0_230_w34, v0_230_w35, v0_230_w36, v0_230_w37, v0_230_w38, v0_230_w39, v0_230_w40, v0_230_w41, v0_230_w42, v0_230_w43, v0_230_w44]
theorem v0_230_pair : verseCount .Arabic v0_230 = 203 ∧ verseTotal .Arabic v0_230 = 16932 := ⟨rfl, rfl⟩

/-- 2:232 (Pym 147, 12699). -/
def v0_231 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Tta, .Lam, .Qaf, .Ta, .Mim],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Fa, .Ba, .Lam, .Ghain, .Nun],
    [.Alif, .Jim, .Lam, .Ha, .Nun],
    [.Fa, .Lam, .Alif],
    [.Ta, .Ain, .Dad, .Lam, .Waw, .Ha, .Nun],
    [.Alif, .Nun],
    [.Ya, .Nun, .Kaf, .Hha, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Ta, .Ra, .Alif, .Dad, .Waw, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Dhal, .Lam, .Kaf],
    [.Ya, .Waw, .Ain, .Zah],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Alif, .Zay, .Kaf, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Tta, .Ha, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_231_pair : verseCount .Arabic v0_231 = 147 ∧ verseTotal .Arabic v0_231 = 12699 := ⟨rfl, rfl⟩

/-- 2:233 (Pym 288, 21290) — word-decomposed (long verse). -/
def v0_232_w0 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Waw, .Alif, .Lam, .Dal, .Alif, .Ta]
def v0_232_w1 : WordOf .Arabic := [.Ya, .Ra, .Dad, .Ain, .Nun]
def v0_232_w2 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Alif, .Dal, .Ha, .Nun]
def v0_232_w3 : WordOf .Arabic := [.Hha, .Waw, .Lam, .Ya, .Nun]
def v0_232_w4 : WordOf .Arabic := [.Kaf, .Alif, .Mim, .Lam, .Ya, .Nun]
def v0_232_w5 : WordOf .Arabic := [.Lam, .Mim, .Nun]
def v0_232_w6 : WordOf .Arabic := [.Alif, .Ra, .Alif, .Dal]
def v0_232_w7 : WordOf .Arabic := [.Alif, .Nun]
def v0_232_w8 : WordOf .Arabic := [.Ya, .Ta, .Mim]
def v0_232_w9 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Dad, .Alif, .Ain, .Ha]
def v0_232_w10 : WordOf .Arabic := [.Waw, .Ain, .Lam, .Ya]
def v0_232_w11 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Lam, .Waw, .Dal]
def v0_232_w12 : WordOf .Arabic := [.Lam, .Ha]
def v0_232_w13 : WordOf .Arabic := [.Ra, .Zay, .Qaf, .Ha, .Nun]
def v0_232_w14 : WordOf .Arabic := [.Waw, .Kaf, .Seen, .Waw, .Ta, .Ha, .Nun]
def v0_232_w15 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa]
def v0_232_w16 : WordOf .Arabic := [.Lam, .Alif]
def v0_232_w17 : WordOf .Arabic := [.Ta, .Kaf, .Lam, .Fa]
def v0_232_w18 : WordOf .Arabic := [.Nun, .Fa, .Seen]
def v0_232_w19 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_232_w20 : WordOf .Arabic := [.Waw, .Seen, .Ain, .Ha, .Alif]
def v0_232_w21 : WordOf .Arabic := [.Lam, .Alif]
def v0_232_w22 : WordOf .Arabic := [.Ta, .Dad, .Alif, .Ra]
def v0_232_w23 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dal, .Ha]
def v0_232_w24 : WordOf .Arabic := [.Ba, .Waw, .Lam, .Dal, .Ha, .Alif]
def v0_232_w25 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_232_w26 : WordOf .Arabic := [.Mim, .Waw, .Lam, .Waw, .Dal]
def v0_232_w27 : WordOf .Arabic := [.Lam, .Ha]
def v0_232_w28 : WordOf .Arabic := [.Ba, .Waw, .Lam, .Dal, .Ha]
def v0_232_w29 : WordOf .Arabic := [.Waw, .Ain, .Lam, .Ya]
def v0_232_w30 : WordOf .Arabic := [.Alif, .Lam, .Waw, .Alif, .Ra, .Tha]
def v0_232_w31 : WordOf .Arabic := [.Mim, .Tha, .Lam]
def v0_232_w32 : WordOf .Arabic := [.Dhal, .Lam, .Kaf]
def v0_232_w33 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_232_w34 : WordOf .Arabic := [.Alif, .Ra, .Alif, .Dal, .Alif]
def v0_232_w35 : WordOf .Arabic := [.Fa, .Sad, .Alif, .Lam, .Alif]
def v0_232_w36 : WordOf .Arabic := [.Ain, .Nun]
def v0_232_w37 : WordOf .Arabic := [.Ta, .Ra, .Alif, .Dad]
def v0_232_w38 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim, .Alif]
def v0_232_w39 : WordOf .Arabic := [.Waw, .Ta, .Shin, .Alif, .Waw, .Ra]
def v0_232_w40 : WordOf .Arabic := [.Fa, .Lam, .Alif]
def v0_232_w41 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Hha]
def v0_232_w42 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim, .Alif]
def v0_232_w43 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_232_w44 : WordOf .Arabic := [.Alif, .Ra, .Dal, .Ta, .Mim]
def v0_232_w45 : WordOf .Arabic := [.Alif, .Nun]
def v0_232_w46 : WordOf .Arabic := [.Ta, .Seen, .Ta, .Ra, .Dad, .Ain, .Waw, .Alif]
def v0_232_w47 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Alif, .Dal, .Kaf, .Mim]
def v0_232_w48 : WordOf .Arabic := [.Fa, .Lam, .Alif]
def v0_232_w49 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Hha]
def v0_232_w50 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_232_w51 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_232_w52 : WordOf .Arabic := [.Seen, .Lam, .Mim, .Ta, .Mim]
def v0_232_w53 : WordOf .Arabic := [.Mim, .Alif]
def v0_232_w54 : WordOf .Arabic := [.Alif, .Ta, .Ya, .Ta, .Mim]
def v0_232_w55 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa]
def v0_232_w56 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif]
def v0_232_w57 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_232_w58 : WordOf .Arabic := [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif]
def v0_232_w59 : WordOf .Arabic := [.Alif, .Nun]
def v0_232_w60 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_232_w61 : WordOf .Arabic := [.Ba, .Mim, .Alif]
def v0_232_w62 : WordOf .Arabic := [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
def v0_232_w63 : WordOf .Arabic := [.Ba, .Sad, .Ya, .Ra]
def v0_232 : VerseOf .Arabic := [v0_232_w0, v0_232_w1, v0_232_w2, v0_232_w3, v0_232_w4, v0_232_w5, v0_232_w6, v0_232_w7, v0_232_w8, v0_232_w9, v0_232_w10, v0_232_w11, v0_232_w12, v0_232_w13, v0_232_w14, v0_232_w15, v0_232_w16, v0_232_w17, v0_232_w18, v0_232_w19, v0_232_w20, v0_232_w21, v0_232_w22, v0_232_w23, v0_232_w24, v0_232_w25, v0_232_w26, v0_232_w27, v0_232_w28, v0_232_w29, v0_232_w30, v0_232_w31, v0_232_w32, v0_232_w33, v0_232_w34, v0_232_w35, v0_232_w36, v0_232_w37, v0_232_w38, v0_232_w39, v0_232_w40, v0_232_w41, v0_232_w42, v0_232_w43, v0_232_w44, v0_232_w45, v0_232_w46, v0_232_w47, v0_232_w48, v0_232_w49, v0_232_w50, v0_232_w51, v0_232_w52, v0_232_w53, v0_232_w54, v0_232_w55, v0_232_w56, v0_232_w57, v0_232_w58, v0_232_w59, v0_232_w60, v0_232_w61, v0_232_w62, v0_232_w63]
theorem v0_232_pair : verseCount .Arabic v0_232 = 288 ∧ verseTotal .Arabic v0_232 = 21290 := ⟨rfl, rfl⟩

/-- 2:234 (Pym 122, 9796). -/
def v0_233 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Waw, .Fa, .Waw, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Ya, .Dhal, .Ra, .Waw, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Ya, .Ta, .Ra, .Ba, .Sad, .Nun],
    [.Ba, .Alif, .Nun, .Fa, .Seen, .Ha, .Nun],
    [.Alif, .Ra, .Ba, .Ain, .Ha],
    [.Alif, .Shin, .Ha, .Ra],
    [.Waw, .Ain, .Shin, .Ra, .Alif],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain, .Nun],
    [.Alif, .Jim, .Lam, .Ha, .Nun],
    [.Fa, .Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Ya, .Mim, .Alif],
    [.Fa, .Ain, .Lam, .Nun],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Nun],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_233_pair : verseCount .Arabic v0_233 = 122 ∧ verseTotal .Arabic v0_233 = 9796 := ⟨rfl, rfl⟩

/-- 2:235 (Pym 200, 13834). -/
def v0_234 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Ya, .Mim, .Alif],
    [.Ain, .Ra, .Dad, .Ta, .Mim],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Kha, .Tta, .Ba, .Ha],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Alif, .Waw],
    [.Alif, .Kaf, .Nun, .Nun, .Ta, .Mim],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Seen, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun, .Ha, .Nun],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Alif],
    [.Ta, .Waw, .Alif, .Ain, .Dal, .Waw, .Ha, .Nun],
    [.Seen, .Ra, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Mim, .Ain, .Ra, .Waw, .Fa, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ain, .Zay, .Mim, .Waw, .Alif],
    [.Ain, .Qaf, .Dal, .Ha],
    [.Alif, .Lam, .Nun, .Kaf, .Alif, .Hha],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ba, .Lam, .Ghain],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Jim, .Lam, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Fa, .Alif, .Hha, .Dhal, .Ra, .Waw, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Hha, .Lam, .Ya, .Mim]
  ]
theorem v0_234_pair : verseCount .Arabic v0_234 = 200 ∧ verseTotal .Arabic v0_234 = 13834 := ⟨rfl, rfl⟩

/-- 2:236 (Pym 111, 8190). -/
def v0_235 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Tta, .Lam, .Qaf, .Ta, .Mim],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Mim, .Seen, .Waw, .Ha, .Nun],
    [.Alif, .Waw],
    [.Ta, .Fa, .Ra, .Dad, .Waw, .Alif],
    [.Lam, .Ha, .Nun],
    [.Fa, .Ra, .Ya, .Dad, .Ha],
    [.Waw, .Mim, .Ta, .Ain, .Waw, .Ha, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Seen, .Ain],
    [.Qaf, .Dal, .Ra, .Ha],
    [.Waw, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Qaf, .Ta, .Ra],
    [.Qaf, .Dal, .Ra, .Ha],
    [.Mim, .Ta, .Alif, .Ain, .Alif],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Hha, .Qaf, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_235_pair : verseCount .Arabic v0_235 = 111 ∧ verseTotal .Arabic v0_235 = 8190 := ⟨rfl, rfl⟩

/-- 2:237 (Pym 140, 11893). -/
def v0_236 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Tta, .Lam, .Qaf, .Ta, .Mim, .Waw, .Ha, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ta, .Mim, .Seen, .Waw, .Ha, .Nun],
    [.Waw, .Qaf, .Dal],
    [.Fa, .Ra, .Dad, .Ta, .Mim],
    [.Lam, .Ha, .Nun],
    [.Fa, .Ra, .Ya, .Dad, .Ha],
    [.Fa, .Nun, .Sad, .Fa],
    [.Mim, .Alif],
    [.Fa, .Ra, .Dad, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ain, .Fa, .Waw, .Nun],
    [.Alif, .Waw],
    [.Ya, .Ain, .Fa, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ya, .Dal, .Ha],
    [.Ain, .Qaf, .Dal, .Ha],
    [.Alif, .Lam, .Nun, .Kaf, .Alif, .Hha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ain, .Fa, .Waw, .Alif],
    [.Alif, .Qaf, .Ra, .Ba],
    [.Lam, .Lam, .Ta, .Qaf, .Waw, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_236_pair : verseCount .Arabic v0_236 = 140 ∧ verseTotal .Arabic v0_236 = 11893 := ⟨rfl, rfl⟩

/-- 2:238 (Pym 44, 2778). -/
def v0_237 : VerseOf .Arabic := [
    [.Hha, .Alif, .Fa, .Zah, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Sad, .Lam, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Alif, .Lam, .Waw, .Seen, .Tta, .Ya],
    [.Waw, .Qaf, .Waw, .Mim, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Nun, .Ta, .Ya, .Nun]
  ]
theorem v0_237_pair : verseCount .Arabic v0_237 = 44 ∧ verseTotal .Arabic v0_237 = 2778 := ⟨rfl, rfl⟩

/-- 2:239 (Pym 65, 5685). -/
def v0_238 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Kha, .Fa, .Ta, .Mim],
    [.Fa, .Ra, .Jim, .Alif, .Lam, .Alif],
    [.Alif, .Waw],
    [.Ra, .Kaf, .Ba, .Alif, .Nun, .Alif],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Mim, .Nun, .Ta, .Mim],
    [.Fa, .Alif, .Dhal, .Kaf, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Ain, .Lam, .Mim, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Lam, .Mim],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_238_pair : verseCount .Arabic v0_238 = 65 ∧ verseTotal .Arabic v0_238 = 5685 := ⟨rfl, rfl⟩

/-- 2:240 (Pym 116, 8091). -/
def v0_239 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Waw, .Fa, .Waw, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Ya, .Dhal, .Ra, .Waw, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Waw, .Sad, .Ya, .Ha],
    [.Lam, .Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim],
    [.Mim, .Ta, .Alif, .Ain, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Waw, .Lam],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Kha, .Ra, .Alif, .Jim],
    [.Fa, .Alif, .Nun],
    [.Kha, .Ra, .Jim, .Nun],
    [.Fa, .Lam, .Alif],
    [.Jim, .Nun, .Alif, .Hha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Fa, .Ain, .Lam, .Nun],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Nun],
    [.Mim, .Nun],
    [.Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_239_pair : verseCount .Arabic v0_239 = 116 ∧ verseTotal .Arabic v0_239 = 8091 := ⟨rfl, rfl⟩

/-- 2:241 (Pym 34, 2436). -/
def v0_240 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Mim, .Tta, .Lam, .Qaf, .Alif, .Ta],
    [.Mim, .Ta, .Alif, .Ain],
    [.Ba, .Alif, .Lam, .Mim, .Ain, .Ra, .Waw, .Fa],
    [.Hha, .Qaf, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_240_pair : verseCount .Arabic v0_240 = 34 ∧ verseTotal .Arabic v0_240 = 2436 := ⟨rfl, rfl⟩

/-- 2:242 (Pym 31, 2261). -/
def v0_241 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_241_pair : verseCount .Arabic v0_241 = 31 ∧ verseTotal .Arabic v0_241 = 2261 := ⟨rfl, rfl⟩

/-- 2:243 (Pym 106, 9227). -/
def v0_242 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Alif, .Lam, .Waw, .Fa],
    [.Hha, .Dhal, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Waw, .Ta, .Waw, .Alif],
    [.Tha, .Mim],
    [.Alif, .Hha, .Ya, .Alif, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Dhal, .Waw],
    [.Fa, .Dad, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_242_pair : verseCount .Arabic v0_242 = 106 ∧ verseTotal .Arabic v0_242 = 9227 := ⟨rfl, rfl⟩

/-- 2:244 (Pym 38, 1403). -/
def v0_243 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_243_pair : verseCount .Arabic v0_243 = 38 ∧ verseTotal .Arabic v0_243 = 1403 := ⟨rfl, rfl⟩

/-- 2:245 (Pym 69, 8549). -/
def v0_244 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Qaf, .Ra, .Dad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ra, .Dad, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Fa, .Ya, .Dad, .Alif, .Ain, .Fa, .Ha],
    [.Lam, .Ha],
    [.Alif, .Dad, .Ain, .Alif, .Fa, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Qaf, .Ba, .Dad],
    [.Waw, .Ya, .Ba, .Seen, .Tta],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_244_pair : verseCount .Arabic v0_244 = 69 ∧ verseTotal .Arabic v0_244 = 8549 := ⟨rfl, rfl⟩

/-- 2:246 (Pym 217, 13007) — word-decomposed (long verse). -/
def v0_245_w0 : WordOf .Arabic := [.Alif, .Lam, .Mim]
def v0_245_w1 : WordOf .Arabic := [.Ta, .Ra]
def v0_245_w2 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_245_w3 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Lam, .Alif]
def v0_245_w4 : WordOf .Arabic := [.Mim, .Nun]
def v0_245_w5 : WordOf .Arabic := [.Ba, .Nun, .Ya]
def v0_245_w6 : WordOf .Arabic := [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam]
def v0_245_w7 : WordOf .Arabic := [.Mim, .Nun]
def v0_245_w8 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_245_w9 : WordOf .Arabic := [.Mim, .Waw, .Seen, .Ya]
def v0_245_w10 : WordOf .Arabic := [.Alif, .Dhal]
def v0_245_w11 : WordOf .Arabic := [.Qaf, .Alif, .Lam, .Waw, .Alif]
def v0_245_w12 : WordOf .Arabic := [.Lam, .Nun, .Ba, .Ya]
def v0_245_w13 : WordOf .Arabic := [.Lam, .Ha, .Mim]
def v0_245_w14 : WordOf .Arabic := [.Alif, .Ba, .Ain, .Tha]
def v0_245_w15 : WordOf .Arabic := [.Lam, .Nun, .Alif]
def v0_245_w16 : WordOf .Arabic := [.Mim, .Lam, .Kaf, .Alif]
def v0_245_w17 : WordOf .Arabic := [.Nun, .Qaf, .Alif, .Ta, .Lam]
def v0_245_w18 : WordOf .Arabic := [.Fa, .Ya]
def v0_245_w19 : WordOf .Arabic := [.Seen, .Ba, .Ya, .Lam]
def v0_245_w20 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_245_w21 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_245_w22 : WordOf .Arabic := [.Ha, .Lam]
def v0_245_w23 : WordOf .Arabic := [.Ain, .Seen, .Ya, .Ta, .Mim]
def v0_245_w24 : WordOf .Arabic := [.Alif, .Nun]
def v0_245_w25 : WordOf .Arabic := [.Kaf, .Ta, .Ba]
def v0_245_w26 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_245_w27 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ta, .Alif, .Lam]
def v0_245_w28 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_245_w29 : WordOf .Arabic := [.Ta, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif]
def v0_245_w30 : WordOf .Arabic := [.Qaf, .Alif, .Lam, .Waw, .Alif]
def v0_245_w31 : WordOf .Arabic := [.Waw, .Mim, .Alif]
def v0_245_w32 : WordOf .Arabic := [.Lam, .Nun, .Alif]
def v0_245_w33 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_245_w34 : WordOf .Arabic := [.Nun, .Qaf, .Alif, .Ta, .Lam]
def v0_245_w35 : WordOf .Arabic := [.Fa, .Ya]
def v0_245_w36 : WordOf .Arabic := [.Seen, .Ba, .Ya, .Lam]
def v0_245_w37 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_245_w38 : WordOf .Arabic := [.Waw, .Qaf, .Dal]
def v0_245_w39 : WordOf .Arabic := [.Alif, .Kha, .Ra, .Jim, .Nun, .Alif]
def v0_245_w40 : WordOf .Arabic := [.Mim, .Nun]
def v0_245_w41 : WordOf .Arabic := [.Dal, .Ya, .Alif, .Ra, .Nun, .Alif]
def v0_245_w42 : WordOf .Arabic := [.Waw, .Alif, .Ba, .Nun, .Alif, .Ya, .Nun, .Alif]
def v0_245_w43 : WordOf .Arabic := [.Fa, .Lam, .Mim, .Alif]
def v0_245_w44 : WordOf .Arabic := [.Kaf, .Ta, .Ba]
def v0_245_w45 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim]
def v0_245_w46 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Ta, .Alif, .Lam]
def v0_245_w47 : WordOf .Arabic := [.Ta, .Waw, .Lam, .Waw, .Alif]
def v0_245_w48 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_245_w49 : WordOf .Arabic := [.Qaf, .Lam, .Ya, .Lam, .Alif]
def v0_245_w50 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim]
def v0_245_w51 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_245_w52 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim]
def v0_245_w53 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
def v0_245 : VerseOf .Arabic := [v0_245_w0, v0_245_w1, v0_245_w2, v0_245_w3, v0_245_w4, v0_245_w5, v0_245_w6, v0_245_w7, v0_245_w8, v0_245_w9, v0_245_w10, v0_245_w11, v0_245_w12, v0_245_w13, v0_245_w14, v0_245_w15, v0_245_w16, v0_245_w17, v0_245_w18, v0_245_w19, v0_245_w20, v0_245_w21, v0_245_w22, v0_245_w23, v0_245_w24, v0_245_w25, v0_245_w26, v0_245_w27, v0_245_w28, v0_245_w29, v0_245_w30, v0_245_w31, v0_245_w32, v0_245_w33, v0_245_w34, v0_245_w35, v0_245_w36, v0_245_w37, v0_245_w38, v0_245_w39, v0_245_w40, v0_245_w41, v0_245_w42, v0_245_w43, v0_245_w44, v0_245_w45, v0_245_w46, v0_245_w47, v0_245_w48, v0_245_w49, v0_245_w50, v0_245_w51, v0_245_w52, v0_245_w53]
theorem v0_245_pair : verseCount .Arabic v0_245 = 217 ∧ verseTotal .Arabic v0_245 = 13007 := ⟨rfl, rfl⟩

/-- 2:247 (Pym 165, 6059). -/
def v0_246 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Nun, .Ba, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Dal],
    [.Ba, .Ain, .Tha],
    [.Lam, .Kaf, .Mim],
    [.Tta, .Alif, .Lam, .Waw, .Ta],
    [.Mim, .Lam, .Kaf, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Ya],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Nun, .Hha, .Nun],
    [.Alif, .Hha, .Qaf],
    [.Ba, .Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Mim, .Nun, .Ha],
    [.Waw, .Lam, .Mim],
    [.Ya, .Waw, .Ta],
    [.Seen, .Ain, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Alif, .Lam],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Sad, .Tta, .Fa, .Alif, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Zay, .Alif, .Dal, .Ha],
    [.Ba, .Seen, .Tta, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Waw, .Alif, .Lam, .Jim, .Seen, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Ta, .Ya],
    [.Mim, .Lam, .Kaf, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_246_pair : verseCount .Arabic v0_246 = 165 ∧ verseTotal .Arabic v0_246 = 6059 := ⟨rfl, rfl⟩

/-- 2:248 (Pym 114, 6119). -/
def v0_247 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Mim],
    [.Nun, .Ba, .Ya, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Ya, .Ha],
    [.Mim, .Lam, .Kaf, .Ha],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ta, .Alif, .Ba, .Waw, .Ta],
    [.Fa, .Ya, .Ha],
    [.Seen, .Kaf, .Ya, .Nun, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Ba, .Qaf, .Ya, .Ha],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ra, .Kaf],
    [.Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Alif, .Lam],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Ta, .Hha, .Mim, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_247_pair : verseCount .Arabic v0_247 = 114 ∧ verseTotal .Arabic v0_247 = 6119 := ⟨rfl, rfl⟩

/-- 2:249 (Pym 240, 16160) — word-decomposed (long verse). -/
def v0_248_w0 : WordOf .Arabic := [.Fa, .Lam, .Mim, .Alif]
def v0_248_w1 : WordOf .Arabic := [.Fa, .Sad, .Lam]
def v0_248_w2 : WordOf .Arabic := [.Tta, .Alif, .Lam, .Waw, .Ta]
def v0_248_w3 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Jim, .Nun, .Waw, .Dal]
def v0_248_w4 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_248_w5 : WordOf .Arabic := [.Alif, .Nun]
def v0_248_w6 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_248_w7 : WordOf .Arabic := [.Mim, .Ba, .Ta, .Lam, .Ya, .Kaf, .Mim]
def v0_248_w8 : WordOf .Arabic := [.Ba, .Nun, .Ha, .Ra]
def v0_248_w9 : WordOf .Arabic := [.Fa, .Mim, .Nun]
def v0_248_w10 : WordOf .Arabic := [.Shin, .Ra, .Ba]
def v0_248_w11 : WordOf .Arabic := [.Mim, .Nun, .Ha]
def v0_248_w12 : WordOf .Arabic := [.Fa, .Lam, .Ya, .Seen]
def v0_248_w13 : WordOf .Arabic := [.Mim, .Nun, .Ya]
def v0_248_w14 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_248_w15 : WordOf .Arabic := [.Lam, .Mim]
def v0_248_w16 : WordOf .Arabic := [.Ya, .Tta, .Ain, .Mim, .Ha]
def v0_248_w17 : WordOf .Arabic := [.Fa, .Alif, .Nun, .Ha]
def v0_248_w18 : WordOf .Arabic := [.Mim, .Nun, .Ya]
def v0_248_w19 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_248_w20 : WordOf .Arabic := [.Mim, .Nun]
def v0_248_w21 : WordOf .Arabic := [.Alif, .Ghain, .Ta, .Ra, .Fa]
def v0_248_w22 : WordOf .Arabic := [.Ghain, .Ra, .Fa, .Ha]
def v0_248_w23 : WordOf .Arabic := [.Ba, .Ya, .Dal, .Ha]
def v0_248_w24 : WordOf .Arabic := [.Fa, .Shin, .Ra, .Ba, .Waw, .Alif]
def v0_248_w25 : WordOf .Arabic := [.Mim, .Nun, .Ha]
def v0_248_w26 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_248_w27 : WordOf .Arabic := [.Qaf, .Lam, .Ya, .Lam, .Alif]
def v0_248_w28 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim]
def v0_248_w29 : WordOf .Arabic := [.Fa, .Lam, .Mim, .Alif]
def v0_248_w30 : WordOf .Arabic := [.Jim, .Alif, .Waw, .Zay, .Ha]
def v0_248_w31 : WordOf .Arabic := [.Ha, .Waw]
def v0_248_w32 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_248_w33 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_248_w34 : WordOf .Arabic := [.Mim, .Ain, .Ha]
def v0_248_w35 : WordOf .Arabic := [.Qaf, .Alif, .Lam, .Waw, .Alif]
def v0_248_w36 : WordOf .Arabic := [.Lam, .Alif]
def v0_248_w37 : WordOf .Arabic := [.Tta, .Alif, .Qaf, .Ha]
def v0_248_w38 : WordOf .Arabic := [.Lam, .Nun, .Alif]
def v0_248_w39 : WordOf .Arabic := [.Alif, .Lam, .Ya, .Waw, .Mim]
def v0_248_w40 : WordOf .Arabic := [.Ba, .Jim, .Alif, .Lam, .Waw, .Ta]
def v0_248_w41 : WordOf .Arabic := [.Waw, .Jim, .Nun, .Waw, .Dal, .Ha]
def v0_248_w42 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_248_w43 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_248_w44 : WordOf .Arabic := [.Ya, .Zah, .Nun, .Waw, .Nun]
def v0_248_w45 : WordOf .Arabic := [.Alif, .Nun, .Ha, .Mim]
def v0_248_w46 : WordOf .Arabic := [.Mim, .Lam, .Alif, .Qaf, .Waw]
def v0_248_w47 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_248_w48 : WordOf .Arabic := [.Kaf, .Mim]
def v0_248_w49 : WordOf .Arabic := [.Mim, .Nun]
def v0_248_w50 : WordOf .Arabic := [.Fa, .Ya, .Ha]
def v0_248_w51 : WordOf .Arabic := [.Qaf, .Lam, .Ya, .Lam, .Ha]
def v0_248_w52 : WordOf .Arabic := [.Ghain, .Lam, .Ba, .Ta]
def v0_248_w53 : WordOf .Arabic := [.Fa, .Ya, .Ha]
def v0_248_w54 : WordOf .Arabic := [.Kaf, .Tha, .Ya, .Ra, .Ha]
def v0_248_w55 : WordOf .Arabic := [.Ba, .Alif, .Dhal, .Nun]
def v0_248_w56 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_248_w57 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_248_w58 : WordOf .Arabic := [.Mim, .Ain]
def v0_248_w59 : WordOf .Arabic := [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
def v0_248 : VerseOf .Arabic := [v0_248_w0, v0_248_w1, v0_248_w2, v0_248_w3, v0_248_w4, v0_248_w5, v0_248_w6, v0_248_w7, v0_248_w8, v0_248_w9, v0_248_w10, v0_248_w11, v0_248_w12, v0_248_w13, v0_248_w14, v0_248_w15, v0_248_w16, v0_248_w17, v0_248_w18, v0_248_w19, v0_248_w20, v0_248_w21, v0_248_w22, v0_248_w23, v0_248_w24, v0_248_w25, v0_248_w26, v0_248_w27, v0_248_w28, v0_248_w29, v0_248_w30, v0_248_w31, v0_248_w32, v0_248_w33, v0_248_w34, v0_248_w35, v0_248_w36, v0_248_w37, v0_248_w38, v0_248_w39, v0_248_w40, v0_248_w41, v0_248_w42, v0_248_w43, v0_248_w44, v0_248_w45, v0_248_w46, v0_248_w47, v0_248_w48, v0_248_w49, v0_248_w50, v0_248_w51, v0_248_w52, v0_248_w53, v0_248_w54, v0_248_w55, v0_248_w56, v0_248_w57, v0_248_w58, v0_248_w59]
theorem v0_248_pair : verseCount .Arabic v0_248 = 240 ∧ verseTotal .Arabic v0_248 = 16160 := ⟨rfl, rfl⟩

/-- 2:250 (Pym 77, 5145). -/
def v0_249 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Ba, .Ra, .Zay, .Waw, .Alif],
    [.Lam, .Jim, .Alif, .Lam, .Waw, .Ta],
    [.Waw, .Jim, .Nun, .Waw, .Dal, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Fa, .Ra, .Ghain],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Sad, .Ba, .Ra, .Alif],
    [.Waw, .Tha, .Ba, .Ta],
    [.Alif, .Qaf, .Dal, .Alif, .Mim, .Nun, .Alif],
    [.Waw, .Alif, .Nun, .Sad, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_249_pair : verseCount .Arabic v0_249 = 77 ∧ verseTotal .Arabic v0_249 = 5145 := ⟨rfl, rfl⟩

/-- 2:251 (Pym 122, 9215). -/
def v0_250 : VerseOf .Arabic := [
    [.Fa, .Ha, .Zay, .Mim, .Waw, .Ha, .Mim],
    [.Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Qaf, .Ta, .Lam],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Jim, .Alif, .Lam, .Waw, .Ta],
    [.Waw, .Alif, .Ta, .Alif, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Waw, .Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Waw, .Ain, .Lam, .Mim, .Ha],
    [.Mim, .Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Dal, .Fa, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ba, .Ba, .Ain, .Dad],
    [.Lam, .Fa, .Seen, .Dal, .Ta],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Waw],
    [.Fa, .Dad, .Lam],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_250_pair : verseCount .Arabic v0_250 = 122 ∧ verseTotal .Arabic v0_250 = 9215 := ⟨rfl, rfl⟩

/-- 2:252 (Pym 41, 2309). -/
def v0_251 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Ta, .Lam, .Waw, .Ha, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Nun, .Kaf],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_251_pair : verseCount .Arabic v0_251 = 41 ∧ verseTotal .Arabic v0_251 = 2309 := ⟨rfl, rfl⟩

/-- 2:253 (Pym 208, 15538) — word-decomposed (long verse). -/
def v0_252_w0 : WordOf .Arabic := [.Ta, .Lam, .Kaf]
def v0_252_w1 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Seen, .Lam]
def v0_252_w2 : WordOf .Arabic := [.Fa, .Dad, .Lam, .Nun, .Alif]
def v0_252_w3 : WordOf .Arabic := [.Ba, .Ain, .Dad, .Ha, .Mim]
def v0_252_w4 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_252_w5 : WordOf .Arabic := [.Ba, .Ain, .Dad]
def v0_252_w6 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Mim]
def v0_252_w7 : WordOf .Arabic := [.Mim, .Nun]
def v0_252_w8 : WordOf .Arabic := [.Kaf, .Lam, .Mim]
def v0_252_w9 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_252_w10 : WordOf .Arabic := [.Waw, .Ra, .Fa, .Ain]
def v0_252_w11 : WordOf .Arabic := [.Ba, .Ain, .Dad, .Ha, .Mim]
def v0_252_w12 : WordOf .Arabic := [.Dal, .Ra, .Jim, .Alif, .Ta]
def v0_252_w13 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif]
def v0_252_w14 : WordOf .Arabic := [.Ain, .Ya, .Seen, .Ya]
def v0_252_w15 : WordOf .Arabic := [.Alif, .Ba, .Nun]
def v0_252_w16 : WordOf .Arabic := [.Mim, .Ra, .Ya, .Mim]
def v0_252_w17 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta]
def v0_252_w18 : WordOf .Arabic := [.Waw, .Alif, .Ya, .Dal, .Nun, .Alif, .Ha]
def v0_252_w19 : WordOf .Arabic := [.Ba, .Ra, .Waw, .Hha]
def v0_252_w20 : WordOf .Arabic := [.Alif, .Lam, .Qaf, .Dal, .Seen]
def v0_252_w21 : WordOf .Arabic := [.Waw, .Lam, .Waw]
def v0_252_w22 : WordOf .Arabic := [.Shin, .Alif, .Alif]
def v0_252_w23 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_252_w24 : WordOf .Arabic := [.Mim, .Alif]
def v0_252_w25 : WordOf .Arabic := [.Alif, .Qaf, .Ta, .Ta, .Lam]
def v0_252_w26 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_252_w27 : WordOf .Arabic := [.Mim, .Nun]
def v0_252_w28 : WordOf .Arabic := [.Ba, .Ain, .Dal, .Ha, .Mim]
def v0_252_w29 : WordOf .Arabic := [.Mim, .Nun]
def v0_252_w30 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_252_w31 : WordOf .Arabic := [.Mim, .Alif]
def v0_252_w32 : WordOf .Arabic := [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim]
def v0_252_w33 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta]
def v0_252_w34 : WordOf .Arabic := [.Waw, .Lam, .Kaf, .Nun]
def v0_252_w35 : WordOf .Arabic := [.Alif, .Kha, .Ta, .Lam, .Fa, .Waw, .Alif]
def v0_252_w36 : WordOf .Arabic := [.Fa, .Mim, .Nun, .Ha, .Mim]
def v0_252_w37 : WordOf .Arabic := [.Mim, .Nun]
def v0_252_w38 : WordOf .Arabic := [.Alif, .Mim, .Nun]
def v0_252_w39 : WordOf .Arabic := [.Waw, .Mim, .Nun, .Ha, .Mim]
def v0_252_w40 : WordOf .Arabic := [.Mim, .Nun]
def v0_252_w41 : WordOf .Arabic := [.Kaf, .Fa, .Ra]
def v0_252_w42 : WordOf .Arabic := [.Waw, .Lam, .Waw]
def v0_252_w43 : WordOf .Arabic := [.Shin, .Alif, .Alif]
def v0_252_w44 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_252_w45 : WordOf .Arabic := [.Mim, .Alif]
def v0_252_w46 : WordOf .Arabic := [.Alif, .Qaf, .Ta, .Ta, .Lam, .Waw, .Alif]
def v0_252_w47 : WordOf .Arabic := [.Waw, .Lam, .Kaf, .Nun]
def v0_252_w48 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_252_w49 : WordOf .Arabic := [.Ya, .Fa, .Ain, .Lam]
def v0_252_w50 : WordOf .Arabic := [.Mim, .Alif]
def v0_252_w51 : WordOf .Arabic := [.Ya, .Ra, .Ya, .Dal]
def v0_252 : VerseOf .Arabic := [v0_252_w0, v0_252_w1, v0_252_w2, v0_252_w3, v0_252_w4, v0_252_w5, v0_252_w6, v0_252_w7, v0_252_w8, v0_252_w9, v0_252_w10, v0_252_w11, v0_252_w12, v0_252_w13, v0_252_w14, v0_252_w15, v0_252_w16, v0_252_w17, v0_252_w18, v0_252_w19, v0_252_w20, v0_252_w21, v0_252_w22, v0_252_w23, v0_252_w24, v0_252_w25, v0_252_w26, v0_252_w27, v0_252_w28, v0_252_w29, v0_252_w30, v0_252_w31, v0_252_w32, v0_252_w33, v0_252_w34, v0_252_w35, v0_252_w36, v0_252_w37, v0_252_w38, v0_252_w39, v0_252_w40, v0_252_w41, v0_252_w42, v0_252_w43, v0_252_w44, v0_252_w45, v0_252_w46, v0_252_w47, v0_252_w48, v0_252_w49, v0_252_w50, v0_252_w51]
theorem v0_252_pair : verseCount .Arabic v0_252 = 208 ∧ verseTotal .Arabic v0_252 = 15538 := ⟨rfl, rfl⟩

/-- 2:254 (Pym 87, 5274). -/
def v0_253 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ba, .Ya, .Ain],
    [.Fa, .Ya, .Ha],
    [.Waw, .Lam, .Alif],
    [.Kha, .Lam, .Ha],
    [.Waw, .Lam, .Alif],
    [.Shin, .Fa, .Alif, .Ain, .Ha],
    [.Waw, .Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun],
    [.Ha, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_253_pair : verseCount .Arabic v0_253 = 87 ∧ verseTotal .Arabic v0_253 = 5274 := ⟨rfl, rfl⟩

/-- 2:255 (Pym 189, 13685). -/
def v0_254 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Ya],
    [.Alif, .Lam, .Qaf, .Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ta, .Alif, .Kha, .Dhal, .Ha],
    [.Seen, .Nun, .Ha],
    [.Waw, .Lam, .Alif],
    [.Nun, .Waw, .Mim],
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Nun],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Shin, .Fa, .Ain],
    [.Ain, .Nun, .Dal, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Dhal, .Nun, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Hha, .Ya, .Tta, .Waw, .Nun],
    [.Ba, .Shin, .Ya, .Alif],
    [.Mim, .Nun],
    [.Ain, .Lam, .Mim, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ba, .Mim, .Alif],
    [.Shin, .Alif, .Alif],
    [.Waw, .Seen, .Ain],
    [.Kaf, .Ra, .Seen, .Ya, .Ha],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ya, .Waw, .Dal, .Ha],
    [.Hha, .Fa, .Zah, .Ha, .Mim, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_254_pair : verseCount .Arabic v0_254 = 189 ∧ verseTotal .Arabic v0_254 = 13685 := ⟨rfl, rfl⟩

/-- 2:256 (Pym 102, 7241). -/
def v0_255 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Alif, .Kaf, .Ra, .Alif, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Qaf, .Dal],
    [.Ta, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Ra, .Shin, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Ya],
    [.Fa, .Mim, .Nun],
    [.Ya, .Kaf, .Fa, .Ra],
    [.Ba, .Alif, .Lam, .Tta, .Alif, .Ghain, .Waw, .Ta],
    [.Waw, .Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Seen, .Ta, .Mim, .Seen, .Kaf],
    [.Ba, .Alif, .Lam, .Ain, .Ra, .Waw, .Ha],
    [.Alif, .Lam, .Waw, .Tha, .Qaf, .Ya],
    [.Lam, .Alif],
    [.Alif, .Nun, .Fa, .Sad, .Alif, .Mim],
    [.Lam, .Ha, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_255_pair : verseCount .Arabic v0_255 = 102 ∧ verseTotal .Arabic v0_255 = 7241 := ⟨rfl, rfl⟩

/-- 2:257 (Pym 118, 10346). -/
def v0_256 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ya, .Kha, .Ra, .Jim, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Waw, .Ra],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Waw, .Ha, .Mim],
    [.Alif, .Lam, .Tta, .Alif, .Ghain, .Waw, .Ta],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Waw, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_256_pair : verseCount .Arabic v0_256 = 118 ∧ verseTotal .Arabic v0_256 = 10346 := ⟨rfl, rfl⟩

/-- 2:258 (Pym 169, 12836). -/
def v0_257 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Hha, .Alif, .Jim],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Fa, .Ya],
    [.Ra, .Ba, .Ha],
    [.Alif, .Nun],
    [.Alif, .Ta, .Alif, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ra, .Ba, .Ya],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ya, .Mim, .Ya, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Alif],
    [.Alif, .Hha, .Ya, .Ya],
    [.Waw, .Alif, .Mim, .Ya, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif, .Ta, .Ya],
    [.Ba, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Qaf],
    [.Fa, .Alif, .Ta],
    [.Ba, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ghain, .Ra, .Ba],
    [.Fa, .Ba, .Ha, .Ta],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Fa, .Ra],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_257_pair : verseCount .Arabic v0_257 = 169 ∧ verseTotal .Arabic v0_257 = 12836 := ⟨rfl, rfl⟩

/-- 2:259 (Pym 249, 20364) — word-decomposed (long verse). -/
def v0_258_w0 : WordOf .Arabic := [.Alif, .Waw]
def v0_258_w1 : WordOf .Arabic := [.Kaf, .Alif, .Lam, .Dhal, .Ya]
def v0_258_w2 : WordOf .Arabic := [.Mim, .Ra]
def v0_258_w3 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_258_w4 : WordOf .Arabic := [.Qaf, .Ra, .Ya, .Ha]
def v0_258_w5 : WordOf .Arabic := [.Waw, .Ha, .Ya]
def v0_258_w6 : WordOf .Arabic := [.Kha, .Alif, .Waw, .Ya, .Ha]
def v0_258_w7 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_258_w8 : WordOf .Arabic := [.Ain, .Ra, .Waw, .Shin, .Ha, .Alif]
def v0_258_w9 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_258_w10 : WordOf .Arabic := [.Alif, .Nun, .Ya]
def v0_258_w11 : WordOf .Arabic := [.Ya, .Hha, .Ya, .Ya]
def v0_258_w12 : WordOf .Arabic := [.Ha, .Dhal, .Ha]
def v0_258_w13 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_258_w14 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_258_w15 : WordOf .Arabic := [.Mim, .Waw, .Ta, .Ha, .Alif]
def v0_258_w16 : WordOf .Arabic := [.Fa, .Alif, .Mim, .Alif, .Ta, .Ha]
def v0_258_w17 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_258_w18 : WordOf .Arabic := [.Mim, .Alif, .Ya, .Ha]
def v0_258_w19 : WordOf .Arabic := [.Ain, .Alif, .Mim]
def v0_258_w20 : WordOf .Arabic := [.Tha, .Mim]
def v0_258_w21 : WordOf .Arabic := [.Ba, .Ain, .Tha, .Ha]
def v0_258_w22 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_258_w23 : WordOf .Arabic := [.Kaf, .Mim]
def v0_258_w24 : WordOf .Arabic := [.Lam, .Ba, .Tha, .Ta]
def v0_258_w25 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_258_w26 : WordOf .Arabic := [.Lam, .Ba, .Tha, .Ta]
def v0_258_w27 : WordOf .Arabic := [.Ya, .Waw, .Mim, .Alif]
def v0_258_w28 : WordOf .Arabic := [.Alif, .Waw]
def v0_258_w29 : WordOf .Arabic := [.Ba, .Ain, .Dad]
def v0_258_w30 : WordOf .Arabic := [.Ya, .Waw, .Mim]
def v0_258_w31 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_258_w32 : WordOf .Arabic := [.Ba, .Lam]
def v0_258_w33 : WordOf .Arabic := [.Lam, .Ba, .Tha, .Ta]
def v0_258_w34 : WordOf .Arabic := [.Mim, .Alif, .Ya, .Ha]
def v0_258_w35 : WordOf .Arabic := [.Ain, .Alif, .Mim]
def v0_258_w36 : WordOf .Arabic := [.Fa, .Alif, .Nun, .Zah, .Ra]
def v0_258_w37 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_258_w38 : WordOf .Arabic := [.Tta, .Ain, .Alif, .Mim, .Kaf]
def v0_258_w39 : WordOf .Arabic := [.Waw, .Shin, .Ra, .Alif, .Ba, .Kaf]
def v0_258_w40 : WordOf .Arabic := [.Lam, .Mim]
def v0_258_w41 : WordOf .Arabic := [.Ya, .Ta, .Seen, .Nun, .Ha]
def v0_258_w42 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Zah, .Ra]
def v0_258_w43 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_258_w44 : WordOf .Arabic := [.Hha, .Mim, .Alif, .Ra, .Kaf]
def v0_258_w45 : WordOf .Arabic := [.Waw, .Lam, .Nun, .Jim, .Ain, .Lam, .Kaf]
def v0_258_w46 : WordOf .Arabic := [.Alif, .Ya, .Ha]
def v0_258_w47 : WordOf .Arabic := [.Lam, .Lam, .Nun, .Alif, .Seen]
def v0_258_w48 : WordOf .Arabic := [.Waw, .Alif, .Nun, .Zah, .Ra]
def v0_258_w49 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_258_w50 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Zah, .Alif, .Mim]
def v0_258_w51 : WordOf .Arabic := [.Kaf, .Ya, .Fa]
def v0_258_w52 : WordOf .Arabic := [.Nun, .Nun, .Shin, .Zay, .Ha, .Alif]
def v0_258_w53 : WordOf .Arabic := [.Tha, .Mim]
def v0_258_w54 : WordOf .Arabic := [.Nun, .Kaf, .Seen, .Waw, .Ha, .Alif]
def v0_258_w55 : WordOf .Arabic := [.Lam, .Hha, .Mim, .Alif]
def v0_258_w56 : WordOf .Arabic := [.Fa, .Lam, .Mim, .Alif]
def v0_258_w57 : WordOf .Arabic := [.Ta, .Ba, .Ya, .Nun]
def v0_258_w58 : WordOf .Arabic := [.Lam, .Ha]
def v0_258_w59 : WordOf .Arabic := [.Qaf, .Alif, .Lam]
def v0_258_w60 : WordOf .Arabic := [.Alif, .Ain, .Lam, .Mim]
def v0_258_w61 : WordOf .Arabic := [.Alif, .Nun]
def v0_258_w62 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_258_w63 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_258_w64 : WordOf .Arabic := [.Kaf, .Lam]
def v0_258_w65 : WordOf .Arabic := [.Shin, .Ya, .Alif]
def v0_258_w66 : WordOf .Arabic := [.Qaf, .Dal, .Ya, .Ra]
def v0_258 : VerseOf .Arabic := [v0_258_w0, v0_258_w1, v0_258_w2, v0_258_w3, v0_258_w4, v0_258_w5, v0_258_w6, v0_258_w7, v0_258_w8, v0_258_w9, v0_258_w10, v0_258_w11, v0_258_w12, v0_258_w13, v0_258_w14, v0_258_w15, v0_258_w16, v0_258_w17, v0_258_w18, v0_258_w19, v0_258_w20, v0_258_w21, v0_258_w22, v0_258_w23, v0_258_w24, v0_258_w25, v0_258_w26, v0_258_w27, v0_258_w28, v0_258_w29, v0_258_w30, v0_258_w31, v0_258_w32, v0_258_w33, v0_258_w34, v0_258_w35, v0_258_w36, v0_258_w37, v0_258_w38, v0_258_w39, v0_258_w40, v0_258_w41, v0_258_w42, v0_258_w43, v0_258_w44, v0_258_w45, v0_258_w46, v0_258_w47, v0_258_w48, v0_258_w49, v0_258_w50, v0_258_w51, v0_258_w52, v0_258_w53, v0_258_w54, v0_258_w55, v0_258_w56, v0_258_w57, v0_258_w58, v0_258_w59, v0_258_w60, v0_258_w61, v0_258_w62, v0_258_w63, v0_258_w64, v0_258_w65, v0_258_w66]
theorem v0_258_pair : verseCount .Arabic v0_258 = 249 ∧ verseTotal .Arabic v0_258 = 20364 := ⟨rfl, rfl⟩

/-- 2:260 (Pym 148, 9208). -/
def v0_259 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ra, .Ba],
    [.Alif, .Ra, .Nun, .Ya],
    [.Kaf, .Ya, .Fa],
    [.Ta, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Waw, .Lam, .Mim],
    [.Ta, .Waw, .Mim, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Ba, .Lam, .Ya],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Lam, .Ya, .Tta, .Mim, .Ya, .Nun],
    [.Qaf, .Lam, .Ba, .Ya],
    [.Qaf, .Alif, .Lam],
    [.Fa, .Kha, .Dhal],
    [.Alif, .Ra, .Ba, .Ain, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Tta, .Ya, .Ra],
    [.Fa, .Sad, .Ra, .Ha, .Nun],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Tha, .Mim],
    [.Alif, .Jim, .Ain, .Lam],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Jim, .Ba, .Lam],
    [.Mim, .Nun, .Ha, .Nun],
    [.Jim, .Zay, .Alif, .Alif],
    [.Tha, .Mim],
    [.Alif, .Dal, .Ain, .Ha, .Nun],
    [.Ya, .Alif, .Ta, .Ya, .Nun, .Kaf],
    [.Seen, .Ain, .Ya, .Alif],
    [.Waw, .Alif, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zay, .Ya, .Zay],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_259_pair : verseCount .Arabic v0_259 = 148 ∧ verseTotal .Arabic v0_259 = 9208 := ⟨rfl, rfl⟩

/-- 2:261 (Pym 97, 5953). -/
def v0_260 : VerseOf .Arabic := [
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Hha, .Ba, .Ha],
    [.Alif, .Nun, .Ba, .Ta, .Ta],
    [.Seen, .Ba, .Ain],
    [.Seen, .Nun, .Alif, .Ba, .Lam],
    [.Fa, .Ya],
    [.Kaf, .Lam],
    [.Seen, .Nun, .Ba, .Lam, .Ha],
    [.Mim, .Alif, .Ya, .Ha],
    [.Hha, .Ba, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Dad, .Alif, .Ain, .Fa],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_260_pair : verseCount .Arabic v0_260 = 97 ∧ verseTotal .Arabic v0_260 = 5953 := ⟨rfl, rfl⟩

/-- 2:262 (Pym 92, 5481). -/
def v0_261 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Mim, .Alif],
    [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Alif, .Dhal, .Ya],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_261_pair : verseCount .Arabic v0_261 = 92 ∧ verseTotal .Arabic v0_261 = 5481 := ⟨rfl, rfl⟩

/-- 2:263 (Pym 44, 5381). -/
def v0_262 : VerseOf .Arabic := [
    [.Qaf, .Waw, .Lam],
    [.Mim, .Ain, .Ra, .Waw, .Fa],
    [.Waw, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Sad, .Dal, .Qaf, .Ha],
    [.Ya, .Ta, .Ba, .Ain, .Ha, .Alif],
    [.Alif, .Dhal, .Ya],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Nun, .Ya],
    [.Hha, .Lam, .Ya, .Mim]
  ]
theorem v0_262_pair : verseCount .Arabic v0_262 = 44 ∧ verseTotal .Arabic v0_262 = 5381 := ⟨rfl, rfl⟩

/-- 2:264 (Pym 174, 10420). -/
def v0_263 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ba, .Tta, .Lam, .Waw, .Alif],
    [.Sad, .Dal, .Qaf, .Alif, .Ta, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Dhal, .Ya],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Nun, .Fa, .Qaf],
    [.Mim, .Alif, .Lam, .Ha],
    [.Ra, .Ya, .Alif, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Fa, .Mim, .Tha, .Lam, .Ha],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Sad, .Fa, .Waw, .Alif, .Nun],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Alif, .Ba],
    [.Fa, .Alif, .Sad, .Alif, .Ba, .Ha],
    [.Waw, .Alif, .Ba, .Lam],
    [.Fa, .Ta, .Ra, .Kaf, .Ha],
    [.Sad, .Lam, .Dal, .Alif],
    [.Lam, .Alif],
    [.Ya, .Qaf, .Dal, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Mim, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_263_pair : verseCount .Arabic v0_263 = 174 ∧ verseTotal .Arabic v0_263 = 10420 := ⟨rfl, rfl⟩

/-- 2:265 (Pym 123, 10773). -/
def v0_264 : VerseOf .Arabic := [
    [.Waw, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Mim, .Ra, .Dad, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ta, .Tha, .Ba, .Ya, .Ta, .Alif],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Jim, .Nun, .Ha],
    [.Ba, .Ra, .Ba, .Waw, .Ha],
    [.Alif, .Sad, .Alif, .Ba, .Ha, .Alif],
    [.Waw, .Alif, .Ba, .Lam],
    [.Fa, .Alif, .Ta, .Ta],
    [.Alif, .Kaf, .Lam, .Ha, .Alif],
    [.Dad, .Ain, .Fa, .Ya, .Nun],
    [.Fa, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Sad, .Ba, .Ha, .Alif],
    [.Waw, .Alif, .Ba, .Lam],
    [.Fa, .Tta, .Lam],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_264_pair : verseCount .Arabic v0_264 = 123 ∧ verseTotal .Arabic v0_264 = 10773 := ⟨rfl, rfl⟩

/-- 2:266 (Pym 148, 12002). -/
def v0_265 : VerseOf .Arabic := [
    [.Alif, .Ya, .Waw, .Dal],
    [.Alif, .Hha, .Dal, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Ha],
    [.Jim, .Nun, .Ha],
    [.Mim, .Nun],
    [.Nun, .Kha, .Ya, .Lam],
    [.Waw, .Alif, .Ain, .Nun, .Alif, .Ba],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Lam, .Ha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Tha, .Mim, .Ra, .Alif, .Ta],
    [.Waw, .Alif, .Sad, .Alif, .Ba, .Ha],
    [.Alif, .Lam, .Kaf, .Ba, .Ra],
    [.Waw, .Lam, .Ha],
    [.Dhal, .Ra, .Ya, .Ha],
    [.Dad, .Ain, .Fa, .Alif, .Alif],
    [.Fa, .Alif, .Sad, .Alif, .Ba, .Ha, .Alif],
    [.Alif, .Ain, .Sad, .Alif, .Ra],
    [.Fa, .Ya, .Ha],
    [.Nun, .Alif, .Ra],
    [.Fa, .Alif, .Hha, .Ta, .Ra, .Qaf, .Ta],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_265_pair : verseCount .Arabic v0_265 = 148 ∧ verseTotal .Arabic v0_265 = 12002 := ⟨rfl, rfl⟩

/-- 2:267 (Pym 125, 12514). -/
def v0_266 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Tta, .Ya, .Ba, .Alif, .Ta],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta, .Mim],
    [.Waw, .Mim, .Mim, .Alif],
    [.Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ya, .Mim, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Tha],
    [.Mim, .Nun, .Ha],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Waw, .Lam, .Seen, .Ta, .Mim],
    [.Ba, .Alif, .Kha, .Dhal, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Ghain, .Mim, .Dad, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Nun, .Ya],
    [.Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_266_pair : verseCount .Arabic v0_266 = 125 ∧ verseTotal .Arabic v0_266 = 12514 := ⟨rfl, rfl⟩

/-- 2:268 (Pym 68, 4608). -/
def v0_267 : VerseOf .Arabic := [
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Ya, .Ain, .Dal, .Kaf, .Mim],
    [.Alif, .Lam, .Fa, .Qaf, .Ra],
    [.Waw, .Ya, .Alif, .Mim, .Ra, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Fa, .Hha, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Dal, .Kaf, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Mim, .Nun, .Ha],
    [.Waw, .Fa, .Dad, .Lam, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_267_pair : verseCount .Arabic v0_267 = 68 ∧ verseTotal .Arabic v0_267 = 4608 := ⟨rfl, rfl⟩

/-- 2:269 (Pym 65, 4810). -/
def v0_268 : VerseOf .Arabic := [
    [.Ya, .Waw, .Ta, .Ya],
    [.Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Mim, .Nun],
    [.Ya, .Waw, .Ta],
    [.Alif, .Lam, .Hha, .Kaf, .Mim, .Ha],
    [.Fa, .Qaf, .Dal],
    [.Alif, .Waw, .Ta, .Ya],
    [.Kha, .Ya, .Ra, .Alif],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Alif],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Alif, .Lam, .Ba, .Alif, .Ba]
  ]
theorem v0_268_pair : verseCount .Arabic v0_268 = 65 ∧ verseTotal .Arabic v0_268 = 4810 := ⟨rfl, rfl⟩

/-- 2:270 (Pym 57, 5402). -/
def v0_269 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Fa, .Qaf, .Ta, .Mim],
    [.Mim, .Nun],
    [.Nun, .Fa, .Qaf, .Ha],
    [.Alif, .Waw],
    [.Nun, .Dhal, .Ra, .Ta, .Mim],
    [.Mim, .Nun],
    [.Nun, .Dhal, .Ra],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim, .Ha],
    [.Waw, .Mim, .Alif],
    [.Lam, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun],
    [.Mim, .Nun],
    [.Alif, .Nun, .Sad, .Alif, .Ra]
  ]
theorem v0_269_pair : verseCount .Arabic v0_269 = 57 ∧ verseTotal .Arabic v0_269 = 5402 := ⟨rfl, rfl⟩

/-- 2:271 (Pym 89, 7373). -/
def v0_270 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ta, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Dal, .Qaf, .Alif, .Ta],
    [.Fa, .Nun, .Ain, .Mim, .Alif],
    [.Ha, .Ya],
    [.Waw, .Alif, .Nun],
    [.Ta, .Kha, .Fa, .Waw, .Ha, .Alif],
    [.Waw, .Ta, .Waw, .Ta, .Waw, .Ha, .Alif],
    [.Alif, .Lam, .Fa, .Qaf, .Ra, .Alif, .Alif],
    [.Fa, .Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ya, .Kaf, .Fa, .Ra],
    [.Ain, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_270_pair : verseCount .Arabic v0_270 = 89 ∧ verseTotal .Arabic v0_270 = 7373 := ⟨rfl, rfl⟩

/-- 2:272 (Pym 112, 8818). -/
def v0_271 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Ha, .Dal, .Alif, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Fa, .Lam, .Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Waw, .Jim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Ya, .Waw, .Fa],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_271_pair : verseCount .Arabic v0_271 = 112 ∧ verseTotal .Arabic v0_271 = 8818 := ⟨rfl, rfl⟩

/-- 2:273 (Pym 134, 9919). -/
def v0_272 : VerseOf .Arabic := [
    [.Lam, .Lam, .Fa, .Qaf, .Ra, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Hha, .Sad, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Dad, .Ra, .Ba, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Hha, .Seen, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam],
    [.Alif, .Ghain, .Nun, .Ya, .Alif, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ta, .Ain, .Fa, .Fa],
    [.Ta, .Ain, .Ra, .Fa, .Ha, .Mim],
    [.Ba, .Seen, .Ya, .Mim, .Alif, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Alif, .Lam, .Hha, .Alif, .Fa, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ha],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_272_pair : verseCount .Arabic v0_272 = 134 ∧ verseTotal .Arabic v0_272 = 9919 := ⟨rfl, rfl⟩

/-- 2:274 (Pym 79, 3905). -/
def v0_273 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Seen, .Ra, .Alif],
    [.Waw, .Ain, .Lam, .Alif, .Nun, .Ya, .Ha],
    [.Fa, .Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_273_pair : verseCount .Arabic v0_273 = 79 ∧ verseTotal .Arabic v0_273 = 3905 := ⟨rfl, rfl⟩

/-- 2:275 (Pym 186, 10993). -/
def v0_274 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Ra, .Ba, .Alif],
    [.Lam, .Alif],
    [.Ya, .Qaf, .Waw, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ta, .Kha, .Ba, .Tta, .Ha],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Ba, .Ya, .Ain],
    [.Mim, .Tha, .Lam],
    [.Alif, .Lam, .Ra, .Ba, .Alif],
    [.Waw, .Alif, .Hha, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ba, .Ya, .Ain],
    [.Waw, .Hha, .Ra, .Mim],
    [.Alif, .Lam, .Ra, .Ba, .Alif],
    [.Fa, .Mim, .Nun],
    [.Jim, .Alif, .Alif, .Ha],
    [.Mim, .Waw, .Ain, .Zah, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Fa, .Alif, .Nun, .Ta, .Ha, .Ya],
    [.Fa, .Lam, .Ha],
    [.Mim, .Alif],
    [.Seen, .Lam, .Fa],
    [.Waw, .Alif, .Mim, .Ra, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ain, .Alif, .Dal],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_274_pair : verseCount .Arabic v0_274 = 186 ∧ verseTotal .Arabic v0_274 = 10993 := ⟨rfl, rfl⟩

/-- 2:276 (Pym 45, 2337). -/
def v0_275 : VerseOf .Arabic := [
    [.Ya, .Mim, .Hha, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Ba, .Alif],
    [.Waw, .Ya, .Ra, .Ba, .Ya],
    [.Alif, .Lam, .Sad, .Dal, .Qaf, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Kaf, .Lam],
    [.Kaf, .Fa, .Alif, .Ra],
    [.Alif, .Tha, .Ya, .Mim]
  ]
theorem v0_275_pair : verseCount .Arabic v0_275 = 45 ∧ verseTotal .Arabic v0_275 = 2337 := ⟨rfl, rfl⟩

/-- 2:277 (Pym 87, 4230). -/
def v0_276 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Waw, .Alif, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_276_pair : verseCount .Arabic v0_276 = 87 ∧ verseTotal .Arabic v0_276 = 4230 := ⟨rfl, rfl⟩

/-- 2:278 (Pym 54, 3638). -/
def v0_277 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Dhal, .Ra, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ba, .Qaf, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Ba, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_277_pair : verseCount .Arabic v0_277 = 54 ∧ verseTotal .Arabic v0_277 = 3638 := ⟨rfl, rfl⟩

/-- 2:279 (Pym 72, 6695). -/
def v0_278 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Fa, .Ain, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Dhal, .Nun, .Waw, .Alif],
    [.Ba, .Hha, .Ra, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ba, .Ta, .Mim],
    [.Fa, .Lam, .Kaf, .Mim],
    [.Ra, .Alif, .Waw, .Seen],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Zah, .Lam, .Mim, .Waw, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_278_pair : verseCount .Arabic v0_278 = 72 ∧ verseTotal .Arabic v0_278 = 6695 := ⟨rfl, rfl⟩

/-- 2:280 (Pym 52, 5475). -/
def v0_279 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Dhal, .Waw],
    [.Ain, .Seen, .Ra, .Ha],
    [.Fa, .Nun, .Zah, .Ra, .Ha],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ya, .Seen, .Ra, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Dal, .Qaf, .Waw, .Alif],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_279_pair : verseCount .Arabic v0_279 = 52 ∧ verseTotal .Arabic v0_279 = 5475 := ⟨rfl, rfl⟩

/-- 2:281 (Pym 54, 4419). -/
def v0_280 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Ya, .Waw, .Mim, .Alif],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Ta, .Waw, .Fa, .Ya],
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_280_pair : verseCount .Arabic v0_280 = 54 ∧ verseTotal .Arabic v0_280 = 4419 := ⟨rfl, rfl⟩

/-- 2:282 (Pym 551, 39227) — word-decomposed (long verse). -/
def v0_281_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_281_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_281_w2 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_281_w3 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_281_w4 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_281_w5 : WordOf .Arabic := [.Ta, .Dal, .Alif, .Ya, .Nun, .Ta, .Mim]
def v0_281_w6 : WordOf .Arabic := [.Ba, .Dal, .Ya, .Nun]
def v0_281_w7 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_281_w8 : WordOf .Arabic := [.Alif, .Jim, .Lam]
def v0_281_w9 : WordOf .Arabic := [.Mim, .Seen, .Mim, .Ya]
def v0_281_w10 : WordOf .Arabic := [.Fa, .Alif, .Kaf, .Ta, .Ba, .Waw, .Ha]
def v0_281_w11 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Kaf, .Ta, .Ba]
def v0_281_w12 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Kaf, .Mim]
def v0_281_w13 : WordOf .Arabic := [.Kaf, .Alif, .Ta, .Ba]
def v0_281_w14 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Ain, .Dal, .Lam]
def v0_281_w15 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_281_w16 : WordOf .Arabic := [.Ya, .Alif, .Ba]
def v0_281_w17 : WordOf .Arabic := [.Kaf, .Alif, .Ta, .Ba]
def v0_281_w18 : WordOf .Arabic := [.Alif, .Nun]
def v0_281_w19 : WordOf .Arabic := [.Ya, .Kaf, .Ta, .Ba]
def v0_281_w20 : WordOf .Arabic := [.Kaf, .Mim, .Alif]
def v0_281_w21 : WordOf .Arabic := [.Ain, .Lam, .Mim, .Ha]
def v0_281_w22 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_281_w23 : WordOf .Arabic := [.Fa, .Lam, .Ya, .Kaf, .Ta, .Ba]
def v0_281_w24 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Mim, .Lam, .Lam]
def v0_281_w25 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya]
def v0_281_w26 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha]
def v0_281_w27 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_281_w28 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Ta, .Qaf]
def v0_281_w29 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_281_w30 : WordOf .Arabic := [.Ra, .Ba, .Ha]
def v0_281_w31 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_281_w32 : WordOf .Arabic := [.Ya, .Ba, .Kha, .Seen]
def v0_281_w33 : WordOf .Arabic := [.Mim, .Nun, .Ha]
def v0_281_w34 : WordOf .Arabic := [.Shin, .Ya, .Ya, .Alif]
def v0_281_w35 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_281_w36 : WordOf .Arabic := [.Kaf, .Alif, .Nun]
def v0_281_w37 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya]
def v0_281_w38 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha]
def v0_281_w39 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Qaf]
def v0_281_w40 : WordOf .Arabic := [.Seen, .Fa, .Ya, .Ha, .Alif]
def v0_281_w41 : WordOf .Arabic := [.Alif, .Waw]
def v0_281_w42 : WordOf .Arabic := [.Dad, .Ain, .Ya, .Fa, .Alif]
def v0_281_w43 : WordOf .Arabic := [.Alif, .Waw]
def v0_281_w44 : WordOf .Arabic := [.Lam, .Alif]
def v0_281_w45 : WordOf .Arabic := [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain]
def v0_281_w46 : WordOf .Arabic := [.Alif, .Nun]
def v0_281_w47 : WordOf .Arabic := [.Ya, .Mim, .Lam]
def v0_281_w48 : WordOf .Arabic := [.Ha, .Waw]
def v0_281_w49 : WordOf .Arabic := [.Fa, .Lam, .Ya, .Mim, .Lam, .Lam]
def v0_281_w50 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Ha]
def v0_281_w51 : WordOf .Arabic := [.Ba, .Alif, .Lam, .Ain, .Dal, .Lam]
def v0_281_w52 : WordOf .Arabic := [.Waw, .Alif, .Seen, .Ta, .Shin, .Ha, .Dal, .Waw, .Alif]
def v0_281_w53 : WordOf .Arabic := [.Shin, .Ha, .Ya, .Dal, .Ya, .Nun]
def v0_281_w54 : WordOf .Arabic := [.Mim, .Nun]
def v0_281_w55 : WordOf .Arabic := [.Ra, .Jim, .Alif, .Lam, .Kaf, .Mim]
def v0_281_w56 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_281_w57 : WordOf .Arabic := [.Lam, .Mim]
def v0_281_w58 : WordOf .Arabic := [.Ya, .Kaf, .Waw, .Nun, .Alif]
def v0_281_w59 : WordOf .Arabic := [.Ra, .Jim, .Lam, .Ya, .Nun]
def v0_281_w60 : WordOf .Arabic := [.Fa, .Ra, .Jim, .Lam]
def v0_281_w61 : WordOf .Arabic := [.Waw, .Alif, .Mim, .Ra, .Alif, .Ta, .Alif, .Nun]
def v0_281_w62 : WordOf .Arabic := [.Mim, .Mim, .Nun]
def v0_281_w63 : WordOf .Arabic := [.Ta, .Ra, .Dad, .Waw, .Nun]
def v0_281_w64 : WordOf .Arabic := [.Mim, .Nun]
def v0_281_w65 : WordOf .Arabic := [.Alif, .Lam, .Shin, .Ha, .Dal, .Alif, .Alif]
def v0_281_w66 : WordOf .Arabic := [.Alif, .Nun]
def v0_281_w67 : WordOf .Arabic := [.Ta, .Dad, .Lam]
def v0_281_w68 : WordOf .Arabic := [.Alif, .Hha, .Dal, .Alif, .Ha, .Mim, .Alif]
def v0_281_w69 : WordOf .Arabic := [.Fa, .Ta, .Dhal, .Kaf, .Ra]
def v0_281_w70 : WordOf .Arabic := [.Alif, .Hha, .Dal, .Alif, .Ha, .Mim, .Alif]
def v0_281_w71 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya]
def v0_281_w72 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_281_w73 : WordOf .Arabic := [.Ya, .Alif, .Ba]
def v0_281_w74 : WordOf .Arabic := [.Alif, .Lam, .Shin, .Ha, .Dal, .Alif, .Alif]
def v0_281_w75 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_281_w76 : WordOf .Arabic := [.Mim, .Alif]
def v0_281_w77 : WordOf .Arabic := [.Dal, .Ain, .Waw, .Alif]
def v0_281_w78 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_281_w79 : WordOf .Arabic := [.Ta, .Seen, .Alif, .Mim, .Waw, .Alif]
def v0_281_w80 : WordOf .Arabic := [.Alif, .Nun]
def v0_281_w81 : WordOf .Arabic := [.Ta, .Kaf, .Ta, .Ba, .Waw, .Ha]
def v0_281_w82 : WordOf .Arabic := [.Sad, .Ghain, .Ya, .Ra, .Alif]
def v0_281_w83 : WordOf .Arabic := [.Alif, .Waw]
def v0_281_w84 : WordOf .Arabic := [.Kaf, .Ba, .Ya, .Ra, .Alif]
def v0_281_w85 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_281_w86 : WordOf .Arabic := [.Alif, .Jim, .Lam, .Ha]
def v0_281_w87 : WordOf .Arabic := [.Dhal, .Lam, .Kaf, .Mim]
def v0_281_w88 : WordOf .Arabic := [.Alif, .Qaf, .Seen, .Tta]
def v0_281_w89 : WordOf .Arabic := [.Ain, .Nun, .Dal]
def v0_281_w90 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_281_w91 : WordOf .Arabic := [.Waw, .Alif, .Qaf, .Waw, .Mim]
def v0_281_w92 : WordOf .Arabic := [.Lam, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha]
def v0_281_w93 : WordOf .Arabic := [.Waw, .Alif, .Dal, .Nun, .Ya]
def v0_281_w94 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_281_w95 : WordOf .Arabic := [.Ta, .Ra, .Ta, .Alif, .Ba, .Waw, .Alif]
def v0_281_w96 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_281_w97 : WordOf .Arabic := [.Alif, .Nun]
def v0_281_w98 : WordOf .Arabic := [.Ta, .Kaf, .Waw, .Nun]
def v0_281_w99 : WordOf .Arabic := [.Ta, .Jim, .Alif, .Ra, .Ha]
def v0_281_w100 : WordOf .Arabic := [.Hha, .Alif, .Dad, .Ra, .Ha]
def v0_281_w101 : WordOf .Arabic := [.Ta, .Dal, .Ya, .Ra, .Waw, .Nun, .Ha, .Alif]
def v0_281_w102 : WordOf .Arabic := [.Ba, .Ya, .Nun, .Kaf, .Mim]
def v0_281_w103 : WordOf .Arabic := [.Fa, .Lam, .Ya, .Seen]
def v0_281_w104 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_281_w105 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Hha]
def v0_281_w106 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_281_w107 : WordOf .Arabic := [.Ta, .Kaf, .Ta, .Ba, .Waw, .Ha, .Alif]
def v0_281_w108 : WordOf .Arabic := [.Waw, .Alif, .Shin, .Ha, .Dal, .Waw, .Alif]
def v0_281_w109 : WordOf .Arabic := [.Alif, .Dhal, .Alif]
def v0_281_w110 : WordOf .Arabic := [.Ta, .Ba, .Alif, .Ya, .Ain, .Ta, .Mim]
def v0_281_w111 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_281_w112 : WordOf .Arabic := [.Ya, .Dad, .Alif, .Ra]
def v0_281_w113 : WordOf .Arabic := [.Kaf, .Alif, .Ta, .Ba]
def v0_281_w114 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_281_w115 : WordOf .Arabic := [.Shin, .Ha, .Ya, .Dal]
def v0_281_w116 : WordOf .Arabic := [.Waw, .Alif, .Nun]
def v0_281_w117 : WordOf .Arabic := [.Ta, .Fa, .Ain, .Lam, .Waw, .Alif]
def v0_281_w118 : WordOf .Arabic := [.Fa, .Alif, .Nun, .Ha]
def v0_281_w119 : WordOf .Arabic := [.Fa, .Seen, .Waw, .Qaf]
def v0_281_w120 : WordOf .Arabic := [.Ba, .Kaf, .Mim]
def v0_281_w121 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif]
def v0_281_w122 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_281_w123 : WordOf .Arabic := [.Waw, .Ya, .Ain, .Lam, .Mim, .Kaf, .Mim]
def v0_281_w124 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_281_w125 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_281_w126 : WordOf .Arabic := [.Ba, .Kaf, .Lam]
def v0_281_w127 : WordOf .Arabic := [.Shin, .Ya, .Alif]
def v0_281_w128 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim]
def v0_281 : VerseOf .Arabic := [v0_281_w0, v0_281_w1, v0_281_w2, v0_281_w3, v0_281_w4, v0_281_w5, v0_281_w6, v0_281_w7, v0_281_w8, v0_281_w9, v0_281_w10, v0_281_w11, v0_281_w12, v0_281_w13, v0_281_w14, v0_281_w15, v0_281_w16, v0_281_w17, v0_281_w18, v0_281_w19, v0_281_w20, v0_281_w21, v0_281_w22, v0_281_w23, v0_281_w24, v0_281_w25, v0_281_w26, v0_281_w27, v0_281_w28, v0_281_w29, v0_281_w30, v0_281_w31, v0_281_w32, v0_281_w33, v0_281_w34, v0_281_w35, v0_281_w36, v0_281_w37, v0_281_w38, v0_281_w39, v0_281_w40, v0_281_w41, v0_281_w42, v0_281_w43, v0_281_w44, v0_281_w45, v0_281_w46, v0_281_w47, v0_281_w48, v0_281_w49, v0_281_w50, v0_281_w51, v0_281_w52, v0_281_w53, v0_281_w54, v0_281_w55, v0_281_w56, v0_281_w57, v0_281_w58, v0_281_w59, v0_281_w60, v0_281_w61, v0_281_w62, v0_281_w63, v0_281_w64, v0_281_w65, v0_281_w66, v0_281_w67, v0_281_w68, v0_281_w69, v0_281_w70, v0_281_w71, v0_281_w72, v0_281_w73, v0_281_w74, v0_281_w75, v0_281_w76, v0_281_w77, v0_281_w78, v0_281_w79, v0_281_w80, v0_281_w81, v0_281_w82, v0_281_w83, v0_281_w84, v0_281_w85, v0_281_w86, v0_281_w87, v0_281_w88, v0_281_w89, v0_281_w90, v0_281_w91, v0_281_w92, v0_281_w93, v0_281_w94, v0_281_w95, v0_281_w96, v0_281_w97, v0_281_w98, v0_281_w99, v0_281_w100, v0_281_w101, v0_281_w102, v0_281_w103, v0_281_w104, v0_281_w105, v0_281_w106, v0_281_w107, v0_281_w108, v0_281_w109, v0_281_w110, v0_281_w111, v0_281_w112, v0_281_w113, v0_281_w114, v0_281_w115, v0_281_w116, v0_281_w117, v0_281_w118, v0_281_w119, v0_281_w120, v0_281_w121, v0_281_w122, v0_281_w123, v0_281_w124, v0_281_w125, v0_281_w126, v0_281_w127, v0_281_w128]
theorem v0_281_pair : verseCount .Arabic v0_281 = 551 ∧ verseTotal .Arabic v0_281 = 39227 := ⟨rfl, rfl⟩

/-- 2:283 (Pym 138, 11428). -/
def v0_282 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ain, .Lam, .Ya],
    [.Seen, .Fa, .Ra],
    [.Waw, .Lam, .Mim],
    [.Ta, .Jim, .Dal, .Waw, .Alif],
    [.Kaf, .Alif, .Ta, .Ba, .Alif],
    [.Fa, .Ra, .Ha, .Alif, .Nun],
    [.Mim, .Qaf, .Ba, .Waw, .Dad, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Mim, .Nun],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Ba, .Ain, .Dad, .Alif],
    [.Fa, .Lam, .Ya, .Waw, .Dal],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Waw, .Ta, .Mim, .Nun],
    [.Alif, .Mim, .Alif, .Nun, .Ta, .Ha],
    [.Waw, .Lam, .Ya, .Ta, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Ta, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Kaf, .Ta, .Mim, .Ha, .Alif],
    [.Fa, .Alif, .Nun, .Ha],
    [.Alif, .Tha, .Mim],
    [.Qaf, .Lam, .Ba, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_282_pair : verseCount .Arabic v0_282 = 138 ∧ verseTotal .Arabic v0_282 = 11428 := ⟨rfl, rfl⟩

/-- 2:284 (Pym 103, 7917). -/
def v0_283 : VerseOf .Arabic := [
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Nun],
    [.Ta, .Ba, .Dal, .Waw, .Alif],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Waw],
    [.Ta, .Kha, .Fa, .Waw, .Ha],
    [.Ya, .Hha, .Alif, .Seen, .Ba, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Ain, .Dhal, .Ba],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_283_pair : verseCount .Arabic v0_283 = 103 ∧ verseTotal .Arabic v0_283 = 7917 := ⟨rfl, rfl⟩

/-- 2:285 (Pym 118, 6041). -/
def v0_284 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ta, .Ha],
    [.Waw, .Kaf, .Ta, .Ba, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Lam, .Alif],
    [.Nun, .Fa, .Ra, .Qaf],
    [.Ba, .Ya, .Nun],
    [.Alif, .Hha, .Dal],
    [.Mim, .Nun],
    [.Ra, .Seen, .Lam, .Ha],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Waw, .Alif, .Tta, .Ain, .Nun, .Alif],
    [.Ghain, .Fa, .Ra, .Alif, .Nun, .Kaf],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_284_pair : verseCount .Arabic v0_284 = 118 ∧ verseTotal .Arabic v0_284 = 6041 := ⟨rfl, rfl⟩

/-- 2:286 (Pym 196, 12855). -/
def v0_285 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Kaf, .Lam, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Nun, .Fa, .Seen, .Alif],
    [.Alif, .Lam, .Alif],
    [.Waw, .Seen, .Ain, .Ha, .Alif],
    [.Lam, .Ha, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Waw, .Ain, .Lam, .Ya, .Ha, .Alif],
    [.Mim, .Alif],
    [.Alif, .Kaf, .Ta, .Seen, .Ba, .Ta],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ta, .Waw, .Alif, .Kha, .Dhal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Seen, .Ya, .Nun, .Alif],
    [.Alif, .Waw],
    [.Alif, .Kha, .Tta, .Alif, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Mim, .Lam],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Sad, .Ra, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Hha, .Mim, .Lam, .Ta, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Nun, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Mim, .Lam, .Nun, .Alif],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Tta, .Alif, .Qaf, .Ha],
    [.Lam, .Nun, .Alif],
    [.Ba, .Ha],
    [.Waw, .Alif, .Ain, .Fa],
    [.Ain, .Nun, .Alif],
    [.Waw, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Waw, .Alif, .Ra, .Hha, .Mim, .Nun, .Alif],
    [.Alif, .Nun, .Ta],
    [.Mim, .Waw, .Lam, .Alif, .Nun, .Alif],
    [.Fa, .Alif, .Nun, .Sad, .Ra, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_285_pair : verseCount .Arabic v0_285 = 196 ∧ verseTotal .Arabic v0_285 = 12855 := ⟨rfl, rfl⟩
