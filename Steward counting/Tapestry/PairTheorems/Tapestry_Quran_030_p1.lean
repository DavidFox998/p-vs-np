/-!
# The Tapestry — Quran 030, part 1 of 1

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


/-- 30:1 (Pym 22, 857). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Lam, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 22 ∧ verseTotal .Arabic v0_0 = 857 := ⟨rfl, rfl⟩

/-- 30:2 (Pym 9, 1709). -/
def v0_1 : VerseOf .Arabic := [
    [.Ghain, .Lam, .Ba, .Ta],
    [.Alif, .Lam, .Ra, .Waw, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 9 ∧ verseTotal .Arabic v0_1 = 1709 := ⟨rfl, rfl⟩

/-- 30:3 (Pym 31, 3639). -/
def v0_2 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Alif, .Dal, .Nun, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Ghain, .Lam, .Ba, .Ha, .Mim],
    [.Seen, .Ya, .Ghain, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 31 ∧ verseTotal .Arabic v0_2 = 3639 := ⟨rfl, rfl⟩

/-- 30:4 (Pym 46, 3156). -/
def v0_3 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Ba, .Dad, .Ain],
    [.Seen, .Nun, .Ya, .Nun],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Waw, .Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Fa, .Ra, .Hha],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 46 ∧ verseTotal .Arabic v0_3 = 3156 := ⟨rfl, rfl⟩

/-- 30:5 (Pym 33, 1591). -/
def v0_4 : VerseOf .Arabic := [
    [.Ba, .Nun, .Sad, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Nun, .Sad, .Ra],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 33 ∧ verseTotal .Arabic v0_4 = 1591 := ⟨rfl, rfl⟩

/-- 30:6 (Pym 42, 2254). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Kha, .Lam, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Dal, .Ha],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 42 ∧ verseTotal .Arabic v0_5 = 2254 := ⟨rfl, rfl⟩

/-- 30:7 (Pym 44, 3774). -/
def v0_6 : VerseOf .Arabic := [
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Zah, .Alif, .Ha, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Mim],
    [.Ghain, .Alif, .Fa, .Lam, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 44 ∧ verseTotal .Arabic v0_6 = 3774 := ⟨rfl, rfl⟩

/-- 30:8 (Pym 98, 5840). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Lam, .Qaf, .Alif, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 98 ∧ verseTotal .Arabic v0_7 = 5840 := ⟨rfl, rfl⟩

/-- 30:9 (Pym 152, 12034). -/
def v0_8 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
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
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Tha, .Alif, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ain, .Mim, .Ra, .Waw, .Ha, .Alif],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Mim, .Mim, .Alif],
    [.Ain, .Mim, .Ra, .Waw, .Ha, .Alif],
    [.Waw, .Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Ra, .Seen, .Lam, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ya, .Zah, .Lam, .Mim, .Ha, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 152 ∧ verseTotal .Arabic v0_8 = 12034 := ⟨rfl, rfl⟩

/-- 30:10 (Pym 60, 3658). -/
def v0_9 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Alif, .Alif, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Waw, .Alif, .Ya],
    [.Alif, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 60 ∧ verseTotal .Arabic v0_9 = 3658 := ⟨rfl, rfl⟩

/-- 30:11 (Pym 32, 2798). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Dal, .Alif],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Tha, .Mim],
    [.Ya, .Ain, .Ya, .Dal, .Ha],
    [.Tha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 32 ∧ verseTotal .Arabic v0_10 = 2798 := ⟨rfl, rfl⟩

/-- 30:12 (Pym 26, 1247). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ta, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Ya, .Ba, .Lam, .Seen],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 26 ∧ verseTotal .Arabic v0_11 = 1247 := ⟨rfl, rfl⟩

/-- 30:13 (Pym 43, 2372). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Ha, .Mim],
    [.Shin, .Fa, .Ain, .Alif, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Shin, .Ra, .Kaf, .Alif, .Ya, .Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 43 ∧ verseTotal .Arabic v0_12 = 2372 := ⟨rfl, rfl⟩

/-- 30:14 (Pym 26, 2387). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ta, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Ta, .Fa, .Ra, .Qaf, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 26 ∧ verseTotal .Arabic v0_13 = 2387 := ⟨rfl, rfl⟩

/-- 30:15 (Pym 43, 3227). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Fa, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ra, .Waw, .Dad, .Ha],
    [.Ya, .Hha, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 43 ∧ verseTotal .Arabic v0_14 = 3227 := ⟨rfl, rfl⟩

/-- 30:16 (Pym 58, 5466). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Lam, .Qaf, .Alif, .Alif],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Mim, .Hha, .Dad, .Ra, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 58 ∧ verseTotal .Arabic v0_15 = 5466 := ⟨rfl, rfl⟩

/-- 30:17 (Pym 28, 1521). -/
def v0_16 : VerseOf .Arabic := [
    [.Fa, .Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Ya, .Nun],
    [.Ta, .Mim, .Seen, .Waw, .Nun],
    [.Waw, .Hha, .Ya, .Nun],
    [.Ta, .Sad, .Ba, .Hha, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 28 ∧ verseTotal .Arabic v0_16 = 1521 := ⟨rfl, rfl⟩

/-- 30:18 (Pym 39, 3813). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ain, .Shin, .Ya, .Alif],
    [.Waw, .Hha, .Ya, .Nun],
    [.Ta, .Zah, .Ha, .Ra, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 39 ∧ verseTotal .Arabic v0_17 = 3813 := ⟨rfl, rfl⟩

/-- 30:19 (Pym 60, 6511). -/
def v0_18 : VerseOf .Arabic := [
    [.Ya, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Hha, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ya, .Ta],
    [.Waw, .Ya, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Mim, .Ya, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Ya],
    [.Waw, .Ya, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Ta, .Kha, .Ra, .Jim, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 60 ∧ verseTotal .Arabic v0_18 = 6511 := ⟨rfl, rfl⟩

/-- 30:20 (Pym 40, 5688). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Nun],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ta, .Ra, .Alif, .Ba],
    [.Tha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ba, .Shin, .Ra],
    [.Ta, .Nun, .Ta, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 40 ∧ verseTotal .Arabic v0_19 = 5688 := ⟨rfl, rfl⟩

/-- 30:21 (Pym 83, 5178). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif],
    [.Lam, .Ta, .Seen, .Kaf, .Nun, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Jim, .Ain, .Lam],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Mim, .Waw, .Dal, .Ha],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 83 ∧ verseTotal .Arabic v0_20 = 5178 := ⟨rfl, rfl⟩

/-- 30:22 (Pym 67, 6287). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Kha, .Ta, .Lam, .Alif, .Fa],
    [.Alif, .Lam, .Seen, .Nun, .Ta, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Waw, .Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 67 ∧ verseTotal .Arabic v0_21 = 6287 := ⟨rfl, rfl⟩

/-- 30:23 (Pym 64, 5326). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Mim, .Nun, .Alif, .Mim, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Alif, .Ba, .Ta, .Ghain, .Alif, .Waw, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 64 ∧ verseTotal .Arabic v0_22 = 5326 := ⟨rfl, rfl⟩

/-- 30:24 (Pym 85, 5767). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Ya, .Ra, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Ba, .Ra, .Qaf],
    [.Kha, .Waw, .Fa, .Alif],
    [.Waw, .Tta, .Mim, .Ain, .Alif],
    [.Waw, .Ya, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Alif, .Alif],
    [.Fa, .Ya, .Hha, .Ya, .Ya],
    [.Ba, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 85 ∧ verseTotal .Arabic v0_23 = 5767 := ⟨rfl, rfl⟩

/-- 30:25 (Pym 65, 7565). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Tha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Dal, .Ain, .Alif, .Kaf, .Mim],
    [.Dal, .Ain, .Waw, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ta, .Kha, .Ra, .Jim, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 65 ∧ verseTotal .Arabic v0_24 = 7565 := ⟨rfl, rfl⟩

/-- 30:26 (Pym 31, 2490). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Lam],
    [.Lam, .Ha],
    [.Qaf, .Alif, .Nun, .Ta, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 31 ∧ verseTotal .Arabic v0_25 = 2490 := ⟨rfl, rfl⟩

/-- 30:27 (Pym 79, 5071). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ba, .Dal, .Alif],
    [.Alif, .Lam, .Kha, .Lam, .Qaf],
    [.Tha, .Mim],
    [.Ya, .Ain, .Ya, .Dal, .Ha],
    [.Waw, .Ha, .Waw],
    [.Alif, .Ha, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Alif, .Ain, .Lam, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 79 ∧ verseTotal .Arabic v0_26 = 5071 := ⟨rfl, rfl⟩

/-- 30:28 (Pym 113, 9315). -/
def v0_27 : VerseOf .Arabic := [
    [.Dad, .Ra, .Ba],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Tha, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Ha, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Mim, .Alif],
    [.Mim, .Lam, .Kaf, .Ta],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Alif],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Fa, .Alif, .Nun, .Ta, .Mim],
    [.Fa, .Ya, .Ha],
    [.Seen, .Waw, .Alif, .Alif],
    [.Ta, .Kha, .Alif, .Fa, .Waw, .Nun, .Ha, .Mim],
    [.Kaf, .Kha, .Ya, .Fa, .Ta, .Kaf, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Fa, .Sad, .Lam],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 113 ∧ verseTotal .Arabic v0_27 = 9315 := ⟨rfl, rfl⟩

/-- 30:29 (Pym 60, 5483). -/
def v0_28 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Alif, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ain, .Lam, .Mim],
    [.Fa, .Mim, .Nun],
    [.Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Alif, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Alif, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 60 ∧ verseTotal .Arabic v0_28 = 5483 := ⟨rfl, rfl⟩

/-- 30:30 (Pym 92, 5806). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Alif, .Qaf, .Mim],
    [.Waw, .Jim, .Ha, .Kaf],
    [.Lam, .Lam, .Dal, .Ya, .Nun],
    [.Hha, .Nun, .Ya, .Fa, .Alif],
    [.Fa, .Tta, .Ra, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Fa, .Tta, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ba, .Dal, .Ya, .Lam],
    [.Lam, .Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Ya, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 92 ∧ verseTotal .Arabic v0_29 = 5806 := ⟨rfl, rfl⟩

/-- 30:31 (Pym 48, 2308). -/
def v0_30 : VerseOf .Arabic := [
    [.Mim, .Nun, .Ya, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Ya, .Ha],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 48 ∧ verseTotal .Arabic v0_30 = 2308 := ⟨rfl, rfl⟩

/-- 30:32 (Pym 45, 2385). -/
def v0_31 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ra, .Qaf, .Waw, .Alif],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Shin, .Ya, .Ain, .Alif],
    [.Kaf, .Lam],
    [.Hha, .Zay, .Ba],
    [.Ba, .Mim, .Alif],
    [.Lam, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Ra, .Hha, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 45 ∧ verseTotal .Arabic v0_31 = 2385 := ⟨rfl, rfl⟩

/-- 30:33 (Pym 71, 6985). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Seen],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Dad, .Ra],
    [.Dal, .Ain, .Waw, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Mim, .Nun, .Ya, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Ya, .Ha],
    [.Tha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Dhal, .Alif, .Qaf, .Ha, .Mim],
    [.Mim, .Nun, .Ha],
    [.Ra, .Hha, .Mim, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ba, .Ra, .Ba, .Ha, .Mim],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 71 ∧ verseTotal .Arabic v0_32 = 6985 := ⟨rfl, rfl⟩

/-- 30:34 (Pym 34, 2716). -/
def v0_33 : VerseOf .Arabic := [
    [.Lam, .Ya, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ta, .Mim, .Ta, .Ain, .Waw, .Alif],
    [.Fa, .Seen, .Waw, .Fa],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 34 ∧ verseTotal .Arabic v0_33 = 2716 := ⟨rfl, rfl⟩

/-- 30:35 (Pym 43, 1791). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Fa, .Ha, .Waw],
    [.Ya, .Ta, .Kaf, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 43 ∧ verseTotal .Arabic v0_34 = 1791 := ⟨rfl, rfl⟩

/-- 30:36 (Pym 62, 4566). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Dhal, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ra, .Hha, .Mim, .Ha],
    [.Fa, .Ra, .Hha, .Waw, .Alif],
    [.Ba, .Ha, .Alif],
    [.Waw, .Alif, .Nun],
    [.Ta, .Sad, .Ba, .Ha, .Mim],
    [.Seen, .Ya, .Ya, .Ha],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Qaf, .Nun, .Tta, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 62 ∧ verseTotal .Arabic v0_35 = 4566 := ⟨rfl, rfl⟩

/-- 30:37 (Pym 57, 3253). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Seen, .Tta],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Qaf, .Dal, .Ra],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 57 ∧ verseTotal .Arabic v0_36 = 3253 := ⟨rfl, rfl⟩

/-- 30:38 (Pym 72, 5150). -/
def v0_37 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ta],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Hha, .Qaf, .Ha],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Ba, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Kha, .Ya, .Ra],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Waw, .Jim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 72 ∧ verseTotal .Arabic v0_37 = 5150 := ⟨rfl, rfl⟩

/-- 30:39 (Pym 87, 5308). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ta, .Ya, .Ta, .Mim],
    [.Mim, .Nun],
    [.Ra, .Ba, .Alif],
    [.Lam, .Ya, .Ra, .Ba, .Waw],
    [.Fa, .Ya],
    [.Alif, .Mim, .Waw, .Alif, .Lam],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Lam, .Alif],
    [.Ya, .Ra, .Ba, .Waw],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ta, .Ya, .Ta, .Mim],
    [.Mim, .Nun],
    [.Zay, .Kaf, .Alif, .Ha],
    [.Ta, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Waw, .Jim, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Dad, .Ain, .Fa, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 87 ∧ verseTotal .Arabic v0_38 = 5308 := ⟨rfl, rfl⟩

/-- 30:40 (Pym 85, 7819). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Mim, .Ya, .Ta, .Kaf, .Mim],
    [.Tha, .Mim],
    [.Ya, .Hha, .Ya, .Ya, .Kaf, .Mim],
    [.Ha, .Lam],
    [.Mim, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ya, .Fa, .Ain, .Lam],
    [.Mim, .Nun],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Waw, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 85 ∧ verseTotal .Arabic v0_39 = 7819 := ⟨rfl, rfl⟩

/-- 30:41 (Pym 67, 5712). -/
def v0_40 : VerseOf .Arabic := [
    [.Zah, .Ha, .Ra],
    [.Alif, .Lam, .Fa, .Seen, .Alif, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Ra],
    [.Waw, .Alif, .Lam, .Ba, .Hha, .Ra],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba, .Ta],
    [.Alif, .Ya, .Dal, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ya, .Dhal, .Ya, .Qaf, .Ha, .Mim],
    [.Ba, .Ain, .Dad],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 67 ∧ verseTotal .Arabic v0_40 = 5712 := ⟨rfl, rfl⟩

/-- 30:42 (Pym 57, 5596). -/
def v0_41 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Seen, .Ya, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Alif, .Nun, .Zah, .Ra, .Waw, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Kaf, .Alif, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 57 ∧ verseTotal .Arabic v0_41 = 5596 := ⟨rfl, rfl⟩

/-- 30:43 (Pym 56, 2772). -/
def v0_42 : VerseOf .Arabic := [
    [.Fa, .Alif, .Qaf, .Mim],
    [.Waw, .Jim, .Ha, .Kaf],
    [.Lam, .Lam, .Dal, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Ya, .Mim],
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
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Sad, .Dal, .Ain, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 56 ∧ verseTotal .Arabic v0_42 = 2772 := ⟨rfl, rfl⟩

/-- 30:44 (Pym 39, 1717). -/
def v0_43 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Kaf, .Fa, .Ra],
    [.Fa, .Ain, .Lam, .Ya, .Ha],
    [.Kaf, .Fa, .Ra, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Lam, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Ya, .Mim, .Ha, .Dal, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 39 ∧ verseTotal .Arabic v0_43 = 1717 := ⟨rfl, rfl⟩

/-- 30:45 (Pym 51, 3167). -/
def v0_44 : VerseOf .Arabic := [
    [.Lam, .Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 51 ∧ verseTotal .Arabic v0_44 = 3167 := ⟨rfl, rfl⟩

/-- 30:46 (Pym 83, 8796). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Nun],
    [.Ya, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Mim, .Ba, .Shin, .Ra, .Alif, .Ta],
    [.Waw, .Lam, .Ya, .Dhal, .Ya, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Lam, .Ta, .Jim, .Ra, .Ya],
    [.Alif, .Lam, .Fa, .Lam, .Kaf],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Waw, .Lam, .Ta, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 83 ∧ verseTotal .Arabic v0_45 = 8796 := ⟨rfl, rfl⟩

/-- 30:47 (Pym 87, 4647). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Ra, .Seen, .Lam, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha, .Mim],
    [.Fa, .Jim, .Alif, .Alif, .Waw, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Fa, .Alif, .Nun, .Ta, .Qaf, .Mim, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Jim, .Ra, .Mim, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun],
    [.Hha, .Qaf, .Alif],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Nun, .Sad, .Ra],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 87 ∧ verseTotal .Arabic v0_46 = 4647 := ⟨rfl, rfl⟩

/-- 30:48 (Pym 115, 9347). -/
def v0_47 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Ra, .Ya, .Alif, .Hha],
    [.Fa, .Ta, .Tha, .Ya, .Ra],
    [.Seen, .Hha, .Alif, .Ba, .Alif],
    [.Fa, .Ya, .Ba, .Seen, .Tta, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Kaf, .Ya, .Fa],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Jim, .Ain, .Lam, .Ha],
    [.Kaf, .Seen, .Fa, .Alif],
    [.Fa, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Waw, .Dal, .Qaf],
    [.Ya, .Kha, .Ra, .Jim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Alif, .Lam, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Sad, .Alif, .Ba],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Ya, .Seen, .Ta, .Ba, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 115 ∧ verseTotal .Arabic v0_47 = 9347 := ⟨rfl, rfl⟩

/-- 30:49 (Pym 37, 1109). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Ya, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Lam, .Mim, .Ba, .Lam, .Seen, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 37 ∧ verseTotal .Arabic v0_48 = 1109 := ⟨rfl, rfl⟩

/-- 30:50 (Pym 71, 6584). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Tha, .Alif, .Ra],
    [.Ra, .Hha, .Mim, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kaf, .Ya, .Fa],
    [.Ya, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Mim, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 71 ∧ verseTotal .Arabic v0_49 = 6584 := ⟨rfl, rfl⟩

/-- 30:51 (Pym 41, 2864). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ra, .Ya, .Hha, .Alif],
    [.Fa, .Ra, .Alif, .Waw, .Ha],
    [.Mim, .Sad, .Fa, .Ra, .Alif],
    [.Lam, .Zah, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 41 ∧ verseTotal .Arabic v0_50 = 2864 := ⟨rfl, rfl⟩

/-- 30:52 (Pym 46, 3165). -/
def v0_51 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Kaf],
    [.Lam, .Alif],
    [.Ta, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Sad, .Mim],
    [.Alif, .Lam, .Dal, .Ain, .Alif, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Waw, .Lam, .Waw, .Alif],
    [.Mim, .Dal, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 46 ∧ verseTotal .Arabic v0_51 = 3165 := ⟨rfl, rfl⟩

/-- 30:53 (Pym 55, 3752). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ba, .Ha, .Alif, .Dal],
    [.Alif, .Lam, .Ain, .Mim, .Ya],
    [.Ain, .Nun],
    [.Dad, .Lam, .Alif, .Lam, .Ta, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ta, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ya, .Waw, .Mim, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Ha, .Mim],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 55 ∧ verseTotal .Arabic v0_52 = 3752 := ⟨rfl, rfl⟩

/-- 30:54 (Pym 81, 8337). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dad, .Ain, .Fa],
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dad, .Ain, .Fa],
    [.Qaf, .Waw, .Ha],
    [.Tha, .Mim],
    [.Jim, .Ain, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Qaf, .Waw, .Ha],
    [.Dad, .Ain, .Fa, .Alif],
    [.Waw, .Shin, .Ya, .Ba, .Ha],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim],
    [.Alif, .Lam, .Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 81 ∧ verseTotal .Arabic v0_53 = 8337 := ⟨rfl, rfl⟩

/-- 30:55 (Pym 55, 4301). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ta, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Ya, .Qaf, .Seen, .Mim],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun],
    [.Mim, .Alif],
    [.Lam, .Ba, .Tha, .Waw, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Seen, .Alif, .Ain, .Ha],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Waw, .Fa, .Kaf, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 55 ∧ verseTotal .Arabic v0_54 = 4301 := ⟨rfl, rfl⟩

/-- 30:56 (Pym 86, 6785). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Waw, .Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Lam, .Qaf, .Dal],
    [.Lam, .Ba, .Tha, .Ta, .Mim],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ba, .Ain, .Tha],
    [.Fa, .Ha, .Dhal, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Ba, .Ain, .Tha],
    [.Waw, .Lam, .Kaf, .Nun, .Kaf, .Mim],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 86 ∧ verseTotal .Arabic v0_55 = 6785 := ⟨rfl, rfl⟩

/-- 30:57 (Pym 42, 5390). -/
def v0_56 : VerseOf .Arabic := [
    [.Fa, .Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Mim, .Ain, .Dhal, .Ra, .Ta, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Seen, .Ta, .Ain, .Ta, .Ba, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 42 ∧ verseTotal .Arabic v0_56 = 5390 := ⟨rfl, rfl⟩

/-- 30:58 (Pym 76, 5859). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Dad, .Ra, .Ba, .Nun, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Mim, .Tha, .Lam],
    [.Waw, .Lam, .Ya, .Nun],
    [.Jim, .Ya, .Ta, .Ha, .Mim],
    [.Ba, .Alif, .Ya, .Ha],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ba, .Tta, .Lam, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 76 ∧ verseTotal .Arabic v0_57 = 5859 := ⟨rfl, rfl⟩

/-- 30:59 (Pym 32, 2203). -/
def v0_58 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Tta, .Ba, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 32 ∧ verseTotal .Arabic v0_58 = 2203 := ⟨rfl, rfl⟩

/-- 30:60 (Pym 39, 2979). -/
def v0_59 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Ra],
    [.Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Kha, .Fa, .Nun, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 39 ∧ verseTotal .Arabic v0_59 = 2979 := ⟨rfl, rfl⟩
