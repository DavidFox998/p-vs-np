/-!
# The Tapestry — Quran 021, part 1 of 1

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


/-- 21:1 (Pym 50, 4198). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Alif, .Qaf, .Ta, .Ra, .Ba],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Hha, .Seen, .Alif, .Ba, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ghain, .Fa, .Lam, .Ha],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 50 ∧ verseTotal .Arabic v0_0 = 4198 := ⟨rfl, rfl⟩

/-- 21:2 (Pym 42, 3239). -/
def v0_1 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Mim, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Mim, .Hha, .Dal, .Tha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Seen, .Ta, .Mim, .Ain, .Waw, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ya, .Lam, .Ain, .Ba, .Waw, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 42 ∧ verseTotal .Arabic v0_1 = 3239 := ⟨rfl, rfl⟩

/-- 21:3 (Pym 72, 6763). -/
def v0_2 : VerseOf .Arabic := [
    [.Lam, .Alif, .Ha, .Ya, .Ha],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Alif, .Seen, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Ha, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Kaf, .Mim],
    [.Alif, .Fa, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Hha, .Ra],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Ta, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 72 ∧ verseTotal .Arabic v0_2 = 6763 := ⟨rfl, rfl⟩

/-- 21:4 (Pym 44, 2330). -/
def v0_3 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Ya],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 44 ∧ verseTotal .Arabic v0_3 = 2330 := ⟨rfl, rfl⟩

/-- 21:5 (Pym 58, 4951). -/
def v0_4 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Dad, .Ghain, .Alif, .Tha],
    [.Alif, .Hha, .Lam, .Alif, .Mim],
    [.Ba, .Lam],
    [.Alif, .Fa, .Ta, .Ra, .Alif, .Ha],
    [.Ba, .Lam],
    [.Ha, .Waw],
    [.Shin, .Alif, .Ain, .Ra],
    [.Fa, .Lam, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Alif, .Ya, .Ha],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 58 ∧ verseTotal .Arabic v0_4 = 4951 := ⟨rfl, rfl⟩

/-- 21:6 (Pym 35, 1515). -/
def v0_5 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Mim, .Nun, .Ta],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Alif],
    [.Alif, .Fa, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 35 ∧ verseTotal .Arabic v0_5 = 1515 := ⟨rfl, rfl⟩

/-- 21:7 (Pym 59, 3322). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ra, .Jim, .Alif, .Lam, .Alif],
    [.Nun, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 59 ∧ verseTotal .Arabic v0_6 = 3322 := ⟨rfl, rfl⟩

/-- 21:8 (Pym 42, 1433). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Jim, .Seen, .Dal, .Alif],
    [.Lam, .Alif],
    [.Ya, .Alif, .Kaf, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Tta, .Ain, .Alif, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 42 ∧ verseTotal .Arabic v0_7 = 1433 := ⟨rfl, rfl⟩

/-- 21:9 (Pym 45, 2213). -/
def v0_8 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Sad, .Dal, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Waw, .Ain, .Dal],
    [.Fa, .Alif, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Nun, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Seen, .Ra, .Fa, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 45 ∧ verseTotal .Arabic v0_8 = 2213 := ⟨rfl, rfl⟩

/-- 21:10 (Pym 37, 2641). -/
def v0_9 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Fa, .Ya, .Ha],
    [.Dhal, .Kaf, .Ra, .Kaf, .Mim],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 37 ∧ verseTotal .Arabic v0_9 = 2641 := ⟨rfl, rfl⟩

/-- 21:11 (Pym 44, 3698). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Mim],
    [.Qaf, .Sad, .Mim, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Zah, .Alif, .Lam, .Mim, .Ha],
    [.Waw, .Alif, .Nun, .Shin, .Alif, .Nun, .Alif],
    [.Ba, .Ain, .Dal, .Ha, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 44 ∧ verseTotal .Arabic v0_10 = 3698 := ⟨rfl, rfl⟩

/-- 21:12 (Pym 29, 2270). -/
def v0_11 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Hha, .Seen, .Waw, .Alif],
    [.Ba, .Alif, .Seen, .Nun, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Ha, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ya, .Ra, .Kaf, .Dad, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 29 ∧ verseTotal .Arabic v0_11 = 2270 := ⟨rfl, rfl⟩

/-- 21:13 (Pym 48, 4017). -/
def v0_12 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Ra, .Kaf, .Dad, .Waw, .Alif],
    [.Waw, .Alif, .Ra, .Jim, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif],
    [.Alif, .Ta, .Ra, .Fa, .Ta, .Mim],
    [.Fa, .Ya, .Ha],
    [.Waw, .Mim, .Seen, .Alif, .Kaf, .Nun, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Seen, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 48 ∧ verseTotal .Arabic v0_12 = 4017 := ⟨rfl, rfl⟩

/-- 21:14 (Pym 24, 1400). -/
def v0_13 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 24 ∧ verseTotal .Arabic v0_13 = 1400 := ⟨rfl, rfl⟩

/-- 21:15 (Pym 37, 2570). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Zay, .Alif, .Lam, .Ta],
    [.Ta, .Lam, .Kaf],
    [.Dal, .Ain, .Waw, .Alif, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Hha, .Sad, .Ya, .Dal, .Alif],
    [.Kha, .Alif, .Mim, .Dal, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 37 ∧ verseTotal .Arabic v0_14 = 2570 := ⟨rfl, rfl⟩

/-- 21:16 (Pym 35, 2317). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Lam, .Alif, .Ain, .Ba, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 35 ∧ verseTotal .Arabic v0_15 = 2317 := ⟨rfl, rfl⟩

/-- 21:17 (Pym 42, 4460). -/
def v0_16 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Alif, .Ra, .Dal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Ta, .Kha, .Dhal],
    [.Lam, .Ha, .Waw, .Alif],
    [.Lam, .Alif, .Ta, .Kha, .Dhal, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Alif],
    [.Fa, .Alif, .Ain, .Lam, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 42 ∧ verseTotal .Arabic v0_16 = 4460 := ⟨rfl, rfl⟩

/-- 21:18 (Pym 53, 4211). -/
def v0_17 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Nun, .Qaf, .Dhal, .Fa],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Fa, .Ya, .Dal, .Mim, .Ghain, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Waw],
    [.Zay, .Alif, .Ha, .Qaf],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Waw, .Ya, .Lam],
    [.Mim, .Mim, .Alif],
    [.Ta, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 53 ∧ verseTotal .Arabic v0_17 = 4211 := ⟨rfl, rfl⟩

/-- 21:19 (Pym 57, 4235). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Nun],
    [.Ain, .Nun, .Dal, .Ha],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun],
    [.Ain, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ta, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Hha, .Seen, .Ra, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 57 ∧ verseTotal .Arabic v0_18 = 4235 := ⟨rfl, rfl⟩

/-- 21:20 (Pym 26, 1307). -/
def v0_19 : VerseOf .Arabic := [
    [.Ya, .Seen, .Ba, .Hha, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Lam, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 26 ∧ verseTotal .Arabic v0_19 = 1307 := ⟨rfl, rfl⟩

/-- 21:21 (Pym 27, 3573). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Alif, .Lam, .Ha, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ha, .Mim],
    [.Ya, .Nun, .Shin, .Ra, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 27 ∧ verseTotal .Arabic v0_20 = 3573 := ⟨rfl, rfl⟩

/-- 21:22 (Pym 52, 2374). -/
def v0_21 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Ha, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Fa, .Seen, .Dal, .Ta, .Alif],
    [.Fa, .Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Ain, .Mim, .Alif],
    [.Ya, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 52 ∧ verseTotal .Arabic v0_21 = 2374 := ⟨rfl, rfl⟩

/-- 21:23 (Pym 22, 641). -/
def v0_22 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Alif, .Lam],
    [.Ain, .Mim, .Alif],
    [.Ya, .Fa, .Ain, .Lam],
    [.Waw, .Ha, .Mim],
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 22 ∧ verseTotal .Arabic v0_22 = 641 := ⟨rfl, rfl⟩

/-- 21:24 (Pym 82, 8265). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Lam, .Ha, .Ha],
    [.Qaf, .Lam],
    [.Ha, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Ra, .Ha, .Alif, .Nun, .Kaf, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Mim, .Nun],
    [.Mim, .Ain, .Ya],
    [.Waw, .Dhal, .Kaf, .Ra],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ya],
    [.Ba, .Lam],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Ha, .Mim],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 82 ∧ verseTotal .Arabic v0_23 = 8265 := ⟨rfl, rfl⟩

/-- 21:25 (Pym 53, 1589). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Nun, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Alif],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 53 ∧ verseTotal .Arabic v0_24 = 1589 := ⟨rfl, rfl⟩

/-- 21:26 (Pym 38, 2806). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Lam, .Dal, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Ha],
    [.Ba, .Lam],
    [.Ain, .Ba, .Alif, .Dal],
    [.Mim, .Kaf, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 38 ∧ verseTotal .Arabic v0_25 = 2806 := ⟨rfl, rfl⟩

/-- 21:27 (Pym 29, 938). -/
def v0_26 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Ba, .Qaf, .Waw, .Nun, .Ha],
    [.Ba, .Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Waw, .Ha, .Mim],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 29 ∧ verseTotal .Arabic v0_26 = 938 := ⟨rfl, rfl⟩

/-- 21:28 (Pym 59, 5273). -/
def v0_27 : VerseOf .Arabic := [
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Shin, .Fa, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Lam, .Mim, .Nun],
    [.Alif, .Ra, .Ta, .Dad, .Ya],
    [.Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kha, .Shin, .Ya, .Ta, .Ha],
    [.Mim, .Shin, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 59 ∧ verseTotal .Arabic v0_27 = 5273 := ⟨rfl, rfl⟩

/-- 21:29 (Pym 51, 3528). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Qaf, .Lam],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Nun, .Ya],
    [.Alif, .Lam, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Fa, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya, .Ha],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 51 ∧ verseTotal .Arabic v0_28 = 3528 := ⟨rfl, rfl⟩

/-- 21:30 (Pym 80, 5919). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Alif, .Nun, .Ta, .Alif],
    [.Ra, .Ta, .Qaf, .Alif],
    [.Fa, .Fa, .Ta, .Qaf, .Nun, .Alif, .Ha, .Mim, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Hha, .Ya],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 80 ∧ verseTotal .Arabic v0_29 = 5919 := ⟨rfl, rfl⟩

/-- 21:31 (Pym 57, 3198). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ra, .Waw, .Alif, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ta, .Mim, .Ya, .Dal],
    [.Ba, .Ha, .Mim],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Fa, .Jim, .Alif, .Jim, .Alif],
    [.Seen, .Ba, .Lam, .Alif],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 57 ∧ verseTotal .Arabic v0_30 = 3198 := ⟨rfl, rfl⟩

/-- 21:32 (Pym 39, 3324). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Seen, .Qaf, .Fa, .Alif],
    [.Mim, .Hha, .Fa, .Waw, .Zah, .Alif],
    [.Waw, .Ha, .Mim],
    [.Ain, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha, .Alif],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 39 ∧ verseTotal .Arabic v0_31 = 3324 := ⟨rfl, rfl⟩

/-- 21:33 (Pym 47, 3102). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Kaf, .Lam],
    [.Fa, .Ya],
    [.Fa, .Lam, .Kaf],
    [.Ya, .Seen, .Ba, .Hha, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 47 ∧ verseTotal .Arabic v0_32 = 3102 := ⟨rfl, rfl⟩

/-- 21:34 (Pym 40, 3059). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Ba, .Shin, .Ra],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Alif, .Lam, .Kha, .Lam, .Dal],
    [.Alif, .Fa, .Alif, .Nun],
    [.Mim, .Ta],
    [.Fa, .Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 40 ∧ verseTotal .Arabic v0_33 = 3059 := ⟨rfl, rfl⟩

/-- 21:35 (Pym 49, 4429). -/
def v0_34 : VerseOf .Arabic := [
    [.Kaf, .Lam],
    [.Nun, .Fa, .Seen],
    [.Dhal, .Alif, .Ya, .Qaf, .Ha],
    [.Alif, .Lam, .Mim, .Waw, .Ta],
    [.Waw, .Nun, .Ba, .Lam, .Waw, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Shin, .Ra],
    [.Waw, .Alif, .Lam, .Kha, .Ya, .Ra],
    [.Fa, .Ta, .Nun, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Nun, .Alif],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 49 ∧ verseTotal .Arabic v0_34 = 4429 := ⟨rfl, rfl⟩

/-- 21:36 (Pym 72, 8493). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ra, .Alif, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ya, .Ta, .Kha, .Dhal, .Waw, .Nun, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ha, .Zay, .Waw, .Alif],
    [.Alif, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Ha, .Ta, .Kaf, .Mim],
    [.Waw, .Ha, .Mim],
    [.Ba, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 72 ∧ verseTotal .Arabic v0_35 = 8493 := ⟨rfl, rfl⟩

/-- 21:37 (Pym 37, 2999). -/
def v0_36 : VerseOf .Arabic := [
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun],
    [.Ain, .Jim, .Lam],
    [.Seen, .Alif, .Ra, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ya],
    [.Fa, .Lam, .Alif],
    [.Ta, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 37 ∧ verseTotal .Arabic v0_36 = 2999 := ⟨rfl, rfl⟩

/-- 21:38 (Pym 30, 2291). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Mim, .Ta, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Waw, .Ain, .Dal],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 30 ∧ verseTotal .Arabic v0_37 = 2291 := ⟨rfl, rfl⟩

/-- 21:39 (Pym 61, 3817). -/
def v0_38 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Hha, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Fa, .Waw, .Nun],
    [.Ain, .Nun],
    [.Waw, .Jim, .Waw, .Ha, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Lam, .Alif],
    [.Ain, .Nun],
    [.Zah, .Ha, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 61 ∧ verseTotal .Arabic v0_38 = 3817 := ⟨rfl, rfl⟩

/-- 21:40 (Pym 45, 5461). -/
def v0_39 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Ta, .Alif, .Ta, .Ya, .Ha, .Mim],
    [.Ba, .Ghain, .Ta, .Ha],
    [.Fa, .Ta, .Ba, .Ha, .Ta, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Ra, .Dal, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 45 ∧ verseTotal .Arabic v0_39 = 5461 := ⟨rfl, rfl⟩

/-- 21:41 (Pym 56, 3815). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Seen, .Ta, .Ha, .Zay, .Ya],
    [.Ba, .Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Fa, .Hha, .Alif, .Qaf],
    [.Ba, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Seen, .Kha, .Ra, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 56 ∧ verseTotal .Arabic v0_40 = 3815 := ⟨rfl, rfl⟩

/-- 21:42 (Pym 50, 3691). -/
def v0_41 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Nun],
    [.Ya, .Kaf, .Lam, .Waw, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Ra, .Ba, .Ha, .Mim],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 50 ∧ verseTotal .Arabic v0_41 = 3691 := ⟨rfl, rfl⟩

/-- 21:43 (Pym 55, 2524). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ha, .Ha],
    [.Ta, .Mim, .Nun, .Ain, .Ha, .Mim],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Tta, .Ya, .Ain, .Waw, .Nun],
    [.Nun, .Sad, .Ra],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Mim, .Nun, .Alif],
    [.Ya, .Sad, .Hha, .Ba, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 55 ∧ verseTotal .Arabic v0_42 = 2524 := ⟨rfl, rfl⟩

/-- 21:44 (Pym 82, 5498). -/
def v0_43 : VerseOf .Arabic := [
    [.Ba, .Lam],
    [.Mim, .Ta, .Ain, .Nun, .Alif],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Waw, .Alif, .Ba, .Alif, .Alif, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Tta, .Alif, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Mim, .Ra],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ya, .Ra, .Waw, .Nun],
    [.Alif, .Nun, .Alif],
    [.Nun, .Alif, .Ta, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Nun, .Nun, .Qaf, .Sad, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Tta, .Ra, .Alif, .Fa, .Ha, .Alif],
    [.Alif, .Fa, .Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Alif, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 82 ∧ verseTotal .Arabic v0_43 = 5498 := ⟨rfl, rfl⟩

/-- 21:45 (Pym 46, 3534). -/
def v0_44 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Dhal, .Ra, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Waw, .Hha, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain],
    [.Alif, .Lam, .Sad, .Mim],
    [.Alif, .Lam, .Dal, .Ain, .Alif, .Alif],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Ya, .Nun, .Dhal, .Ra, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 46 ∧ verseTotal .Arabic v0_44 = 3534 := ⟨rfl, rfl⟩

/-- 21:46 (Pym 47, 3357). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Mim, .Seen, .Ta, .Ha, .Mim],
    [.Nun, .Fa, .Hha, .Ha],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 47 ∧ verseTotal .Arabic v0_45 = 3357 := ⟨rfl, rfl⟩

/-- 21:47 (Pym 83, 6044). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Nun, .Dad, .Ain],
    [.Alif, .Lam, .Mim, .Waw, .Alif, .Zay, .Ya, .Nun],
    [.Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ta, .Zah, .Lam, .Mim],
    [.Nun, .Fa, .Seen],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Tha, .Qaf, .Alif, .Lam],
    [.Hha, .Ba, .Ha],
    [.Mim, .Nun],
    [.Kha, .Ra, .Dal, .Lam],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Ba, .Ha, .Alif],
    [.Waw, .Kaf, .Fa, .Ya],
    [.Ba, .Nun, .Alif],
    [.Hha, .Alif, .Seen, .Ba, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 83 ∧ verseTotal .Arabic v0_46 = 6044 := ⟨rfl, rfl⟩

/-- 21:48 (Pym 43, 3853). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Ha, .Alif, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Fa, .Ra, .Qaf, .Alif, .Nun],
    [.Waw, .Dad, .Ya, .Alif, .Alif],
    [.Waw, .Dhal, .Kaf, .Ra, .Alif],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 43 ∧ verseTotal .Arabic v0_47 = 3853 := ⟨rfl, rfl⟩

/-- 21:49 (Pym 37, 3933). -/
def v0_48 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Shin, .Waw, .Nun],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Mim, .Shin, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 37 ∧ verseTotal .Arabic v0_48 = 3933 := ⟨rfl, rfl⟩

/-- 21:50 (Pym 33, 3012). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Ha, .Dhal, .Alif],
    [.Dhal, .Kaf, .Ra],
    [.Mim, .Ba, .Alif, .Ra, .Kaf],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha],
    [.Alif, .Fa, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Ha],
    [.Mim, .Nun, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 33 ∧ verseTotal .Arabic v0_49 = 3012 := ⟨rfl, rfl⟩

/-- 21:51 (Pym 37, 1877). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Ra, .Shin, .Dal, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Ba, .Ha],
    [.Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 37 ∧ verseTotal .Arabic v0_50 = 1877 := ⟨rfl, rfl⟩

/-- 21:52 (Pym 45, 3995). -/
def v0_51 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif, .Ba, .Ya, .Ha],
    [.Waw, .Qaf, .Waw, .Mim, .Ha],
    [.Mim, .Alif],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Ta, .Mim, .Alif, .Tha, .Ya, .Lam],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Nun, .Ta, .Mim],
    [.Lam, .Ha, .Alif],
    [.Ain, .Alif, .Kaf, .Fa, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 45 ∧ verseTotal .Arabic v0_51 = 3995 := ⟨rfl, rfl⟩

/-- 21:53 (Pym 25, 431). -/
def v0_52 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Alif, .Ba, .Alif, .Alif, .Nun, .Alif],
    [.Lam, .Ha, .Alif],
    [.Ain, .Alif, .Ba, .Dal, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 25 ∧ verseTotal .Arabic v0_52 = 431 := ⟨rfl, rfl⟩

/-- 21:54 (Pym 31, 2395). -/
def v0_53 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Lam, .Qaf, .Dal],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Waw, .Alif, .Ba, .Alif, .Waw, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 31 ∧ verseTotal .Arabic v0_53 = 2395 := ⟨rfl, rfl⟩

/-- 21:55 (Pym 31, 1520). -/
def v0_54 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Jim, .Ya, .Ta, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Mim],
    [.Alif, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Alif, .Ain, .Ba, .Ya, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 31 ∧ verseTotal .Arabic v0_54 = 1520 := ⟨rfl, rfl⟩

/-- 21:56 (Pym 55, 4738). -/
def v0_55 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ba, .Lam],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Tta, .Ra, .Ha, .Nun],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Alif, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 55 ∧ verseTotal .Arabic v0_55 = 4738 := ⟨rfl, rfl⟩

/-- 21:57 (Pym 35, 1705). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Ta, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif, .Kaf, .Ya, .Dal, .Nun],
    [.Alif, .Sad, .Nun, .Alif, .Mim, .Kaf, .Mim],
    [.Ba, .Ain, .Dal],
    [.Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Mim, .Dal, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 35 ∧ verseTotal .Arabic v0_56 = 1705 := ⟨rfl, rfl⟩

/-- 21:58 (Pym 37, 2533). -/
def v0_57 : VerseOf .Arabic := [
    [.Fa, .Jim, .Ain, .Lam, .Ha, .Mim],
    [.Jim, .Dhal, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Kaf, .Ba, .Ya, .Ra, .Alif],
    [.Lam, .Ha, .Mim],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ya, .Ha],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 37 ∧ verseTotal .Arabic v0_57 = 2533 := ⟨rfl, rfl⟩

/-- 21:59 (Pym 34, 2841). -/
def v0_58 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Fa, .Ain, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Alif, .Lam, .Ha, .Ta, .Nun, .Alif],
    [.Alif, .Nun, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 34 ∧ verseTotal .Arabic v0_58 = 2841 := ⟨rfl, rfl⟩

/-- 21:60 (Pym 32, 2259). -/
def v0_59 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Fa, .Ta, .Ya],
    [.Ya, .Dhal, .Kaf, .Ra, .Ha, .Mim],
    [.Ya, .Qaf, .Alif, .Lam],
    [.Lam, .Ha],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 32 ∧ verseTotal .Arabic v0_59 = 2259 := ⟨rfl, rfl⟩

/-- 21:61 (Pym 35, 1566). -/
def v0_60 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ain, .Ya, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Shin, .Ha, .Dal, .Waw, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 35 ∧ verseTotal .Arabic v0_60 = 1566 := ⟨rfl, rfl⟩

/-- 21:62 (Pym 32, 2635). -/
def v0_61 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Alif, .Nun, .Ta],
    [.Fa, .Ain, .Lam, .Ta],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Alif, .Lam, .Ha, .Ta, .Nun, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 32 ∧ verseTotal .Arabic v0_61 = 2635 := ⟨rfl, rfl⟩

/-- 21:63 (Pym 39, 1908). -/
def v0_62 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ba, .Lam],
    [.Fa, .Ain, .Lam, .Ha],
    [.Kaf, .Ba, .Ya, .Ra, .Ha, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Fa, .Alif, .Seen, .Alif, .Lam, .Waw, .Ha, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Nun, .Tta, .Qaf, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 39 ∧ verseTotal .Arabic v0_62 = 1908 := ⟨rfl, rfl⟩

/-- 21:64 (Pym 37, 2515). -/
def v0_63 : VerseOf .Arabic := [
    [.Fa, .Ra, .Jim, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 37 ∧ verseTotal .Arabic v0_63 = 2515 := ⟨rfl, rfl⟩

/-- 21:65 (Pym 36, 2082). -/
def v0_64 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Nun, .Kaf, .Seen, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Ra, .Alif, .Waw, .Seen, .Ha, .Mim],
    [.Lam, .Qaf, .Dal],
    [.Ain, .Lam, .Mim, .Ta],
    [.Mim, .Alif],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Ya, .Nun, .Tta, .Qaf, .Waw, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 36 ∧ verseTotal .Arabic v0_64 = 2082 := ⟨rfl, rfl⟩

/-- 21:66 (Pym 42, 2730). -/
def v0_65 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Fa, .Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Lam, .Alif],
    [.Ya, .Nun, .Fa, .Ain, .Kaf, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Dad, .Ra, .Kaf, .Mim]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 42 ∧ verseTotal .Arabic v0_65 = 2730 := ⟨rfl, rfl⟩

/-- 21:67 (Pym 34, 1764). -/
def v0_66 : VerseOf .Arabic := [
    [.Alif, .Fa],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Mim, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 34 ∧ verseTotal .Arabic v0_66 = 1764 := ⟨rfl, rfl⟩

/-- 21:68 (Pym 35, 2109). -/
def v0_67 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Hha, .Ra, .Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Nun, .Sad, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ha, .Ta, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Fa, .Alif, .Ain, .Lam, .Ya, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 35 ∧ verseTotal .Arabic v0_67 = 2109 := ⟨rfl, rfl⟩

/-- 21:69 (Pym 33, 1243). -/
def v0_68 : VerseOf .Arabic := [
    [.Qaf, .Lam, .Nun, .Alif],
    [.Ya, .Alif],
    [.Nun, .Alif, .Ra],
    [.Kaf, .Waw, .Nun, .Ya],
    [.Ba, .Ra, .Dal, .Alif],
    [.Waw, .Seen, .Lam, .Alif, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 33 ∧ verseTotal .Arabic v0_68 = 1243 := ⟨rfl, rfl⟩

/-- 21:70 (Pym 29, 1492). -/
def v0_69 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ra, .Alif, .Dal, .Waw, .Alif],
    [.Ba, .Ha],
    [.Kaf, .Ya, .Dal, .Alif],
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 29 ∧ verseTotal .Arabic v0_69 = 1492 := ⟨rfl, rfl⟩

/-- 21:71 (Pym 42, 2322). -/
def v0_70 : VerseOf .Arabic := [
    [.Waw, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Lam, .Waw, .Tta, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ba, .Alif, .Ra, .Kaf, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 42 ∧ verseTotal .Arabic v0_70 = 2322 := ⟨rfl, rfl⟩

/-- 21:72 (Pym 39, 1035). -/
def v0_71 : VerseOf .Arabic := [
    [.Waw, .Waw, .Ha, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Alif, .Seen, .Hha, .Alif, .Qaf],
    [.Waw, .Ya, .Ain, .Qaf, .Waw, .Ba],
    [.Nun, .Alif, .Fa, .Lam, .Ha],
    [.Waw, .Kaf, .Lam, .Alif],
    [.Jim, .Ain, .Lam, .Nun, .Alif],
    [.Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 39 ∧ verseTotal .Arabic v0_71 = 1035 := ⟨rfl, rfl⟩

/-- 21:73 (Pym 83, 3310). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Ya, .Mim, .Ha],
    [.Ya, .Ha, .Dal, .Waw, .Nun],
    [.Ba, .Alif, .Mim, .Ra, .Nun, .Alif],
    [.Waw, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Fa, .Ain, .Lam],
    [.Alif, .Lam, .Kha, .Ya, .Ra, .Alif, .Ta],
    [.Waw, .Alif, .Qaf, .Alif, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ya, .Ta, .Alif, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Nun, .Alif],
    [.Ain, .Alif, .Ba, .Dal, .Ya, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 83 ∧ verseTotal .Arabic v0_72 = 3310 := ⟨rfl, rfl⟩

/-- 21:74 (Pym 75, 4580). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Tta, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Waw, .Ain, .Lam, .Mim, .Alif],
    [.Waw, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Ta, .Ain, .Mim, .Lam],
    [.Alif, .Lam, .Kha, .Ba, .Alif, .Ya, .Tha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Seen, .Waw, .Alif],
    [.Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 75 ∧ verseTotal .Arabic v0_73 = 4580 := ⟨rfl, rfl⟩

/-- 21:75 (Pym 29, 1852). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dal, .Kha, .Lam, .Nun, .Alif, .Ha],
    [.Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Nun, .Alif],
    [.Alif, .Nun, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 29 ∧ verseTotal .Arabic v0_74 = 1852 := ⟨rfl, rfl⟩

/-- 21:76 (Pym 51, 3331). -/
def v0_75 : VerseOf .Arabic := [
    [.Waw, .Nun, .Waw, .Hha, .Alif],
    [.Alif, .Dhal],
    [.Nun, .Alif, .Dal, .Ya],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Alif, .Seen, .Ta, .Jim, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Fa, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Waw, .Alif, .Ha, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Ra, .Ba],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 51 ∧ verseTotal .Arabic v0_75 = 3331 := ⟨rfl, rfl⟩

/-- 21:77 (Pym 61, 4692). -/
def v0_76 : VerseOf .Arabic := [
    [.Waw, .Nun, .Sad, .Ra, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim],
    [.Seen, .Waw, .Alif],
    [.Fa, .Alif, .Ghain, .Ra, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Jim, .Mim, .Ain, .Ya, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 61 ∧ verseTotal .Arabic v0_76 = 4692 := ⟨rfl, rfl⟩

/-- 21:78 (Pym 61, 5366). -/
def v0_77 : VerseOf .Arabic := [
    [.Waw, .Dal, .Alif, .Waw, .Waw, .Dal],
    [.Waw, .Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Alif, .Dhal],
    [.Ya, .Hha, .Kaf, .Mim, .Alif, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ra, .Tha],
    [.Alif, .Dhal],
    [.Nun, .Fa, .Shin, .Ta],
    [.Fa, .Ya, .Ha],
    [.Ghain, .Nun, .Mim],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Lam, .Hha, .Kaf, .Mim, .Ha, .Mim],
    [.Shin, .Alif, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 61 ∧ verseTotal .Arabic v0_77 = 5366 := ⟨rfl, rfl⟩

/-- 21:79 (Pym 72, 3007). -/
def v0_78 : VerseOf .Arabic := [
    [.Fa, .Fa, .Ha, .Mim, .Nun, .Alif, .Ha, .Alif],
    [.Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Kaf, .Lam, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Waw, .Ain, .Lam, .Mim, .Alif],
    [.Waw, .Seen, .Kha, .Ra, .Nun, .Alif],
    [.Mim, .Ain],
    [.Dal, .Alif, .Waw, .Waw, .Dal],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Ya, .Seen, .Ba, .Hha, .Nun],
    [.Waw, .Alif, .Lam, .Tta, .Ya, .Ra],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Fa, .Alif, .Ain, .Lam, .Ya, .Nun]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 72 ∧ verseTotal .Arabic v0_78 = 3007 := ⟨rfl, rfl⟩

/-- 21:80 (Pym 45, 2639). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Ain, .Lam, .Mim, .Nun, .Alif, .Ha],
    [.Sad, .Nun, .Ain, .Ha],
    [.Lam, .Ba, .Waw, .Seen],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Ta, .Hha, .Sad, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ba, .Alif, .Seen, .Kaf, .Mim],
    [.Fa, .Ha, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Shin, .Alif, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 45 ∧ verseTotal .Arabic v0_79 = 2639 := ⟨rfl, rfl⟩

/-- 21:81 (Pym 65, 4108). -/
def v0_80 : VerseOf .Arabic := [
    [.Waw, .Lam, .Seen, .Lam, .Ya, .Mim, .Alif, .Nun],
    [.Alif, .Lam, .Ra, .Ya, .Hha],
    [.Ain, .Alif, .Sad, .Fa, .Ha],
    [.Ta, .Jim, .Ra, .Ya],
    [.Ba, .Alif, .Mim, .Ra, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ba, .Alif, .Ra, .Kaf, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 65 ∧ verseTotal .Arabic v0_80 = 4108 := ⟨rfl, rfl⟩

/-- 21:82 (Pym 51, 4158). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Alif, .Tta, .Ya, .Nun],
    [.Mim, .Nun],
    [.Ya, .Ghain, .Waw, .Sad, .Waw, .Nun],
    [.Lam, .Ha],
    [.Waw, .Ya, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ain, .Mim, .Lam, .Alif],
    [.Dal, .Waw, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Hha, .Alif, .Fa, .Zah, .Ya, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 51 ∧ verseTotal .Arabic v0_81 = 4158 := ⟨rfl, rfl⟩

/-- 21:83 (Pym 41, 3296). -/
def v0_82 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ya, .Waw, .Ba],
    [.Alif, .Dhal],
    [.Nun, .Alif, .Dal, .Ya],
    [.Ra, .Ba, .Ha],
    [.Alif, .Nun, .Ya],
    [.Mim, .Seen, .Nun, .Ya],
    [.Alif, .Lam, .Dad, .Ra],
    [.Waw, .Alif, .Nun, .Ta],
    [.Alif, .Ra, .Hha, .Mim],
    [.Alif, .Lam, .Ra, .Alif, .Hha, .Mim, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 41 ∧ verseTotal .Arabic v0_82 = 3296 := ⟨rfl, rfl⟩

/-- 21:84 (Pym 69, 5242). -/
def v0_83 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Jim, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Fa, .Kaf, .Shin, .Fa, .Nun, .Alif],
    [.Mim, .Alif],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Dad, .Ra],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Ha, .Lam, .Ha],
    [.Waw, .Mim, .Tha, .Lam, .Ha, .Mim],
    [.Mim, .Ain, .Ha, .Mim],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Waw, .Dhal, .Kaf, .Ra, .Ya],
    [.Lam, .Lam, .Ain, .Alif, .Ba, .Dal, .Ya, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 69 ∧ verseTotal .Arabic v0_83 = 5242 := ⟨rfl, rfl⟩

/-- 21:85 (Pym 34, 1891). -/
def v0_84 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Mim, .Alif, .Ain, .Ya, .Lam],
    [.Waw, .Alif, .Dal, .Ra, .Ya, .Seen],
    [.Waw, .Dhal, .Alif],
    [.Alif, .Lam, .Kaf, .Fa, .Lam],
    [.Kaf, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 34 ∧ verseTotal .Arabic v0_84 = 1891 := ⟨rfl, rfl⟩

/-- 21:86 (Pym 31, 1932). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dal, .Kha, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ra, .Hha, .Mim, .Ta, .Nun, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 31 ∧ verseTotal .Arabic v0_85 = 1932 := ⟨rfl, rfl⟩

/-- 21:87 (Pym 83, 9788). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Dhal, .Alif],
    [.Alif, .Lam, .Nun, .Waw, .Nun],
    [.Alif, .Dhal],
    [.Dhal, .Ha, .Ba],
    [.Mim, .Ghain, .Alif, .Dad, .Ba, .Alif],
    [.Fa, .Zah, .Nun],
    [.Alif, .Nun],
    [.Lam, .Nun],
    [.Nun, .Qaf, .Dal, .Ra],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Nun, .Alif, .Dal, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Nun],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ta],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Kaf],
    [.Alif, .Nun, .Ya],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 83 ∧ verseTotal .Arabic v0_86 = 9788 := ⟨rfl, rfl⟩

/-- 21:88 (Pym 40, 3034). -/
def v0_87 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Jim, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Waw, .Nun, .Jim, .Ya, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ghain, .Mim],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Nun, .Jim, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 40 ∧ verseTotal .Arabic v0_87 = 3034 := ⟨rfl, rfl⟩

/-- 21:89 (Pym 43, 5160). -/
def v0_88 : VerseOf .Arabic := [
    [.Waw, .Zay, .Kaf, .Ra, .Ya, .Alif],
    [.Alif, .Dhal],
    [.Nun, .Alif, .Dal, .Ya],
    [.Ra, .Ba, .Ha],
    [.Ra, .Ba],
    [.Lam, .Alif],
    [.Ta, .Dhal, .Ra, .Nun, .Ya],
    [.Fa, .Ra, .Dal, .Alif],
    [.Waw, .Alif, .Nun, .Ta],
    [.Kha, .Ya, .Ra],
    [.Alif, .Lam, .Waw, .Alif, .Ra, .Tha, .Ya, .Nun]
  ]
theorem v0_88_pair : verseCount .Arabic v0_88 = 43 ∧ verseTotal .Arabic v0_88 = 5160 := ⟨rfl, rfl⟩

/-- 21:90 (Pym 92, 5730). -/
def v0_89 : VerseOf .Arabic := [
    [.Fa, .Alif, .Seen, .Ta, .Jim, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Waw, .Waw, .Ha, .Ba, .Nun, .Alif],
    [.Lam, .Ha],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Alif, .Sad, .Lam, .Hha, .Nun, .Alif],
    [.Lam, .Ha],
    [.Zay, .Waw, .Jim, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Seen, .Alif, .Ra, .Ain, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Kha, .Ya, .Ra, .Alif, .Ta],
    [.Waw, .Ya, .Dal, .Ain, .Waw, .Nun, .Nun, .Alif],
    [.Ra, .Ghain, .Ba, .Alif],
    [.Waw, .Ra, .Ha, .Ba, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Nun, .Alif],
    [.Kha, .Alif, .Shin, .Ain, .Ya, .Nun]
  ]
theorem v0_89_pair : verseCount .Arabic v0_89 = 92 ∧ verseTotal .Arabic v0_89 = 5730 := ⟨rfl, rfl⟩

/-- 21:91 (Pym 57, 3105). -/
def v0_90 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ta, .Ya],
    [.Alif, .Hha, .Sad, .Nun, .Ta],
    [.Fa, .Ra, .Jim, .Ha, .Alif],
    [.Fa, .Nun, .Fa, .Kha, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ra, .Waw, .Hha, .Nun, .Alif],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Waw, .Alif, .Ba, .Nun, .Ha, .Alif],
    [.Alif, .Ya, .Ha],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_90_pair : verseCount .Arabic v0_90 = 57 ∧ verseTotal .Arabic v0_90 = 3105 := ⟨rfl, rfl⟩

/-- 21:92 (Pym 33, 1865). -/
def v0_91 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Mim, .Ta, .Kaf, .Mim],
    [.Alif, .Mim, .Ha],
    [.Waw, .Alif, .Hha, .Dal, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Fa, .Alif, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_91_pair : verseCount .Arabic v0_91 = 33 ∧ verseTotal .Arabic v0_91 = 1865 := ⟨rfl, rfl⟩

/-- 21:93 (Pym 30, 1457). -/
def v0_92 : VerseOf .Arabic := [
    [.Waw, .Ta, .Qaf, .Tta, .Ain, .Waw, .Alif],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Kaf, .Lam],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Ra, .Alif, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_92_pair : verseCount .Arabic v0_92 = 30 ∧ verseTotal .Arabic v0_92 = 1457 := ⟨rfl, rfl⟩

/-- 21:94 (Pym 49, 2333). -/
def v0_93 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Ya, .Ain, .Mim, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Waw, .Ha, .Waw],
    [.Mim, .Waw, .Mim, .Nun],
    [.Fa, .Lam, .Alif],
    [.Kaf, .Fa, .Ra, .Alif, .Nun],
    [.Lam, .Seen, .Ain, .Ya, .Ha],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Ha],
    [.Kaf, .Alif, .Ta, .Ba, .Waw, .Nun]
  ]
theorem v0_93_pair : verseCount .Arabic v0_93 = 49 ∧ verseTotal .Arabic v0_93 = 2333 := ⟨rfl, rfl⟩

/-- 21:95 (Pym 32, 1259). -/
def v0_94 : VerseOf .Arabic := [
    [.Waw, .Hha, .Ra, .Alif, .Mim],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif, .Ha, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_94_pair : verseCount .Arabic v0_94 = 32 ∧ verseTotal .Arabic v0_94 = 1259 := ⟨rfl, rfl⟩

/-- 21:96 (Pym 37, 2501). -/
def v0_95 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Fa, .Ta, .Hha, .Ta],
    [.Ya, .Alif, .Jim, .Waw, .Jim],
    [.Waw, .Mim, .Alif, .Jim, .Waw, .Jim],
    [.Waw, .Ha, .Mim],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Hha, .Dal, .Ba],
    [.Ya, .Nun, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_95_pair : verseCount .Arabic v0_95 = 37 ∧ verseTotal .Arabic v0_95 = 2501 := ⟨rfl, rfl⟩

/-- 21:97 (Pym 75, 7562). -/
def v0_96 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Ta, .Ra, .Ba],
    [.Alif, .Lam, .Waw, .Ain, .Dal],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Ha, .Ya],
    [.Shin, .Alif, .Kha, .Sad, .Ha],
    [.Alif, .Ba, .Sad, .Alif, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ya, .Alif],
    [.Waw, .Ya, .Lam, .Nun, .Alif],
    [.Qaf, .Dal],
    [.Kaf, .Nun, .Alif],
    [.Fa, .Ya],
    [.Ghain, .Fa, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Lam],
    [.Kaf, .Nun, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_96_pair : verseCount .Arabic v0_96 = 75 ∧ verseTotal .Arabic v0_96 = 7562 := ⟨rfl, rfl⟩

/-- 21:98 (Pym 42, 1898). -/
def v0_97 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Sad, .Ba],
    [.Jim, .Ha, .Nun, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Lam, .Ha, .Alif],
    [.Waw, .Alif, .Ra, .Dal, .Waw, .Nun]
  ]
theorem v0_97_pair : verseCount .Arabic v0_97 = 42 ∧ verseTotal .Arabic v0_97 = 1898 := ⟨rfl, rfl⟩

/-- 21:99 (Pym 35, 1297). -/
def v0_98 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Ha, .Ha],
    [.Mim, .Alif],
    [.Waw, .Ra, .Dal, .Waw, .Ha, .Alif],
    [.Waw, .Kaf, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_98_pair : verseCount .Arabic v0_98 = 35 ∧ verseTotal .Arabic v0_98 = 1297 := ⟨rfl, rfl⟩

/-- 21:100 (Pym 26, 882). -/
def v0_99 : VerseOf .Arabic := [
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Zay, .Fa, .Ya, .Ra],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_99_pair : verseCount .Arabic v0_99 = 26 ∧ verseTotal .Arabic v0_99 = 882 := ⟨rfl, rfl⟩

/-- 21:101 (Pym 38, 2094). -/
def v0_100 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Seen, .Ba, .Qaf, .Ta],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ain, .Nun, .Ha, .Alif],
    [.Mim, .Ba, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_100_pair : verseCount .Arabic v0_100 = 38 ∧ verseTotal .Arabic v0_100 = 2094 := ⟨rfl, rfl⟩

/-- 21:102 (Pym 38, 2626). -/
def v0_101 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Hha, .Seen, .Ya, .Seen, .Ha, .Alif],
    [.Waw, .Ha, .Mim],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Alif, .Shin, .Ta, .Ha, .Ta],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Kha, .Alif, .Lam, .Dal, .Waw, .Nun]
  ]
theorem v0_101_pair : verseCount .Arabic v0_101 = 38 ∧ verseTotal .Arabic v0_101 = 2626 := ⟨rfl, rfl⟩

/-- 21:103 (Pym 57, 4321). -/
def v0_102 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Hha, .Zay, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Fa, .Zay, .Ain],
    [.Alif, .Lam, .Alif, .Kaf, .Ba, .Ra],
    [.Waw, .Ta, .Ta, .Lam, .Qaf, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Ha, .Dhal, .Alif],
    [.Ya, .Waw, .Mim, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_102_pair : verseCount .Arabic v0_102 = 57 ∧ verseTotal .Arabic v0_102 = 4321 := ⟨rfl, rfl⟩

/-- 21:104 (Pym 66, 2540). -/
def v0_103 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Nun, .Tta, .Waw, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Kaf, .Tta, .Ya],
    [.Alif, .Lam, .Seen, .Jim, .Lam],
    [.Lam, .Lam, .Kaf, .Ta, .Ba],
    [.Kaf, .Mim, .Alif],
    [.Ba, .Dal, .Alif, .Nun, .Alif],
    [.Alif, .Waw, .Lam],
    [.Kha, .Lam, .Qaf],
    [.Nun, .Ain, .Ya, .Dal, .Ha],
    [.Waw, .Ain, .Dal, .Alif],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Fa, .Alif, .Ain, .Lam, .Ya, .Nun]
  ]
theorem v0_103_pair : verseCount .Arabic v0_103 = 66 ∧ verseTotal .Arabic v0_103 = 2540 := ⟨rfl, rfl⟩

/-- 21:105 (Pym 52, 4168). -/
def v0_104 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Kaf, .Ta, .Ba, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Zay, .Ba, .Waw, .Ra],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Ra, .Tha, .Ha, .Alif],
    [.Ain, .Ba, .Alif, .Dal, .Ya],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_104_pair : verseCount .Arabic v0_104 = 52 ∧ verseTotal .Arabic v0_104 = 4168 := ⟨rfl, rfl⟩

/-- 21:106 (Pym 23, 2224). -/
def v0_105 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Ba, .Lam, .Alif, .Ghain, .Alif],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ain, .Alif, .Ba, .Dal, .Ya, .Nun]
  ]
theorem v0_105_pair : verseCount .Arabic v0_105 = 23 ∧ verseTotal .Arabic v0_105 = 2224 := ⟨rfl, rfl⟩

/-- 21:107 (Pym 25, 955). -/
def v0_106 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Lam, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_106_pair : verseCount .Arabic v0_106 = 25 ∧ verseTotal .Arabic v0_106 = 955 := ⟨rfl, rfl⟩

/-- 21:108 (Pym 42, 1372). -/
def v0_107 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Fa, .Ha, .Lam],
    [.Alif, .Nun, .Ta, .Mim],
    [.Mim, .Seen, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_107_pair : verseCount .Arabic v0_107 = 42 ∧ verseTotal .Arabic v0_107 = 1372 := ⟨rfl, rfl⟩

/-- 21:109 (Pym 50, 3462). -/
def v0_108 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Qaf, .Lam],
    [.Alif, .Dhal, .Nun, .Ta, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Seen, .Waw, .Alif, .Alif],
    [.Waw, .Alif, .Nun],
    [.Alif, .Dal, .Ra, .Ya],
    [.Alif, .Qaf, .Ra, .Ya, .Ba],
    [.Alif, .Mim],
    [.Ba, .Ain, .Ya, .Dal],
    [.Mim, .Alif],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_108_pair : verseCount .Arabic v0_108 = 50 ∧ verseTotal .Arabic v0_108 = 3462 := ⟨rfl, rfl⟩

/-- 21:110 (Pym 32, 1815). -/
def v0_109 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Jim, .Ha, .Ra],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Waw, .Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Kaf, .Ta, .Mim, .Waw, .Nun]
  ]
theorem v0_109_pair : verseCount .Arabic v0_109 = 32 ∧ verseTotal .Arabic v0_109 = 1815 := ⟨rfl, rfl⟩

/-- 21:111 (Pym 29, 1658). -/
def v0_110 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Dal, .Ra, .Ya],
    [.Lam, .Ain, .Lam, .Ha],
    [.Fa, .Ta, .Nun, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_110_pair : verseCount .Arabic v0_110 = 29 ∧ verseTotal .Arabic v0_110 = 1658 := ⟨rfl, rfl⟩

/-- 21:112 (Pym 43, 2560). -/
def v0_111 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Hha, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ra, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Ta, .Ain, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Ta, .Sad, .Fa, .Waw, .Nun]
  ]
theorem v0_111_pair : verseCount .Arabic v0_111 = 43 ∧ verseTotal .Arabic v0_111 = 2560 := ⟨rfl, rfl⟩
