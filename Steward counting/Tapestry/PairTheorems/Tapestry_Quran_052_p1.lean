/-!
# The Tapestry — Quran 052, part 1 of 1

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


/-- 52:1 (Pym 25, 1038). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Tta, .Waw, .Ra]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 25 ∧ verseTotal .Arabic v0_0 = 1038 := ⟨rfl, rfl⟩

/-- 52:2 (Pym 10, 744). -/
def v0_1 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Seen, .Tta, .Waw, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 10 ∧ verseTotal .Arabic v0_1 = 744 := ⟨rfl, rfl⟩

/-- 52:3 (Pym 9, 986). -/
def v0_2 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Ra, .Qaf],
    [.Mim, .Nun, .Shin, .Waw, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 9 ∧ verseTotal .Arabic v0_2 = 986 := ⟨rfl, rfl⟩

/-- 52:4 (Pym 13, 836). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ba, .Ya, .Ta],
    [.Alif, .Lam, .Mim, .Ain, .Mim, .Waw, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 13 ∧ verseTotal .Arabic v0_3 = 836 := ⟨rfl, rfl⟩

/-- 52:5 (Pym 13, 704). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Qaf, .Fa],
    [.Alif, .Lam, .Mim, .Ra, .Fa, .Waw, .Ain]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 13 ∧ verseTotal .Arabic v0_4 = 704 := ⟨rfl, rfl⟩

/-- 52:6 (Pym 13, 587). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Ba, .Hha, .Ra],
    [.Alif, .Lam, .Mim, .Seen, .Jim, .Waw, .Ra]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 13 ∧ verseTotal .Arabic v0_5 = 587 := ⟨rfl, rfl⟩

/-- 52:7 (Pym 14, 1253). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Waw, .Alif, .Qaf, .Ain]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 14 ∧ verseTotal .Arabic v0_6 = 1253 := ⟨rfl, rfl⟩

/-- 52:8 (Pym 10, 321). -/
def v0_7 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Dal, .Alif, .Fa, .Ain]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 10 ∧ verseTotal .Arabic v0_7 = 321 := ⟨rfl, rfl⟩

/-- 52:9 (Pym 17, 1082). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Mim, .Waw, .Ra],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Waw, .Ra, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 17 ∧ verseTotal .Arabic v0_8 = 1082 := ⟨rfl, rfl⟩

/-- 52:10 (Pym 15, 1014). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Ta, .Seen, .Ya, .Ra],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Seen, .Ya, .Ra, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 15 ∧ verseTotal .Arabic v0_9 = 1014 := ⟨rfl, rfl⟩

/-- 52:11 (Pym 17, 1774). -/
def v0_10 : VerseOf .Arabic := [
    [.Fa, .Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 17 ∧ verseTotal .Arabic v0_10 = 1774 := ⟨rfl, rfl⟩

/-- 52:12 (Pym 18, 2500). -/
def v0_11 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Fa, .Ya],
    [.Kha, .Waw, .Dad],
    [.Ya, .Lam, .Ain, .Ba, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 18 ∧ verseTotal .Arabic v0_11 = 2500 := ⟨rfl, rfl⟩

/-- 52:13 (Pym 21, 661). -/
def v0_12 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Nun, .Alif, .Ra],
    [.Jim, .Ha, .Nun, .Mim],
    [.Dal, .Ain, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 21 ∧ verseTotal .Arabic v0_12 = 661 := ⟨rfl, rfl⟩

/-- 52:14 (Pym 25, 3129). -/
def v0_13 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha, .Alif],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 25 ∧ verseTotal .Arabic v0_13 = 3129 := ⟨rfl, rfl⟩

/-- 52:15 (Pym 22, 2366). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Fa, .Seen, .Hha, .Ra],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Mim],
    [.Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 22 ∧ verseTotal .Arabic v0_14 = 2366 := ⟨rfl, rfl⟩

/-- 52:16 (Pym 53, 3193). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Sad, .Lam, .Waw, .Ha, .Alif],
    [.Fa, .Alif, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Alif, .Waw],
    [.Lam, .Alif],
    [.Ta, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Seen, .Waw, .Alif, .Alif],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ta, .Jim, .Zay, .Waw, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 53 ∧ verseTotal .Arabic v0_15 = 3193 := ⟨rfl, rfl⟩

/-- 52:17 (Pym 20, 1402). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 20 ∧ verseTotal .Arabic v0_16 = 1402 := ⟨rfl, rfl⟩

/-- 52:18 (Pym 38, 2173). -/
def v0_17 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kaf, .Ha, .Ya, .Nun],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Waw, .Waw, .Qaf, .Alif, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 38 ∧ verseTotal .Arabic v0_17 = 2173 := ⟨rfl, rfl⟩

/-- 52:19 (Pym 29, 1798). -/
def v0_18 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Shin, .Ra, .Ba, .Waw, .Alif],
    [.Ha, .Nun, .Ya, .Ya, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 29 ∧ verseTotal .Arabic v0_18 = 1798 := ⟨rfl, rfl⟩

/-- 52:20 (Pym 33, 1865). -/
def v0_19 : VerseOf .Arabic := [
    [.Mim, .Ta, .Kaf, .Ya, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Seen, .Ra, .Ra],
    [.Mim, .Sad, .Fa, .Waw, .Fa, .Ha],
    [.Waw, .Zay, .Waw, .Jim, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Hha, .Waw, .Ra],
    [.Ain, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 33 ∧ verseTotal .Arabic v0_19 = 1865 := ⟨rfl, rfl⟩

/-- 52:21 (Pym 84, 6811). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Ta, .Ha, .Mim],
    [.Dhal, .Ra, .Ya, .Ta, .Ha, .Mim],
    [.Ba, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Alif, .Lam, .Hha, .Qaf, .Nun, .Alif],
    [.Ba, .Ha, .Mim],
    [.Dhal, .Ra, .Ya, .Ta, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Ta, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ra, .Ya],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Seen, .Ba],
    [.Ra, .Ha, .Ya, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 84 ∧ verseTotal .Arabic v0_20 = 6811 := ⟨rfl, rfl⟩

/-- 52:22 (Pym 28, 1200). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Dal, .Dal, .Nun, .Alif, .Ha, .Mim],
    [.Ba, .Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Waw, .Lam, .Hha, .Mim],
    [.Mim, .Mim, .Alif],
    [.Ya, .Shin, .Ta, .Ha, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 28 ∧ verseTotal .Arabic v0_21 = 1200 := ⟨rfl, rfl⟩

/-- 52:23 (Pym 33, 2923). -/
def v0_22 : VerseOf .Arabic := [
    [.Ya, .Ta, .Nun, .Alif, .Zay, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Kaf, .Alif, .Seen, .Alif],
    [.Lam, .Alif],
    [.Lam, .Ghain, .Waw],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Alif, .Tha, .Ya, .Mim]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 33 ∧ verseTotal .Arabic v0_22 = 2923 := ⟨rfl, rfl⟩

/-- 52:24 (Pym 32, 1816). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Ya, .Tta, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ghain, .Lam, .Mim, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Waw, .Lam, .Waw],
    [.Mim, .Kaf, .Nun, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 32 ∧ verseTotal .Arabic v0_23 = 1816 := ⟨rfl, rfl⟩

/-- 52:25 (Pym 24, 2596). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Ba, .Lam],
    [.Ba, .Ain, .Dad, .Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Ba, .Ain, .Dad],
    [.Ya, .Ta, .Seen, .Alif, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 24 ∧ verseTotal .Arabic v0_24 = 2596 := ⟨rfl, rfl⟩

/-- 52:26 (Pym 27, 1150). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Ya],
    [.Alif, .Ha, .Lam, .Nun, .Alif],
    [.Mim, .Shin, .Fa, .Qaf, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 27 ∧ verseTotal .Arabic v0_25 = 1150 := ⟨rfl, rfl⟩

/-- 52:27 (Pym 28, 1511). -/
def v0_26 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Waw, .Waw, .Qaf, .Alif, .Nun, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Waw, .Mim]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 28 ∧ verseTotal .Arabic v0_26 = 1511 := ⟨rfl, rfl⟩

/-- 52:28 (Pym 31, 1069). -/
def v0_27 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Nun, .Dal, .Ain, .Waw, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ba, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 31 ∧ verseTotal .Arabic v0_27 = 1069 := ⟨rfl, rfl⟩

/-- 52:29 (Pym 31, 2620). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Kaf, .Ra],
    [.Fa, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ba, .Nun, .Ain, .Mim, .Ta],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Kaf, .Alif, .Ha, .Nun],
    [.Waw, .Lam, .Alif],
    [.Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 31 ∧ verseTotal .Arabic v0_28 = 2620 := ⟨rfl, rfl⟩

/-- 52:30 (Pym 28, 1952). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Shin, .Alif, .Ain, .Ra],
    [.Nun, .Ta, .Ra, .Ba, .Sad],
    [.Ba, .Ha],
    [.Ra, .Ya, .Ba],
    [.Alif, .Lam, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 28 ∧ verseTotal .Arabic v0_29 = 1952 := ⟨rfl, rfl⟩

/-- 52:31 (Pym 27, 2053). -/
def v0_30 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Ta, .Ra, .Ba, .Sad, .Waw, .Alif],
    [.Fa, .Alif, .Nun, .Ya],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Ra, .Ba, .Sad, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 27 ∧ verseTotal .Arabic v0_30 = 2053 := ⟨rfl, rfl⟩

/-- 52:32 (Pym 31, 2858). -/
def v0_31 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ta, .Alif, .Mim, .Ra, .Ha, .Mim],
    [.Alif, .Hha, .Lam, .Alif, .Mim, .Ha, .Mim],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Alif, .Mim],
    [.Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Tta, .Alif, .Ghain, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 31 ∧ verseTotal .Arabic v0_31 = 2858 := ⟨rfl, rfl⟩

/-- 52:33 (Pym 23, 1009). -/
def v0_32 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ta, .Qaf, .Waw, .Lam, .Ha],
    [.Ba, .Lam],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 23 ∧ verseTotal .Arabic v0_32 = 1009 := ⟨rfl, rfl⟩

/-- 52:34 (Pym 29, 2011). -/
def v0_33 : VerseOf .Arabic := [
    [.Fa, .Lam, .Ya, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Hha, .Dal, .Ya, .Tha],
    [.Mim, .Tha, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 29 ∧ verseTotal .Arabic v0_33 = 2011 := ⟨rfl, rfl⟩

/-- 52:35 (Pym 27, 3293). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Kha, .Lam, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Shin, .Ya, .Alif],
    [.Alif, .Mim],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Qaf, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 27 ∧ verseTotal .Arabic v0_34 = 3293 := ⟨rfl, rfl⟩

/-- 52:36 (Pym 31, 2640). -/
def v0_35 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Kha, .Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Lam],
    [.Lam, .Alif],
    [.Ya, .Waw, .Qaf, .Nun, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 31 ∧ verseTotal .Arabic v0_35 = 2640 := ⟨rfl, rfl⟩

/-- 52:37 (Pym 28, 1622). -/
def v0_36 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ain, .Nun, .Dal, .Ha, .Mim],
    [.Kha, .Zay, .Alif, .Ya, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Mim],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Tta, .Ra, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 28 ∧ verseTotal .Arabic v0_36 = 1622 := ⟨rfl, rfl⟩

/-- 52:38 (Pym 40, 2407). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Seen, .Lam, .Mim],
    [.Ya, .Seen, .Ta, .Mim, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Ha],
    [.Fa, .Lam, .Ya, .Alif, .Ta],
    [.Mim, .Seen, .Ta, .Mim, .Ain, .Ha, .Mim],
    [.Ba, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 40 ∧ verseTotal .Arabic v0_37 = 2407 := ⟨rfl, rfl⟩

/-- 52:39 (Pym 20, 795). -/
def v0_38 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ba, .Nun, .Alif, .Ta],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Ba, .Nun, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 20 ∧ verseTotal .Arabic v0_38 = 795 := ⟨rfl, rfl⟩

/-- 52:40 (Pym 27, 3003). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ta, .Seen, .Alif, .Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Alif],
    [.Fa, .Ha, .Mim],
    [.Mim, .Nun],
    [.Mim, .Ghain, .Ra, .Mim],
    [.Mim, .Tha, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 27 ∧ verseTotal .Arabic v0_39 = 3003 := ⟨rfl, rfl⟩

/-- 52:41 (Pym 21, 1866). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ain, .Nun, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Fa, .Ha, .Mim],
    [.Ya, .Kaf, .Ta, .Ba, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 21 ∧ verseTotal .Arabic v0_40 = 1866 := ⟨rfl, rfl⟩

/-- 52:42 (Pym 33, 1740). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Kaf, .Ya, .Dal, .Alif],
    [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Kaf, .Ya, .Dal, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 33 ∧ verseTotal .Arabic v0_41 = 1740 := ⟨rfl, rfl⟩

/-- 52:43 (Pym 33, 2312). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 33 ∧ verseTotal .Arabic v0_42 = 2312 := ⟨rfl, rfl⟩

/-- 52:44 (Pym 39, 1359). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Ra, .Waw, .Alif],
    [.Kaf, .Seen, .Fa, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Seen, .Alif, .Qaf, .Tta, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Seen, .Hha, .Alif, .Ba],
    [.Mim, .Ra, .Kaf, .Waw, .Mim]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 39 ∧ verseTotal .Arabic v0_43 = 1359 := ⟨rfl, rfl⟩

/-- 52:45 (Pym 32, 2854). -/
def v0_44 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Ra, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Lam, .Alif, .Qaf, .Waw, .Alif],
    [.Ya, .Waw, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Ya, .Ha],
    [.Ya, .Sad, .Ain, .Qaf, .Waw, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 32 ∧ verseTotal .Arabic v0_44 = 2854 := ⟨rfl, rfl⟩

/-- 52:46 (Pym 33, 2210). -/
def v0_45 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Kaf, .Ya, .Dal, .Ha, .Mim],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 33 ∧ verseTotal .Arabic v0_45 = 2210 := ⟨rfl, rfl⟩

/-- 52:47 (Pym 42, 4547). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Dal, .Waw, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 42 ∧ verseTotal .Arabic v0_46 = 4547 := ⟨rfl, rfl⟩

/-- 52:48 (Pym 41, 1920). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Ba, .Ra],
    [.Lam, .Hha, .Kaf, .Mim],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Alif, .Nun, .Kaf],
    [.Ba, .Alif, .Ain, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Seen, .Ba, .Hha],
    [.Ba, .Hha, .Mim, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Hha, .Ya, .Nun],
    [.Ta, .Qaf, .Waw, .Mim]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 41 ∧ verseTotal .Arabic v0_47 = 1920 := ⟨rfl, rfl⟩

/-- 52:49 (Pym 25, 696). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Fa, .Seen, .Ba, .Hha, .Ha],
    [.Waw, .Alif, .Dal, .Ba, .Alif, .Ra],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Mim]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 25 ∧ verseTotal .Arabic v0_48 = 696 := ⟨rfl, rfl⟩
