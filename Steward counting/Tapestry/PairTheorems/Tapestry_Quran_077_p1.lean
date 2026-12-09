/-!
# The Tapestry — Quran 077, part 1 of 1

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


/-- 77:1 (Pym 32, 1905). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Alif, .Ta],
    [.Ain, .Ra, .Fa, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 32 ∧ verseTotal .Arabic v0_0 = 1905 := ⟨rfl, rfl⟩

/-- 77:2 (Pym 13, 994). -/
def v0_1 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ain, .Alif, .Sad, .Fa, .Alif, .Ta],
    [.Ain, .Sad, .Fa, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 994 := ⟨rfl, rfl⟩

/-- 77:3 (Pym 13, 1540). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Nun, .Alif, .Shin, .Ra, .Alif, .Ta],
    [.Nun, .Shin, .Ra, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 13 ∧ verseTotal .Arabic v0_2 = 1540 := ⟨rfl, rfl⟩

/-- 77:4 (Pym 13, 1274). -/
def v0_3 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Fa, .Alif, .Ra, .Qaf, .Alif, .Ta],
    [.Fa, .Ra, .Qaf, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 13 ∧ verseTotal .Arabic v0_3 = 1274 := ⟨rfl, rfl⟩

/-- 77:5 (Pym 13, 1613). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Mim, .Lam, .Qaf, .Ya, .Alif, .Ta],
    [.Dhal, .Kaf, .Ra, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 13 ∧ verseTotal .Arabic v0_4 = 1613 := ⟨rfl, rfl⟩

/-- 77:6 (Pym 10, 1929). -/
def v0_5 : VerseOf .Arabic := [
    [.Ain, .Dhal, .Ra, .Alif],
    [.Alif, .Waw],
    [.Nun, .Dhal, .Ra, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 10 ∧ verseTotal .Arabic v0_5 = 1929 := ⟨rfl, rfl⟩

/-- 77:7 (Pym 15, 835). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Lam, .Waw, .Alif, .Qaf, .Ain]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 15 ∧ verseTotal .Arabic v0_6 = 835 := ⟨rfl, rfl⟩

/-- 77:8 (Pym 14, 1421). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Nun, .Jim, .Waw, .Mim],
    [.Tta, .Mim, .Seen, .Ta]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 14 ∧ verseTotal .Arabic v0_7 = 1421 := ⟨rfl, rfl⟩

/-- 77:9 (Pym 14, 1524). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Ra, .Jim, .Ta]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 14 ∧ verseTotal .Arabic v0_8 = 1524 := ⟨rfl, rfl⟩

/-- 77:10 (Pym 14, 1365). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Nun, .Seen, .Fa, .Ta]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 14 ∧ verseTotal .Arabic v0_9 = 1365 := ⟨rfl, rfl⟩

/-- 77:11 (Pym 13, 1930). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Alif, .Qaf, .Ta, .Ta]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 13 ∧ verseTotal .Arabic v0_10 = 1930 := ⟨rfl, rfl⟩

/-- 77:12 (Pym 10, 531). -/
def v0_11 : VerseOf .Arabic := [
    [.Lam, .Alif, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Jim, .Lam, .Ta]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 10 ∧ verseTotal .Arabic v0_11 = 531 := ⟨rfl, rfl⟩

/-- 77:13 (Pym 9, 317). -/
def v0_12 : VerseOf .Arabic := [
    [.Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Sad, .Lam]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 9 ∧ verseTotal .Arabic v0_12 = 317 := ⟨rfl, rfl⟩

/-- 77:14 (Pym 18, 601). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Sad, .Lam]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 18 ∧ verseTotal .Arabic v0_13 = 601 := ⟨rfl, rfl⟩

/-- 77:15 (Pym 16, 1694). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 16 ∧ verseTotal .Arabic v0_14 = 1694 := ⟨rfl, rfl⟩

/-- 77:16 (Pym 14, 304). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Nun, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 14 ∧ verseTotal .Arabic v0_15 = 304 := ⟨rfl, rfl⟩

/-- 77:17 (Pym 15, 1999). -/
def v0_16 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Nun, .Ta, .Ba, .Ain, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 15 ∧ verseTotal .Arabic v0_16 = 1999 := ⟨rfl, rfl⟩

/-- 77:18 (Pym 17, 1376). -/
def v0_17 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Fa, .Ain, .Lam],
    [.Ba, .Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 17 ∧ verseTotal .Arabic v0_17 = 1376 := ⟨rfl, rfl⟩

/-- 77:19 (Pym 16, 1694). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 16 ∧ verseTotal .Arabic v0_18 = 1694 := ⟨rfl, rfl⟩

/-- 77:20 (Pym 18, 1148). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Nun, .Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Mim, .Alif, .Alif],
    [.Mim, .Ha, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 18 ∧ verseTotal .Arabic v0_19 = 1148 := ⟨rfl, rfl⟩

/-- 77:21 (Pym 17, 950). -/
def v0_20 : VerseOf .Arabic := [
    [.Fa, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Fa, .Ya],
    [.Qaf, .Ra, .Alif, .Ra],
    [.Mim, .Kaf, .Ya, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 17 ∧ verseTotal .Arabic v0_20 = 950 := ⟨rfl, rfl⟩

/-- 77:22 (Pym 11, 531). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya],
    [.Qaf, .Dal, .Ra],
    [.Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 11 ∧ verseTotal .Arabic v0_21 = 531 := ⟨rfl, rfl⟩

/-- 77:23 (Pym 18, 1067). -/
def v0_22 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Dal, .Ra, .Nun, .Alif],
    [.Fa, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Qaf, .Alif, .Dal, .Ra, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 18 ∧ verseTotal .Arabic v0_22 = 1067 := ⟨rfl, rfl⟩

/-- 77:24 (Pym 16, 1694). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 16 ∧ verseTotal .Arabic v0_23 = 1694 := ⟨rfl, rfl⟩

/-- 77:25 (Pym 17, 1758). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Nun, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Fa, .Alif, .Ta, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 17 ∧ verseTotal .Arabic v0_24 = 1758 := ⟨rfl, rfl⟩

/-- 77:26 (Pym 12, 476). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Hha, .Ya, .Alif, .Alif],
    [.Waw, .Alif, .Mim, .Waw, .Alif, .Ta, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 12 ∧ verseTotal .Arabic v0_25 = 476 := ⟨rfl, rfl⟩

/-- 77:27 (Pym 38, 2887). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ra, .Waw, .Alif, .Seen, .Ya],
    [.Shin, .Alif, .Mim, .Kha, .Alif, .Ta],
    [.Waw, .Alif, .Seen, .Qaf, .Ya, .Nun, .Alif, .Kaf, .Mim],
    [.Mim, .Alif, .Alif],
    [.Fa, .Ra, .Alif, .Ta, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 38 ∧ verseTotal .Arabic v0_26 = 2887 := ⟨rfl, rfl⟩

/-- 77:28 (Pym 16, 1694). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 16 ∧ verseTotal .Arabic v0_27 = 1694 := ⟨rfl, rfl⟩

/-- 77:29 (Pym 24, 1974). -/
def v0_28 : VerseOf .Arabic := [
    [.Alif, .Nun, .Tta, .Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Ta, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 24 ∧ verseTotal .Arabic v0_28 = 1974 := ⟨rfl, rfl⟩

/-- 77:30 (Pym 21, 3281). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Nun, .Tta, .Lam, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Zah, .Lam],
    [.Dhal, .Ya],
    [.Tha, .Lam, .Alif, .Tha],
    [.Shin, .Ain, .Ba]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 21 ∧ verseTotal .Arabic v0_29 = 3281 := ⟨rfl, rfl⟩

/-- 77:31 (Pym 20, 2266). -/
def v0_30 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Zah, .Lam, .Ya, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ya, .Ghain, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha, .Ba]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 20 ∧ verseTotal .Arabic v0_30 = 2266 := ⟨rfl, rfl⟩

/-- 77:32 (Pym 18, 1850). -/
def v0_31 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Alif],
    [.Ta, .Ra, .Mim, .Ya],
    [.Ba, .Shin, .Ra, .Ra],
    [.Kaf, .Alif, .Lam, .Qaf, .Sad, .Ra]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 18 ∧ verseTotal .Arabic v0_31 = 1850 := ⟨rfl, rfl⟩

/-- 77:33 (Pym 12, 920). -/
def v0_32 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Nun, .Ha],
    [.Jim, .Mim, .Alif, .Lam, .Ta],
    [.Sad, .Fa, .Ra]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 12 ∧ verseTotal .Arabic v0_32 = 920 := ⟨rfl, rfl⟩

/-- 77:34 (Pym 16, 1694). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 16 ∧ verseTotal .Arabic v0_33 = 1694 := ⟨rfl, rfl⟩

/-- 77:35 (Pym 14, 1018). -/
def v0_34 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Nun, .Tta, .Qaf, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 14 ∧ verseTotal .Arabic v0_34 = 1018 := ⟨rfl, rfl⟩

/-- 77:36 (Pym 18, 2394). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Waw, .Dhal, .Nun],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ain, .Ta, .Dhal, .Ra, .Waw, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 18 ∧ verseTotal .Arabic v0_35 = 2394 := ⟨rfl, rfl⟩

/-- 77:37 (Pym 16, 1694). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 16 ∧ verseTotal .Arabic v0_36 = 1694 := ⟨rfl, rfl⟩

/-- 77:38 (Pym 26, 1351). -/
def v0_37 : VerseOf .Arabic := [
    [.Ha, .Dhal, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Sad, .Lam],
    [.Jim, .Mim, .Ain, .Nun, .Alif, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 26 ∧ verseTotal .Arabic v0_37 = 1351 := ⟨rfl, rfl⟩

/-- 77:39 (Pym 18, 496). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Kaf, .Ya, .Dal],
    [.Fa, .Kaf, .Ya, .Dal, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 18 ∧ verseTotal .Arabic v0_38 = 496 := ⟨rfl, rfl⟩

/-- 77:40 (Pym 16, 1694). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 16 ∧ verseTotal .Arabic v0_39 = 1694 := ⟨rfl, rfl⟩

/-- 77:41 (Pym 20, 1875). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Fa, .Ya],
    [.Zah, .Lam, .Alif, .Lam],
    [.Waw, .Ain, .Ya, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 20 ∧ verseTotal .Arabic v0_40 = 1875 := ⟨rfl, rfl⟩

/-- 77:42 (Pym 15, 970). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Fa, .Waw, .Alif, .Kaf, .Ha],
    [.Mim, .Mim, .Alif],
    [.Ya, .Shin, .Ta, .Ha, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 15 ∧ verseTotal .Arabic v0_41 = 970 := ⟨rfl, rfl⟩

/-- 77:43 (Pym 29, 1798). -/
def v0_42 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Shin, .Ra, .Ba, .Waw, .Alif],
    [.Ha, .Nun, .Ya, .Ya, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 29 ∧ verseTotal .Arabic v0_42 = 1798 := ⟨rfl, rfl⟩

/-- 77:44 (Pym 19, 1141). -/
def v0_43 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 19 ∧ verseTotal .Arabic v0_43 = 1141 := ⟨rfl, rfl⟩

/-- 77:45 (Pym 16, 1694). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 16 ∧ verseTotal .Arabic v0_44 = 1694 := ⟨rfl, rfl⟩

/-- 77:46 (Pym 26, 1601). -/
def v0_45 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Waw, .Alif],
    [.Waw, .Ta, .Mim, .Ta, .Ain, .Waw, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 26 ∧ verseTotal .Arabic v0_45 = 1601 := ⟨rfl, rfl⟩

/-- 77:47 (Pym 16, 1694). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 16 ∧ verseTotal .Arabic v0_46 = 1694 := ⟨rfl, rfl⟩

/-- 77:48 (Pym 24, 1608). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ra, .Kaf, .Ain, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ra, .Kaf, .Ain, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 24 ∧ verseTotal .Arabic v0_47 = 1608 := ⟨rfl, rfl⟩

/-- 77:49 (Pym 16, 1694). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Ya, .Lam],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Lam, .Lam, .Mim, .Kaf, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 16 ∧ verseTotal .Arabic v0_48 = 1694 := ⟨rfl, rfl⟩

/-- 77:50 (Pym 18, 858). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Ba, .Alif, .Ya],
    [.Hha, .Dal, .Ya, .Tha],
    [.Ba, .Ain, .Dal, .Ha],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 18 ∧ verseTotal .Arabic v0_49 = 858 := ⟨rfl, rfl⟩
