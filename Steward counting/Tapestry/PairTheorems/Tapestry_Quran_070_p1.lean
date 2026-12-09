/-!
# The Tapestry — Quran 070, part 1 of 1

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


/-- 70:1 (Pym 35, 1930). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Seen, .Alif, .Lam],
    [.Seen, .Alif, .Ya, .Lam],
    [.Ba, .Ain, .Dhal, .Alif, .Ba],
    [.Waw, .Alif, .Qaf, .Ain]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 35 ∧ verseTotal .Arabic v0_0 = 1930 := ⟨rfl, rfl⟩

/-- 70:2 (Pym 17, 711). -/
def v0_1 : VerseOf .Arabic := [
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun],
    [.Lam, .Ya, .Seen],
    [.Lam, .Ha],
    [.Dal, .Alif, .Fa, .Ain]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 17 ∧ verseTotal .Arabic v0_1 = 711 := ⟨rfl, rfl⟩

/-- 70:3 (Pym 15, 1211). -/
def v0_2 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Ya],
    [.Alif, .Lam, .Mim, .Ain, .Alif, .Ra, .Jim]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 15 ∧ verseTotal .Arabic v0_2 = 1211 := ⟨rfl, rfl⟩

/-- 70:4 (Pym 47, 2660). -/
def v0_3 : VerseOf .Arabic := [
    [.Ta, .Ain, .Ra, .Jim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Waw, .Hha],
    [.Alif, .Lam, .Ya, .Ha],
    [.Fa, .Ya],
    [.Ya, .Waw, .Mim],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Qaf, .Dal, .Alif, .Ra, .Ha],
    [.Kha, .Mim, .Seen, .Ya, .Nun],
    [.Alif, .Lam, .Fa],
    [.Seen, .Nun, .Ha]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 47 ∧ verseTotal .Arabic v0_3 = 2660 := ⟨rfl, rfl⟩

/-- 70:5 (Pym 14, 750). -/
def v0_4 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Ra],
    [.Sad, .Ba, .Ra, .Alif],
    [.Jim, .Mim, .Ya, .Lam, .Alif]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 14 ∧ verseTotal .Arabic v0_4 = 750 := ⟨rfl, rfl⟩

/-- 70:6 (Pym 14, 454). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim],
    [.Ya, .Ra, .Waw, .Nun, .Ha],
    [.Ba, .Ain, .Ya, .Dal, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 14 ∧ verseTotal .Arabic v0_5 = 454 := ⟨rfl, rfl⟩

/-- 70:7 (Pym 10, 575). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Nun, .Ra, .Alif, .Ha],
    [.Qaf, .Ra, .Ya, .Ba, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 10 ∧ verseTotal .Arabic v0_6 = 575 := ⟨rfl, rfl⟩

/-- 70:8 (Pym 19, 791). -/
def v0_7 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Kaf, .Alif, .Lam, .Mim, .Ha, .Lam]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 19 ∧ verseTotal .Arabic v0_7 = 791 := ⟨rfl, rfl⟩

/-- 70:9 (Pym 17, 725). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Ta, .Kaf, .Waw, .Nun],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Kaf, .Alif, .Lam, .Ain, .Ha, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 17 ∧ verseTotal .Arabic v0_8 = 725 := ⟨rfl, rfl⟩

/-- 70:10 (Pym 16, 335). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Alif, .Lam],
    [.Hha, .Mim, .Ya, .Mim],
    [.Hha, .Mim, .Ya, .Mim, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 16 ∧ verseTotal .Arabic v0_9 = 335 := ⟨rfl, rfl⟩

/-- 70:11 (Pym 40, 2975). -/
def v0_10 : VerseOf .Arabic := [
    [.Ya, .Ba, .Sad, .Ra, .Waw, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Dal],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim],
    [.Lam, .Waw],
    [.Ya, .Fa, .Ta, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ba, .Ba, .Nun, .Ya, .Ha]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 40 ∧ verseTotal .Arabic v0_10 = 2975 := ⟨rfl, rfl⟩

/-- 70:12 (Pym 12, 1134). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Sad, .Alif, .Hha, .Ba, .Ta, .Ha],
    [.Waw, .Alif, .Kha, .Ya, .Ha]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 12 ∧ verseTotal .Arabic v0_11 = 1134 := ⟨rfl, rfl⟩

/-- 70:13 (Pym 16, 1489). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Fa, .Sad, .Ya, .Lam, .Ta, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Ta, .Waw, .Waw, .Ya, .Ha]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 16 ∧ verseTotal .Arabic v0_12 = 1489 := ⟨rfl, rfl⟩

/-- 70:14 (Pym 22, 1960). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Tha, .Mim],
    [.Ya, .Nun, .Jim, .Ya, .Ha]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 22 ∧ verseTotal .Arabic v0_13 = 1960 := ⟨rfl, rfl⟩

/-- 70:15 (Pym 10, 1048). -/
def v0_14 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Alif],
    [.Lam, .Zah, .Ya]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 10 ∧ verseTotal .Arabic v0_14 = 1048 := ⟨rfl, rfl⟩

/-- 70:16 (Pym 10, 509). -/
def v0_15 : VerseOf .Arabic := [
    [.Nun, .Zay, .Alif, .Ain, .Ha],
    [.Lam, .Lam, .Shin, .Waw, .Ya]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 10 ∧ verseTotal .Arabic v0_15 = 509 := ⟨rfl, rfl⟩

/-- 70:17 (Pym 15, 1229). -/
def v0_16 : VerseOf .Arabic := [
    [.Ta, .Dal, .Ain, .Waw],
    [.Mim, .Nun],
    [.Alif, .Dal, .Ba, .Ra],
    [.Waw, .Ta, .Waw, .Lam, .Ya]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 15 ∧ verseTotal .Arabic v0_16 = 1229 := ⟨rfl, rfl⟩

/-- 70:18 (Pym 9, 286). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Jim, .Mim, .Ain],
    [.Fa, .Alif, .Waw, .Ain, .Ya]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 9 ∧ verseTotal .Arabic v0_17 = 286 := ⟨rfl, rfl⟩

/-- 70:19 (Pym 17, 1086). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Kha, .Lam, .Qaf],
    [.Ha, .Lam, .Waw, .Ain, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 17 ∧ verseTotal .Arabic v0_18 = 1086 := ⟨rfl, rfl⟩

/-- 70:20 (Pym 15, 1425). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Dhal, .Alif],
    [.Mim, .Seen, .Ha],
    [.Alif, .Lam, .Shin, .Ra],
    [.Jim, .Zay, .Waw, .Ain, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 15 ∧ verseTotal .Arabic v0_19 = 1425 := ⟨rfl, rfl⟩

/-- 70:21 (Pym 17, 1821). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Seen, .Ha],
    [.Alif, .Lam, .Kha, .Ya, .Ra],
    [.Mim, .Nun, .Waw, .Ain, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 17 ∧ verseTotal .Arabic v0_20 = 1821 := ⟨rfl, rfl⟩

/-- 70:22 (Pym 10, 283). -/
def v0_21 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Mim, .Sad, .Lam, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 10 ∧ verseTotal .Arabic v0_21 = 283 := ⟨rfl, rfl⟩

/-- 70:23 (Pym 22, 1623). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Sad, .Lam, .Alif, .Ta, .Ha, .Mim],
    [.Dal, .Alif, .Ya, .Mim, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 22 ∧ verseTotal .Arabic v0_22 = 1623 := ⟨rfl, rfl⟩

/-- 70:24 (Pym 22, 1304). -/
def v0_23 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Hha, .Qaf],
    [.Mim, .Ain, .Lam, .Waw, .Mim]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 22 ∧ verseTotal .Arabic v0_23 = 1304 := ⟨rfl, rfl⟩

/-- 70:25 (Pym 14, 492). -/
def v0_24 : VerseOf .Arabic := [
    [.Lam, .Lam, .Seen, .Alif, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Mim, .Hha, .Ra, .Waw, .Mim]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 14 ∧ verseTotal .Arabic v0_24 = 492 := ⟨rfl, rfl⟩

/-- 70:26 (Pym 21, 1210). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Sad, .Dal, .Qaf, .Waw, .Nun],
    [.Ba, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 21 ∧ verseTotal .Arabic v0_25 = 1210 := ⟨rfl, rfl⟩

/-- 70:27 (Pym 24, 2528). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ra, .Ba, .Ha, .Mim],
    [.Mim, .Shin, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 24 ∧ verseTotal .Arabic v0_26 = 2528 := ⟨rfl, rfl⟩

/-- 70:28 (Pym 18, 2418). -/
def v0_27 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ra, .Ba, .Ha, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Alif, .Mim, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 18 ∧ verseTotal .Arabic v0_27 = 2418 := ⟨rfl, rfl⟩

/-- 70:29 (Pym 21, 2251). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Lam, .Fa, .Ra, .Waw, .Jim, .Ha, .Mim],
    [.Hha, .Alif, .Fa, .Zah, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 21 ∧ verseTotal .Arabic v0_28 = 2251 := ⟨rfl, rfl⟩

/-- 70:30 (Pym 42, 2452). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim],
    [.Alif, .Waw],
    [.Mim, .Alif],
    [.Mim, .Lam, .Kaf, .Ta],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Nun, .Ha, .Mim],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Lam, .Waw, .Mim, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 42 ∧ verseTotal .Arabic v0_29 = 2452 := ⟨rfl, rfl⟩

/-- 70:31 (Pym 30, 2895). -/
def v0_30 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Alif, .Ba, .Ta, .Ghain, .Ya],
    [.Waw, .Ra, .Alif, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Ain, .Alif, .Dal, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 30 ∧ verseTotal .Arabic v0_30 = 2895 := ⟨rfl, rfl⟩

/-- 70:32 (Pym 28, 1867). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Lam, .Alif, .Mim, .Alif, .Nun, .Alif, .Ta, .Ha, .Mim],
    [.Waw, .Ain, .Ha, .Dal, .Ha, .Mim],
    [.Ra, .Alif, .Ain, .Waw, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 28 ∧ verseTotal .Arabic v0_31 = 1867 := ⟨rfl, rfl⟩

/-- 70:33 (Pym 23, 1807). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ba, .Shin, .Ha, .Alif, .Dal, .Alif, .Ta, .Ha, .Mim],
    [.Qaf, .Alif, .Ya, .Mim, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 23 ∧ verseTotal .Arabic v0_32 = 1807 := ⟨rfl, rfl⟩

/-- 70:34 (Pym 24, 2573). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Sad, .Lam, .Alif, .Ta, .Ha, .Mim],
    [.Ya, .Hha, .Alif, .Fa, .Zah, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 24 ∧ verseTotal .Arabic v0_33 = 2573 := ⟨rfl, rfl⟩

/-- 70:35 (Pym 17, 967). -/
def v0_34 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Mim, .Kaf, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 17 ∧ verseTotal .Arabic v0_34 = 967 := ⟨rfl, rfl⟩

/-- 70:36 (Pym 24, 1585). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Mim, .Ha, .Tta, .Ain, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 24 ∧ verseTotal .Arabic v0_35 = 1585 := ⟨rfl, rfl⟩

/-- 70:37 (Pym 21, 926). -/
def v0_36 : VerseOf .Arabic := [
    [.Ain, .Nun],
    [.Alif, .Lam, .Ya, .Mim, .Ya, .Nun],
    [.Waw, .Ain, .Nun],
    [.Alif, .Lam, .Shin, .Mim, .Alif, .Lam],
    [.Ain, .Zay, .Ya, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 21 ∧ verseTotal .Arabic v0_36 = 926 := ⟨rfl, rfl⟩

/-- 70:38 (Pym 28, 1489). -/
def v0_37 : VerseOf .Arabic := [
    [.Alif, .Ya, .Tta, .Mim, .Ain],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ra, .Ya],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Dal, .Kha, .Lam],
    [.Jim, .Nun, .Ha],
    [.Nun, .Ain, .Ya, .Mim]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 28 ∧ verseTotal .Arabic v0_37 = 1489 := ⟨rfl, rfl⟩

/-- 70:39 (Pym 22, 1216). -/
def v0_38 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Mim, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 22 ∧ verseTotal .Arabic v0_38 = 1216 := ⟨rfl, rfl⟩

/-- 70:40 (Pym 35, 2911). -/
def v0_39 : VerseOf .Arabic := [
    [.Fa, .Lam, .Alif],
    [.Alif, .Qaf, .Seen, .Mim],
    [.Ba, .Ra, .Ba],
    [.Alif, .Lam, .Mim, .Shin, .Alif, .Ra, .Qaf],
    [.Waw, .Alif, .Lam, .Mim, .Ghain, .Alif, .Ra, .Ba],
    [.Alif, .Nun, .Alif],
    [.Lam, .Qaf, .Alif, .Dal, .Ra, .Waw, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 35 ∧ verseTotal .Arabic v0_39 = 2911 := ⟨rfl, rfl⟩

/-- 70:41 (Pym 31, 1618). -/
def v0_40 : VerseOf .Arabic := [
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Nun, .Ba, .Dal, .Lam],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Nun, .Hha, .Nun],
    [.Ba, .Mim, .Seen, .Ba, .Waw, .Qaf, .Ya, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 31 ∧ verseTotal .Arabic v0_40 = 1618 := ⟨rfl, rfl⟩

/-- 70:42 (Pym 42, 4127). -/
def v0_41 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Ra, .Ha, .Mim],
    [.Ya, .Kha, .Waw, .Dad, .Waw, .Alif],
    [.Waw, .Ya, .Lam, .Ain, .Ba, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Lam, .Alif, .Qaf, .Waw, .Alif],
    [.Ya, .Waw, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 42 ∧ verseTotal .Arabic v0_41 = 4127 := ⟨rfl, rfl⟩

/-- 70:43 (Pym 40, 3138). -/
def v0_42 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Jim, .Dal, .Alif, .Tha],
    [.Seen, .Ra, .Alif, .Ain, .Alif],
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ya],
    [.Nun, .Sad, .Ba],
    [.Ya, .Waw, .Fa, .Dad, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 40 ∧ verseTotal .Arabic v0_42 = 3138 := ⟨rfl, rfl⟩

/-- 70:44 (Pym 44, 4602). -/
def v0_43 : VerseOf .Arabic := [
    [.Kha, .Alif, .Shin, .Ain, .Ha],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Ta, .Ra, .Ha, .Qaf, .Ha, .Mim],
    [.Dhal, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 44 ∧ verseTotal .Arabic v0_43 = 4602 := ⟨rfl, rfl⟩
