/-!
# The Tapestry — Quran 080, part 1 of 1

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


/-- 80:1 (Pym 27, 1370). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ain, .Ba, .Seen],
    [.Waw, .Ta, .Waw, .Lam, .Ya]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 27 ∧ verseTotal .Arabic v0_0 = 1370 := ⟨rfl, rfl⟩

/-- 80:2 (Pym 12, 213). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Jim, .Alif, .Alif, .Ha],
    [.Alif, .Lam, .Alif, .Ain, .Mim, .Ya]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 12 ∧ verseTotal .Arabic v0_1 = 213 := ⟨rfl, rfl⟩

/-- 80:3 (Pym 16, 473). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Dal, .Ra, .Ya, .Kaf],
    [.Lam, .Ain, .Lam, .Ha],
    [.Ya, .Zay, .Kaf, .Ya]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 16 ∧ verseTotal .Arabic v0_2 = 473 := ⟨rfl, rfl⟩

/-- 80:4 (Pym 18, 2583). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Ya, .Dhal, .Kaf, .Ra],
    [.Fa, .Ta, .Nun, .Fa, .Ain, .Ha],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra, .Ya]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 18 ∧ verseTotal .Arabic v0_3 = 2583 := ⟨rfl, rfl⟩

/-- 80:5 (Pym 11, 1653). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ta, .Ghain, .Nun, .Ya]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 11 ∧ verseTotal .Arabic v0_4 = 1653 := ⟨rfl, rfl⟩

/-- 80:6 (Pym 10, 1070). -/
def v0_5 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Ta],
    [.Lam, .Ha],
    [.Ta, .Sad, .Dal, .Ya]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 10 ∧ verseTotal .Arabic v0_5 = 1070 := ⟨rfl, rfl⟩

/-- 80:7 (Pym 14, 256). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Ya, .Zay, .Kaf, .Ya]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 14 ∧ verseTotal .Arabic v0_6 = 256 := ⟨rfl, rfl⟩

/-- 80:8 (Pym 14, 313). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Jim, .Alif, .Alif, .Kaf],
    [.Ya, .Seen, .Ain, .Ya]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 14 ∧ verseTotal .Arabic v0_7 = 313 := ⟨rfl, rfl⟩

/-- 80:9 (Pym 7, 937). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Ya, .Kha, .Shin, .Ya]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 7 ∧ verseTotal .Arabic v0_8 = 937 := ⟨rfl, rfl⟩

/-- 80:10 (Pym 11, 1101). -/
def v0_9 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Ta],
    [.Ain, .Nun, .Ha],
    [.Ta, .Lam, .Ha, .Ya]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 11 ∧ verseTotal .Arabic v0_9 = 1101 := ⟨rfl, rfl⟩

/-- 80:11 (Pym 12, 1433). -/
def v0_10 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Alif],
    [.Ta, .Dhal, .Kaf, .Ra, .Ha]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 12 ∧ verseTotal .Arabic v0_10 = 1433 := ⟨rfl, rfl⟩

/-- 80:12 (Pym 10, 1397). -/
def v0_11 : VerseOf .Arabic := [
    [.Fa, .Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Dhal, .Kaf, .Ra, .Ha]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 10 ∧ verseTotal .Arabic v0_11 = 1397 := ⟨rfl, rfl⟩

/-- 80:13 (Pym 10, 573). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Sad, .Hha, .Fa],
    [.Mim, .Kaf, .Ra, .Mim, .Ha]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 10 ∧ verseTotal .Arabic v0_12 = 573 := ⟨rfl, rfl⟩

/-- 80:14 (Pym 11, 660). -/
def v0_13 : VerseOf .Arabic := [
    [.Mim, .Ra, .Fa, .Waw, .Ain, .Ha],
    [.Mim, .Tta, .Ha, .Ra, .Ha]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 11 ∧ verseTotal .Arabic v0_13 = 660 := ⟨rfl, rfl⟩

/-- 80:15 (Pym 9, 372). -/
def v0_14 : VerseOf .Arabic := [
    [.Ba, .Alif, .Ya, .Dal, .Ya],
    [.Seen, .Fa, .Ra, .Ha]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 9 ∧ verseTotal .Arabic v0_14 = 372 := ⟨rfl, rfl⟩

/-- 80:16 (Pym 8, 668). -/
def v0_15 : VerseOf .Arabic := [
    [.Kaf, .Ra, .Alif, .Mim],
    [.Ba, .Ra, .Ra, .Ha]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 8 ∧ verseTotal .Arabic v0_15 = 668 := ⟨rfl, rfl⟩

/-- 80:17 (Pym 17, 1070). -/
def v0_16 : VerseOf .Arabic := [
    [.Qaf, .Ta, .Lam],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Alif],
    [.Alif, .Kaf, .Fa, .Ra, .Ha]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 17 ∧ verseTotal .Arabic v0_16 = 1070 := ⟨rfl, rfl⟩

/-- 80:18 (Pym 11, 1147). -/
def v0_17 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Alif, .Ya],
    [.Shin, .Ya, .Alif],
    [.Kha, .Lam, .Qaf, .Ha]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 11 ∧ verseTotal .Arabic v0_17 = 1147 := ⟨rfl, rfl⟩

/-- 80:19 (Pym 15, 1358). -/
def v0_18 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Nun, .Tta, .Fa, .Ha],
    [.Kha, .Lam, .Qaf, .Ha],
    [.Fa, .Qaf, .Dal, .Ra, .Ha]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 15 ∧ verseTotal .Arabic v0_18 = 1358 := ⟨rfl, rfl⟩

/-- 80:20 (Pym 12, 948). -/
def v0_19 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Ya, .Seen, .Ra, .Ha]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 12 ∧ verseTotal .Arabic v0_19 = 948 := ⟨rfl, rfl⟩

/-- 80:21 (Pym 13, 1375). -/
def v0_20 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Mim, .Alif, .Ta, .Ha],
    [.Fa, .Alif, .Qaf, .Ba, .Ra, .Ha]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 13 ∧ verseTotal .Arabic v0_20 = 1375 := ⟨rfl, rfl⟩

/-- 80:22 (Pym 13, 2100). -/
def v0_21 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Shin, .Alif, .Alif],
    [.Alif, .Nun, .Shin, .Ra, .Ha]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 13 ∧ verseTotal .Arabic v0_21 = 2100 := ⟨rfl, rfl⟩

/-- 80:23 (Pym 15, 1319). -/
def v0_22 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ya, .Qaf, .Dad],
    [.Mim, .Alif],
    [.Alif, .Mim, .Ra, .Ha]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 15 ∧ verseTotal .Arabic v0_22 = 1319 := ⟨rfl, rfl⟩

/-- 80:24 (Pym 21, 1629). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Lam, .Ya, .Nun, .Zah, .Ra],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Lam, .Ya],
    [.Tta, .Ain, .Alif, .Mim, .Ha]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 21 ∧ verseTotal .Arabic v0_23 = 1629 := ⟨rfl, rfl⟩

/-- 80:25 (Pym 16, 363). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Sad, .Ba, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Sad, .Ba, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 16 ∧ verseTotal .Arabic v0_24 = 363 := ⟨rfl, rfl⟩

/-- 80:26 (Pym 15, 2524). -/
def v0_25 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Shin, .Qaf, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Shin, .Qaf, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 15 ∧ verseTotal .Arabic v0_25 = 2524 := ⟨rfl, rfl⟩

/-- 80:27 (Pym 14, 691). -/
def v0_26 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun, .Ba, .Ta, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Hha, .Ba, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 14 ∧ verseTotal .Arabic v0_26 = 691 := ⟨rfl, rfl⟩

/-- 80:28 (Pym 10, 1038). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Ain, .Nun, .Ba, .Alif],
    [.Waw, .Qaf, .Dad, .Ba, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 10 ∧ verseTotal .Arabic v0_27 = 1038 := ⟨rfl, rfl⟩

/-- 80:29 (Pym 12, 1167). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Zay, .Ya, .Ta, .Waw, .Nun, .Alif],
    [.Waw, .Nun, .Kha, .Lam, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 12 ∧ verseTotal .Arabic v0_28 = 1167 := ⟨rfl, rfl⟩

/-- 80:30 (Pym 10, 1162). -/
def v0_29 : VerseOf .Arabic := [
    [.Waw, .Hha, .Dal, .Alif, .Ya, .Qaf],
    [.Ghain, .Lam, .Ba, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 10 ∧ verseTotal .Arabic v0_29 = 1162 := ⟨rfl, rfl⟩

/-- 80:31 (Pym 10, 127). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Fa, .Alif, .Kaf, .Ha, .Ha],
    [.Waw, .Alif, .Ba, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 10 ∧ verseTotal .Arabic v0_30 = 127 := ⟨rfl, rfl⟩

/-- 80:32 (Pym 17, 860). -/
def v0_31 : VerseOf .Arabic := [
    [.Mim, .Ta, .Alif, .Ain, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Lam, .Alif, .Nun, .Ain, .Alif, .Mim, .Kaf, .Mim]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 17 ∧ verseTotal .Arabic v0_31 = 860 := ⟨rfl, rfl⟩

/-- 80:33 (Pym 14, 1914). -/
def v0_32 : VerseOf .Arabic := [
    [.Fa, .Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Alif, .Kha, .Ha]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 14 ∧ verseTotal .Arabic v0_32 = 1914 := ⟨rfl, rfl⟩

/-- 80:34 (Pym 17, 1324). -/
def v0_33 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Fa, .Ra],
    [.Alif, .Lam, .Mim, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Kha, .Ya, .Ha]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 17 ∧ verseTotal .Arabic v0_33 = 1324 := ⟨rfl, rfl⟩

/-- 80:35 (Pym 9, 76). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Ha],
    [.Waw, .Alif, .Ba, .Ya, .Ha]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 9 ∧ verseTotal .Arabic v0_34 = 76 := ⟨rfl, rfl⟩

/-- 80:36 (Pym 12, 585). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Sad, .Alif, .Hha, .Ba, .Ta, .Ha],
    [.Waw, .Ba, .Nun, .Ya, .Ha]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 12 ∧ verseTotal .Arabic v0_35 = 585 := ⟨rfl, rfl⟩

/-- 80:37 (Pym 24, 2658). -/
def v0_36 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Lam],
    [.Alif, .Mim, .Ra, .Ya],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Shin, .Alif, .Nun],
    [.Ya, .Ghain, .Nun, .Ya, .Ha]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 24 ∧ verseTotal .Arabic v0_36 = 2658 := ⟨rfl, rfl⟩

/-- 80:38 (Pym 14, 1171). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Jim, .Waw, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Mim, .Seen, .Fa, .Ra, .Ha]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 14 ∧ verseTotal .Arabic v0_37 = 1171 := ⟨rfl, rfl⟩

/-- 80:39 (Pym 12, 1841). -/
def v0_38 : VerseOf .Arabic := [
    [.Dad, .Alif, .Hha, .Kaf, .Ha],
    [.Mim, .Seen, .Ta, .Ba, .Shin, .Ra, .Ha]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 12 ∧ verseTotal .Arabic v0_38 = 1841 := ⟨rfl, rfl⟩

/-- 80:40 (Pym 19, 2115). -/
def v0_39 : VerseOf .Arabic := [
    [.Waw, .Waw, .Jim, .Waw, .Ha],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Ghain, .Ba, .Ra, .Ha]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 19 ∧ verseTotal .Arabic v0_39 = 2115 := ⟨rfl, rfl⟩

/-- 80:41 (Pym 10, 1416). -/
def v0_40 : VerseOf .Arabic := [
    [.Ta, .Ra, .Ha, .Qaf, .Ha, .Alif],
    [.Qaf, .Ta, .Ra, .Ha]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 10 ∧ verseTotal .Arabic v0_40 = 1416 := ⟨rfl, rfl⟩

/-- 80:42 (Pym 19, 767). -/
def v0_41 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Fa, .Ra, .Ha],
    [.Alif, .Lam, .Fa, .Jim, .Ra, .Ha]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 19 ∧ verseTotal .Arabic v0_41 = 767 := ⟨rfl, rfl⟩
