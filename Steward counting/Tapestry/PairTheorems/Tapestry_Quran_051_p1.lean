/-!
# The Tapestry — Quran 051, part 1 of 1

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


/-- 51:1 (Pym 32, 3042). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Waw, .Alif, .Lam, .Dhal, .Alif, .Ra, .Ya, .Alif, .Ta],
    [.Dhal, .Ra, .Waw, .Alif]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 32 ∧ verseTotal .Arabic v0_0 = 3042 := ⟨rfl, rfl⟩

/-- 51:2 (Pym 13, 898). -/
def v0_1 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Hha, .Alif, .Mim, .Lam, .Alif, .Ta],
    [.Waw, .Qaf, .Ra, .Alif]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 898 := ⟨rfl, rfl⟩

/-- 51:3 (Pym 13, 997). -/
def v0_2 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Jim, .Alif, .Ra, .Ya, .Alif, .Ta],
    [.Ya, .Seen, .Ra, .Alif]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 13 ∧ verseTotal .Arabic v0_2 = 997 := ⟨rfl, rfl⟩

/-- 51:4 (Pym 13, 994). -/
def v0_3 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Mim, .Qaf, .Seen, .Mim, .Alif, .Ta],
    [.Alif, .Mim, .Ra, .Alif]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 13 ∧ verseTotal .Arabic v0_3 = 994 := ⟨rfl, rfl⟩

/-- 51:5 (Pym 15, 853). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Lam, .Sad, .Alif, .Dal, .Qaf]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 15 ∧ verseTotal .Arabic v0_4 = 853 := ⟨rfl, rfl⟩

/-- 51:6 (Pym 13, 359). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Dal, .Ya, .Nun],
    [.Lam, .Waw, .Alif, .Qaf, .Ain]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 13 ∧ verseTotal .Arabic v0_5 = 359 := ⟨rfl, rfl⟩

/-- 51:7 (Pym 15, 1301). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Hha, .Ba, .Kaf]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 15 ∧ verseTotal .Arabic v0_6 = 1301 := ⟨rfl, rfl⟩

/-- 51:8 (Pym 15, 1517). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf, .Mim],
    [.Lam, .Fa, .Ya],
    [.Qaf, .Waw, .Lam],
    [.Mim, .Kha, .Ta, .Lam, .Fa]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 15 ∧ verseTotal .Arabic v0_7 = 1517 := ⟨rfl, rfl⟩

/-- 51:9 (Pym 12, 432). -/
def v0_8 : VerseOf .Arabic := [
    [.Ya, .Waw, .Fa, .Kaf],
    [.Ain, .Nun, .Ha],
    [.Mim, .Nun],
    [.Alif, .Fa, .Kaf]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 12 ∧ verseTotal .Arabic v0_8 = 432 := ⟨rfl, rfl⟩

/-- 51:10 (Pym 11, 1508). -/
def v0_9 : VerseOf .Arabic := [
    [.Qaf, .Ta, .Lam],
    [.Alif, .Lam, .Kha, .Ra, .Alif, .Sad, .Waw, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 11 ∧ verseTotal .Arabic v0_9 = 1508 := ⟨rfl, rfl⟩

/-- 51:11 (Pym 18, 2293). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ha, .Mim],
    [.Fa, .Ya],
    [.Ghain, .Mim, .Ra, .Ha],
    [.Seen, .Alif, .Ha, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 18 ∧ verseTotal .Arabic v0_10 = 2293 := ⟨rfl, rfl⟩

/-- 51:12 (Pym 18, 370). -/
def v0_11 : VerseOf .Arabic := [
    [.Ya, .Seen, .Alif, .Lam, .Waw, .Nun],
    [.Alif, .Ya, .Alif, .Nun],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Dal, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 18 ∧ verseTotal .Arabic v0_11 = 370 := ⟨rfl, rfl⟩

/-- 51:13 (Pym 19, 1089). -/
def v0_12 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ha, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ya, .Fa, .Ta, .Nun, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 19 ∧ verseTotal .Arabic v0_12 = 1089 := ⟨rfl, rfl⟩

/-- 51:14 (Pym 32, 4786). -/
def v0_13 : VerseOf .Arabic := [
    [.Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Fa, .Ta, .Nun, .Ta, .Kaf, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ba, .Ha],
    [.Ta, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 32 ∧ verseTotal .Arabic v0_13 = 4786 := ⟨rfl, rfl⟩

/-- 51:15 (Pym 20, 1368). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Fa, .Ya],
    [.Jim, .Nun, .Alif, .Ta],
    [.Waw, .Ain, .Ya, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 20 ∧ verseTotal .Arabic v0_14 = 1368 := ⟨rfl, rfl⟩

/-- 51:16 (Pym 37, 3370). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Kha, .Dhal, .Ya, .Nun],
    [.Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Ba, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 37 ∧ verseTotal .Arabic v0_15 = 3370 := ⟨rfl, rfl⟩

/-- 51:17 (Pym 25, 625). -/
def v0_16 : VerseOf .Arabic := [
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Mim, .Alif],
    [.Ya, .Ha, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 25 ∧ verseTotal .Arabic v0_16 = 625 := ⟨rfl, rfl⟩

/-- 51:18 (Pym 19, 2160). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Ba, .Alif, .Lam, .Alif, .Seen, .Hha, .Alif, .Ra],
    [.Ha, .Mim],
    [.Ya, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 19 ∧ verseTotal .Arabic v0_17 = 2160 := ⟨rfl, rfl⟩

/-- 51:19 (Pym 26, 819). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ya],
    [.Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Hha, .Qaf],
    [.Lam, .Lam, .Seen, .Alif, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Mim, .Hha, .Ra, .Waw, .Mim]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 26 ∧ verseTotal .Arabic v0_18 = 819 := ⟨rfl, rfl⟩

/-- 51:20 (Pym 20, 1856). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Ya, .Alif, .Ta],
    [.Lam, .Lam, .Mim, .Waw, .Qaf, .Nun, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 20 ∧ verseTotal .Arabic v0_19 = 1856 := ⟨rfl, rfl⟩

/-- 51:21 (Pym 19, 1207). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 19 ∧ verseTotal .Arabic v0_20 = 1207 := ⟨rfl, rfl⟩

/-- 51:22 (Pym 23, 1179). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ra, .Zay, .Qaf, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 23 ∧ verseTotal .Arabic v0_21 = 1179 := ⟨rfl, rfl⟩

/-- 51:23 (Pym 37, 2990). -/
def v0_22 : VerseOf .Arabic := [
    [.Fa, .Waw, .Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun, .Ha],
    [.Lam, .Hha, .Qaf],
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Alif, .Nun, .Kaf, .Mim],
    [.Ta, .Nun, .Tta, .Qaf, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 37 ∧ verseTotal .Arabic v0_22 = 2990 := ⟨rfl, rfl⟩

/-- 51:24 (Pym 28, 2519). -/
def v0_23 : VerseOf .Arabic := [
    [.Ha, .Lam],
    [.Alif, .Ta, .Alif, .Kaf],
    [.Hha, .Dal, .Ya, .Tha],
    [.Dad, .Ya, .Fa],
    [.Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Alif, .Lam, .Mim, .Kaf, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 28 ∧ verseTotal .Arabic v0_23 = 2519 := ⟨rfl, rfl⟩

/-- 51:25 (Pym 38, 2581). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Lam, .Alif, .Mim, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Seen, .Lam, .Alif, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Nun, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 38 ∧ verseTotal .Arabic v0_24 = 2581 := ⟨rfl, rfl⟩

/-- 51:26 (Pym 23, 1713). -/
def v0_25 : VerseOf .Arabic := [
    [.Fa, .Ra, .Alif, .Ghain],
    [.Alif, .Lam, .Ya],
    [.Alif, .Ha, .Lam, .Ha],
    [.Fa, .Jim, .Alif, .Alif],
    [.Ba, .Ain, .Jim, .Lam],
    [.Seen, .Mim, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 23 ∧ verseTotal .Arabic v0_25 = 1713 := ⟨rfl, rfl⟩

/-- 51:27 (Pym 22, 1143). -/
def v0_26 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Ra, .Ba, .Ha],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Alif],
    [.Ta, .Alif, .Kaf, .Lam, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 22 ∧ verseTotal .Arabic v0_26 = 1143 := ⟨rfl, rfl⟩

/-- 51:28 (Pym 38, 3971). -/
def v0_27 : VerseOf .Arabic := [
    [.Fa, .Alif, .Waw, .Jim, .Seen],
    [.Mim, .Nun, .Ha, .Mim],
    [.Kha, .Ya, .Fa, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Kha, .Fa],
    [.Waw, .Ba, .Shin, .Ra, .Waw, .Ha],
    [.Ba, .Ghain, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 38 ∧ verseTotal .Arabic v0_27 = 3971 := ⟨rfl, rfl⟩

/-- 51:29 (Pym 39, 3098). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Alif, .Qaf, .Ba, .Lam, .Ta],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Ha],
    [.Fa, .Ya],
    [.Sad, .Ra, .Ha],
    [.Fa, .Sad, .Kaf, .Ta],
    [.Waw, .Jim, .Ha, .Ha, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Ain, .Jim, .Waw, .Zay],
    [.Ain, .Qaf, .Ya, .Mim]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 39 ∧ verseTotal .Arabic v0_28 = 3098 := ⟨rfl, rfl⟩

/-- 51:30 (Pym 32, 1618). -/
def v0_29 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 32 ∧ verseTotal .Arabic v0_29 = 1618 := ⟨rfl, rfl⟩

/-- 51:31 (Pym 23, 1357). -/
def v0_30 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Fa, .Mim, .Alif],
    [.Kha, .Tta, .Ba, .Kaf, .Mim],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 23 ∧ verseTotal .Arabic v0_30 = 1357 := ⟨rfl, rfl⟩

/-- 51:32 (Pym 26, 1062). -/
def v0_31 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 26 ∧ verseTotal .Arabic v0_31 = 1062 := ⟨rfl, rfl⟩

/-- 51:33 (Pym 20, 901). -/
def v0_32 : VerseOf .Arabic := [
    [.Lam, .Nun, .Ra, .Seen, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Hha, .Jim, .Alif, .Ra, .Ha],
    [.Mim, .Nun],
    [.Tta, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 20 ∧ verseTotal .Arabic v0_32 = 901 := ⟨rfl, rfl⟩

/-- 51:34 (Pym 19, 997). -/
def v0_33 : VerseOf .Arabic := [
    [.Mim, .Seen, .Waw, .Mim, .Ha],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Lam, .Mim, .Seen, .Ra, .Fa, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 19 ∧ verseTotal .Arabic v0_33 = 997 := ⟨rfl, rfl⟩

/-- 51:35 (Pym 26, 1509). -/
def v0_34 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Ra, .Jim, .Nun, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 26 ∧ verseTotal .Arabic v0_34 = 1509 := ⟨rfl, rfl⟩

/-- 51:36 (Pym 28, 2254). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Waw, .Jim, .Dal, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Ba, .Ya, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 28 ∧ verseTotal .Arabic v0_35 = 2254 := ⟨rfl, rfl⟩

/-- 51:37 (Pym 36, 3272). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Ta, .Ra, .Kaf, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ya, .Ha],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 36 ∧ verseTotal .Arabic v0_36 = 3272 := ⟨rfl, rfl⟩

/-- 51:38 (Pym 34, 1961). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Dhal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ba, .Seen, .Lam, .Tta, .Alif, .Nun],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 34 ∧ verseTotal .Arabic v0_37 = 1961 := ⟨rfl, rfl⟩

/-- 51:39 (Pym 25, 1365). -/
def v0_38 : VerseOf .Arabic := [
    [.Fa, .Ta, .Waw, .Lam, .Ya],
    [.Ba, .Ra, .Kaf, .Nun, .Ha],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Seen, .Alif, .Hha, .Ra],
    [.Alif, .Waw],
    [.Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 25 ∧ verseTotal .Arabic v0_38 = 1365 := ⟨rfl, rfl⟩

/-- 51:40 (Pym 34, 2747). -/
def v0_39 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Dhal, .Nun, .Alif, .Ha],
    [.Waw, .Jim, .Nun, .Waw, .Dal, .Ha],
    [.Fa, .Nun, .Ba, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ya, .Mim],
    [.Waw, .Ha, .Waw],
    [.Mim, .Lam, .Ya, .Mim]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 34 ∧ verseTotal .Arabic v0_39 = 2747 := ⟨rfl, rfl⟩

/-- 51:41 (Pym 30, 1869). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ya],
    [.Ain, .Alif, .Dal],
    [.Alif, .Dhal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Ya, .Hha],
    [.Alif, .Lam, .Ain, .Qaf, .Ya, .Mim]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 30 ∧ verseTotal .Arabic v0_40 = 1869 := ⟨rfl, rfl⟩

/-- 51:42 (Pym 32, 3539). -/
def v0_41 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ta, .Dhal, .Ra],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Alif, .Ta, .Ta],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Alif],
    [.Jim, .Ain, .Lam, .Ta, .Ha],
    [.Kaf, .Alif, .Lam, .Ra, .Mim, .Ya, .Mim]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 32 ∧ verseTotal .Arabic v0_41 = 3539 := ⟨rfl, rfl⟩

/-- 51:43 (Pym 27, 2965). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ya],
    [.Tha, .Mim, .Waw, .Dal],
    [.Alif, .Dhal],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Ha, .Mim],
    [.Ta, .Mim, .Ta, .Ain, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Hha, .Ya, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 27 ∧ verseTotal .Arabic v0_42 = 2965 := ⟨rfl, rfl⟩

/-- 51:44 (Pym 37, 4555). -/
def v0_43 : VerseOf .Arabic := [
    [.Fa, .Ain, .Ta, .Waw, .Alif],
    [.Ain, .Nun],
    [.Alif, .Mim, .Ra],
    [.Ra, .Ba, .Ha, .Mim],
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Sad, .Alif, .Ain, .Qaf, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ya, .Nun, .Zah, .Ra, .Waw, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 37 ∧ verseTotal .Arabic v0_43 = 4555 := ⟨rfl, rfl⟩

/-- 51:45 (Pym 32, 1875). -/
def v0_44 : VerseOf .Arabic := [
    [.Fa, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Tta, .Alif, .Ain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ya, .Alif, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Nun, .Ta, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 32 ∧ verseTotal .Arabic v0_44 = 1875 := ⟨rfl, rfl⟩

/-- 51:46 (Pym 31, 1060). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Waw, .Mim],
    [.Nun, .Waw, .Hha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 31 ∧ verseTotal .Arabic v0_45 = 1060 := ⟨rfl, rfl⟩

/-- 51:47 (Pym 29, 595). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Ba, .Nun, .Ya, .Nun, .Alif, .Ha, .Alif],
    [.Ba, .Alif, .Ya, .Dal],
    [.Waw, .Alif, .Nun, .Alif],
    [.Lam, .Mim, .Waw, .Seen, .Ain, .Waw, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 29 ∧ verseTotal .Arabic v0_46 = 595 := ⟨rfl, rfl⟩

/-- 51:48 (Pym 25, 2052). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ra, .Shin, .Nun, .Alif, .Ha, .Alif],
    [.Fa, .Nun, .Ain, .Mim],
    [.Alif, .Lam, .Mim, .Alif, .Ha, .Dal, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 25 ∧ verseTotal .Arabic v0_47 = 2052 := ⟨rfl, rfl⟩

/-- 51:49 (Pym 29, 2880). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Zay, .Waw, .Jim, .Ya, .Nun],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 29 ∧ verseTotal .Arabic v0_48 = 2880 := ⟨rfl, rfl⟩

/-- 51:50 (Pym 29, 1782). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun, .Ha],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 29 ∧ verseTotal .Arabic v0_49 = 1782 := ⟨rfl, rfl⟩

/-- 51:51 (Pym 39, 2869). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Alif, .Kha, .Ra],
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun, .Ha],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 39 ∧ verseTotal .Arabic v0_50 = 2869 := ⟨rfl, rfl⟩

/-- 51:52 (Pym 46, 3261). -/
def v0_51 : VerseOf .Arabic := [
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Mim, .Alif],
    [.Alif, .Ta, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Alif, .Hha, .Ra],
    [.Alif, .Waw],
    [.Mim, .Jim, .Nun, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 46 ∧ verseTotal .Arabic v0_51 = 3261 := ⟨rfl, rfl⟩

/-- 51:53 (Pym 21, 1801). -/
def v0_52 : VerseOf .Arabic := [
    [.Alif, .Ta, .Waw, .Alif, .Sad, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ba, .Lam],
    [.Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Tta, .Alif, .Ghain, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 21 ∧ verseTotal .Arabic v0_52 = 1801 := ⟨rfl, rfl⟩

/-- 51:54 (Pym 19, 1371). -/
def v0_53 : VerseOf .Arabic := [
    [.Fa, .Ta, .Waw, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Fa, .Mim, .Alif],
    [.Alif, .Nun, .Ta],
    [.Ba, .Mim, .Lam, .Waw, .Mim]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 19 ∧ verseTotal .Arabic v0_53 = 1371 := ⟨rfl, rfl⟩

/-- 51:55 (Pym 25, 2845). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Dhal, .Kaf, .Ra],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Kaf, .Ra, .Ya],
    [.Ta, .Nun, .Fa, .Ain],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 25 ∧ verseTotal .Arabic v0_54 = 2845 := ⟨rfl, rfl⟩

/-- 51:56 (Pym 27, 1613). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Ta],
    [.Alif, .Lam, .Jim, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Seen],
    [.Alif, .Lam, .Alif],
    [.Lam, .Ya, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 27 ∧ verseTotal .Arabic v0_55 = 1613 := ⟨rfl, rfl⟩

/-- 51:57 (Pym 30, 1286). -/
def v0_56 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Ra, .Ya, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ra, .Zay, .Qaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ya, .Tta, .Ain, .Mim, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 30 ∧ verseTotal .Arabic v0_56 = 1286 := ⟨rfl, rfl⟩

/-- 51:58 (Pym 27, 1846). -/
def v0_57 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ra, .Zay, .Alif, .Qaf],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Qaf, .Waw, .Ha],
    [.Alif, .Lam, .Mim, .Ta, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 27 ∧ verseTotal .Arabic v0_57 = 1846 := ⟨rfl, rfl⟩

/-- 51:59 (Pym 43, 4902). -/
def v0_58 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Dhal, .Nun, .Waw, .Ba, .Alif],
    [.Mim, .Tha, .Lam],
    [.Dhal, .Nun, .Waw, .Ba],
    [.Alif, .Sad, .Hha, .Alif, .Ba, .Ha, .Mim],
    [.Fa, .Lam, .Alif],
    [.Ya, .Seen, .Ta, .Ain, .Jim, .Lam, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 43 ∧ verseTotal .Arabic v0_58 = 4902 := ⟨rfl, rfl⟩

/-- 51:60 (Pym 31, 2331). -/
def v0_59 : VerseOf .Arabic := [
    [.Fa, .Waw, .Ya, .Lam],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ya, .Waw, .Mim, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 31 ∧ verseTotal .Arabic v0_59 = 2331 := ⟨rfl, rfl⟩
