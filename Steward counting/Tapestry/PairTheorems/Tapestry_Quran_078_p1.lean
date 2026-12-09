/-!
# The Tapestry — Quran 078, part 1 of 1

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


/-- 78:1 (Pym 29, 1454). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Ain, .Mim],
    [.Ya, .Ta, .Seen, .Alif, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 29 ∧ verseTotal .Arabic v0_0 = 1454 := ⟨rfl, rfl⟩

/-- 78:2 (Pym 13, 1255). -/
def v0_1 : VerseOf .Arabic := [
    [.Ain, .Nun],
    [.Alif, .Lam, .Nun, .Ba, .Alif],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 13 ∧ verseTotal .Arabic v0_1 = 1255 := ⟨rfl, rfl⟩

/-- 78:3 (Pym 16, 2087). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ha, .Mim],
    [.Fa, .Ya, .Ha],
    [.Mim, .Kha, .Ta, .Lam, .Fa, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 16 ∧ verseTotal .Arabic v0_2 = 2087 := ⟨rfl, rfl⟩

/-- 78:4 (Pym 10, 317). -/
def v0_3 : VerseOf .Arabic := [
    [.Kaf, .Lam, .Alif],
    [.Seen, .Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 10 ∧ verseTotal .Arabic v0_3 = 317 := ⟨rfl, rfl⟩

/-- 78:5 (Pym 12, 857). -/
def v0_4 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Kaf, .Lam, .Alif],
    [.Seen, .Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 12 ∧ verseTotal .Arabic v0_4 = 857 := ⟨rfl, rfl⟩

/-- 78:6 (Pym 17, 1307). -/
def v0_5 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Nun, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Mim, .Ha, .Alif, .Dal, .Alif]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 17 ∧ verseTotal .Arabic v0_5 = 1307 := ⟨rfl, rfl⟩

/-- 78:7 (Pym 13, 486). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Alif, .Waw, .Ta, .Alif, .Dal, .Alif]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 13 ∧ verseTotal .Arabic v0_6 = 486 := ⟨rfl, rfl⟩

/-- 78:8 (Pym 14, 866). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Kha, .Lam, .Qaf, .Nun, .Alif, .Kaf, .Mim],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Alif]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 14 ∧ verseTotal .Arabic v0_7 = 866 := ⟨rfl, rfl⟩

/-- 78:9 (Pym 16, 780). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Nun, .Waw, .Mim, .Kaf, .Mim],
    [.Seen, .Ba, .Alif, .Ta, .Alif]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 16 ∧ verseTotal .Arabic v0_8 = 780 := ⟨rfl, rfl⟩

/-- 78:10 (Pym 16, 355). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Lam, .Ba, .Alif, .Seen, .Alif]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 16 ∧ verseTotal .Arabic v0_9 = 355 := ⟨rfl, rfl⟩

/-- 78:11 (Pym 17, 859). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Mim, .Ain, .Alif, .Shin, .Alif]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 17 ∧ verseTotal .Arabic v0_10 = 859 := ⟨rfl, rfl⟩

/-- 78:12 (Pym 20, 808). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Ba, .Nun, .Ya, .Nun, .Alif],
    [.Fa, .Waw, .Qaf, .Kaf, .Mim],
    [.Seen, .Ba, .Ain, .Alif],
    [.Shin, .Dal, .Alif, .Dal, .Alif]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 20 ∧ verseTotal .Arabic v0_11 = 808 := ⟨rfl, rfl⟩

/-- 78:13 (Pym 16, 441). -/
def v0_12 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Seen, .Ra, .Alif, .Jim, .Alif],
    [.Waw, .Ha, .Alif, .Jim, .Alif]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 16 ∧ verseTotal .Arabic v0_12 = 441 := ⟨rfl, rfl⟩

/-- 78:14 (Pym 25, 1617). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ain, .Sad, .Ra, .Alif, .Ta],
    [.Mim, .Alif, .Alif],
    [.Tha, .Jim, .Alif, .Jim, .Alif]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 25 ∧ verseTotal .Arabic v0_13 = 1617 := ⟨rfl, rfl⟩

/-- 78:15 (Pym 16, 1361). -/
def v0_14 : VerseOf .Arabic := [
    [.Lam, .Nun, .Kha, .Ra, .Jim],
    [.Ba, .Ha],
    [.Hha, .Ba, .Alif],
    [.Waw, .Nun, .Ba, .Alif, .Ta, .Alif]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 16 ∧ verseTotal .Arabic v0_14 = 1361 := ⟨rfl, rfl⟩

/-- 78:16 (Pym 11, 653). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Jim, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Fa, .Alif, .Fa, .Alif]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 11 ∧ verseTotal .Arabic v0_15 = 653 := ⟨rfl, rfl⟩

/-- 78:17 (Pym 19, 961). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Sad, .Lam],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Ya, .Qaf, .Alif, .Ta, .Alif]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 19 ∧ verseTotal .Arabic v0_16 = 961 := ⟨rfl, rfl⟩

/-- 78:18 (Pym 26, 2242). -/
def v0_17 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Nun, .Fa, .Kha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Sad, .Waw, .Ra],
    [.Fa, .Ta, .Alif, .Ta, .Waw, .Nun],
    [.Alif, .Fa, .Waw, .Alif, .Jim, .Alif]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 26 ∧ verseTotal .Arabic v0_17 = 2242 := ⟨rfl, rfl⟩

/-- 78:19 (Pym 22, 1591). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Fa, .Ta, .Hha, .Ta],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Fa, .Kaf, .Alif, .Nun, .Ta],
    [.Alif, .Ba, .Waw, .Alif, .Ba, .Alif]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 22 ∧ verseTotal .Arabic v0_18 = 1591 := ⟨rfl, rfl⟩

/-- 78:20 (Pym 21, 1558). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Seen, .Ya, .Ra, .Ta],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Lam],
    [.Fa, .Kaf, .Alif, .Nun, .Ta],
    [.Seen, .Ra, .Alif, .Ba, .Alif]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 21 ∧ verseTotal .Arabic v0_19 = 1558 := ⟨rfl, rfl⟩

/-- 78:21 (Pym 16, 956). -/
def v0_20 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Jim, .Ha, .Nun, .Mim],
    [.Kaf, .Alif, .Nun, .Ta],
    [.Mim, .Ra, .Sad, .Alif, .Dal, .Alif]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 16 ∧ verseTotal .Arabic v0_20 = 956 := ⟨rfl, rfl⟩

/-- 78:22 (Pym 11, 1174). -/
def v0_21 : VerseOf .Arabic := [
    [.Lam, .Lam, .Tta, .Alif, .Ghain, .Ya, .Nun],
    [.Mim, .Alif, .Ba, .Alif]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 11 ∧ verseTotal .Arabic v0_21 = 1174 := ⟨rfl, rfl⟩

/-- 78:23 (Pym 16, 802). -/
def v0_22 : VerseOf .Arabic := [
    [.Lam, .Alif, .Ba, .Tha, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Hha, .Qaf, .Alif, .Ba, .Alif]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 16 ∧ verseTotal .Arabic v0_22 = 802 := ⟨rfl, rfl⟩

/-- 78:24 (Pym 24, 1747). -/
def v0_23 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Dhal, .Waw, .Qaf, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ba, .Ra, .Dal, .Alif],
    [.Waw, .Lam, .Alif],
    [.Shin, .Ra, .Alif, .Ba, .Alif]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 24 ∧ verseTotal .Arabic v0_23 = 1747 := ⟨rfl, rfl⟩

/-- 78:25 (Pym 14, 1299). -/
def v0_24 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Hha, .Mim, .Ya, .Mim, .Alif],
    [.Waw, .Ghain, .Seen, .Alif, .Qaf, .Alif]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 14 ∧ verseTotal .Arabic v0_24 = 1299 := ⟨rfl, rfl⟩

/-- 78:26 (Pym 9, 200). -/
def v0_25 : VerseOf .Arabic := [
    [.Jim, .Zay, .Alif, .Alif],
    [.Waw, .Fa, .Alif, .Qaf, .Alif]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 9 ∧ verseTotal .Arabic v0_25 = 200 := ⟨rfl, rfl⟩

/-- 78:27 (Pym 21, 546). -/
def v0_26 : VerseOf .Arabic := [
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Hha, .Seen, .Alif, .Ba, .Alif]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 21 ∧ verseTotal .Arabic v0_26 = 546 := ⟨rfl, rfl⟩

/-- 78:28 (Pym 18, 1924). -/
def v0_27 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Kaf, .Dhal, .Alif, .Ba, .Alif]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 18 ∧ verseTotal .Arabic v0_27 = 1924 := ⟨rfl, rfl⟩

/-- 78:29 (Pym 18, 956). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Alif, .Hha, .Sad, .Ya, .Nun, .Alif, .Ha],
    [.Kaf, .Ta, .Alif, .Ba, .Alif]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 18 ∧ verseTotal .Arabic v0_28 = 956 := ⟨rfl, rfl⟩

/-- 78:30 (Pym 23, 1990). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Fa, .Lam, .Nun],
    [.Nun, .Zay, .Ya, .Dal, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ain, .Dhal, .Alif, .Ba, .Alif]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 23 ∧ verseTotal .Arabic v0_29 = 1990 := ⟨rfl, rfl⟩

/-- 78:31 (Pym 14, 840). -/
def v0_30 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun],
    [.Mim, .Fa, .Alif, .Zay, .Alif]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 14 ∧ verseTotal .Arabic v0_30 = 840 := ⟨rfl, rfl⟩

/-- 78:32 (Pym 12, 254). -/
def v0_31 : VerseOf .Arabic := [
    [.Hha, .Dal, .Alif, .Ya, .Qaf],
    [.Waw, .Alif, .Ain, .Nun, .Alif, .Ba, .Alif]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 12 ∧ verseTotal .Arabic v0_31 = 254 := ⟨rfl, rfl⟩

/-- 78:33 (Pym 12, 710). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Waw, .Alif, .Ain, .Ba],
    [.Alif, .Ta, .Ra, .Alif, .Ba, .Alif]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 12 ∧ verseTotal .Arabic v0_32 = 710 := ⟨rfl, rfl⟩

/-- 78:34 (Pym 10, 199). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Alif, .Seen, .Alif],
    [.Dal, .Ha, .Alif, .Qaf, .Alif]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 10 ∧ verseTotal .Arabic v0_33 = 199 := ⟨rfl, rfl⟩

/-- 78:35 (Pym 24, 2161). -/
def v0_34 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Lam, .Ghain, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Kaf, .Dhal, .Alif, .Ba, .Alif]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 24 ∧ verseTotal .Arabic v0_34 = 2161 := ⟨rfl, rfl⟩

/-- 78:36 (Pym 18, 477). -/
def v0_35 : VerseOf .Arabic := [
    [.Jim, .Zay, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Ain, .Tta, .Alif, .Alif],
    [.Hha, .Seen, .Alif, .Ba, .Alif]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 18 ∧ verseTotal .Arabic v0_35 = 477 := ⟨rfl, rfl⟩

/-- 78:37 (Pym 47, 3158). -/
def v0_36 : VerseOf .Arabic := [
    [.Ra, .Ba],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Lam, .Alif],
    [.Ya, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Mim, .Nun, .Ha],
    [.Kha, .Tta, .Alif, .Ba, .Alif]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 47 ∧ verseTotal .Arabic v0_36 = 3158 := ⟨rfl, rfl⟩

/-- 78:38 (Pym 58, 2832). -/
def v0_37 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Ra, .Waw, .Hha],
    [.Waw, .Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Sad, .Fa, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ta, .Kaf, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Dhal, .Nun],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Sad, .Waw, .Alif, .Ba, .Alif]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 58 ∧ verseTotal .Arabic v0_37 = 2832 := ⟨rfl, rfl⟩

/-- 78:39 (Pym 32, 3441). -/
def v0_38 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Fa, .Mim, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Ta, .Kha, .Dhal],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ha],
    [.Mim, .Alif, .Ba, .Alif]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 32 ∧ verseTotal .Arabic v0_38 = 3441 := ⟨rfl, rfl⟩

/-- 78:40 (Pym 69, 6363). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Nun, .Alif],
    [.Alif, .Nun, .Dhal, .Ra, .Nun, .Alif, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Qaf, .Ra, .Ya, .Ba, .Alif],
    [.Ya, .Waw, .Mim],
    [.Ya, .Nun, .Zah, .Ra],
    [.Alif, .Lam, .Mim, .Ra, .Alif],
    [.Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Ya, .Dal, .Alif, .Ha],
    [.Waw, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta, .Nun, .Ya],
    [.Kaf, .Nun, .Ta],
    [.Ta, .Ra, .Alif, .Ba, .Alif]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 69 ∧ verseTotal .Arabic v0_39 = 6363 := ⟨rfl, rfl⟩
