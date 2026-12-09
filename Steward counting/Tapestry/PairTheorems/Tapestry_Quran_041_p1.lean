/-!
# The Tapestry — Quran 041, part 1 of 1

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


/-- 41:1 (Pym 21, 834). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Hha, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 21 ∧ verseTotal .Arabic v0_0 = 834 := ⟨rfl, rfl⟩

/-- 41:2 (Pym 19, 1205). -/
def v0_1 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 19 ∧ verseTotal .Arabic v0_1 = 1205 := ⟨rfl, rfl⟩

/-- 41:3 (Pym 33, 2457). -/
def v0_2 : VerseOf .Arabic := [
    [.Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Sad, .Lam, .Ta],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Ain, .Ra, .Ba, .Ya, .Alif],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 33 ∧ verseTotal .Arabic v0_2 = 2457 := ⟨rfl, rfl⟩

/-- 41:4 (Pym 33, 3789). -/
def v0_3 : VerseOf .Arabic := [
    [.Ba, .Shin, .Ya, .Ra, .Alif],
    [.Waw, .Nun, .Dhal, .Ya, .Ra, .Alif],
    [.Fa, .Alif, .Ain, .Ra, .Dad],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 33 ∧ verseTotal .Arabic v0_3 = 3789 := ⟨rfl, rfl⟩

/-- 41:5 (Pym 75, 3193). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Qaf, .Lam, .Waw, .Ba, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Kaf, .Nun, .Ha],
    [.Mim, .Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Waw, .Fa, .Ya],
    [.Alif, .Dhal, .Alif, .Nun, .Nun, .Alif],
    [.Waw, .Qaf, .Ra],
    [.Waw, .Mim, .Nun],
    [.Ba, .Ya, .Nun, .Nun, .Alif],
    [.Waw, .Ba, .Ya, .Nun, .Kaf],
    [.Hha, .Jim, .Alif, .Ba],
    [.Fa, .Alif, .Ain, .Mim, .Lam],
    [.Alif, .Nun, .Nun, .Alif],
    [.Ain, .Alif, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 75 ∧ verseTotal .Arabic v0_4 = 3193 := ⟨rfl, rfl⟩

/-- 41:6 (Pym 74, 4958). -/
def v0_5 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Shin, .Ra],
    [.Mim, .Tha, .Lam, .Kaf, .Mim],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Ha, .Kaf, .Mim],
    [.Alif, .Lam, .Ha],
    [.Waw, .Alif, .Hha, .Dal],
    [.Fa, .Alif, .Seen, .Ta, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra, .Waw, .Ha],
    [.Waw, .Waw, .Ya, .Lam],
    [.Lam, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 74 ∧ verseTotal .Arabic v0_5 = 4958 := ⟨rfl, rfl⟩

/-- 41:7 (Pym 36, 2650). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Ta, .Waw, .Nun],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ba, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 36 ∧ verseTotal .Arabic v0_6 = 2650 := ⟨rfl, rfl⟩

/-- 41:8 (Pym 40, 3329). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 40 ∧ verseTotal .Arabic v0_7 = 3329 := ⟨rfl, rfl⟩

/-- 41:9 (Pym 62, 5593). -/
def v0_8 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ya, .Nun, .Kaf, .Mim],
    [.Lam, .Ta, .Kaf, .Fa, .Ra, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya],
    [.Ya, .Waw, .Mim, .Ya, .Nun],
    [.Waw, .Ta, .Jim, .Ain, .Lam, .Waw, .Nun],
    [.Lam, .Ha],
    [.Alif, .Nun, .Dal, .Alif, .Dal, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 62 ∧ verseTotal .Arabic v0_8 = 5593 := ⟨rfl, rfl⟩

/-- 41:10 (Pym 67, 2718). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ra, .Waw, .Alif, .Seen, .Ya],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha, .Alif],
    [.Waw, .Ba, .Alif, .Ra, .Kaf],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Qaf, .Dal, .Ra],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Qaf, .Waw, .Alif, .Ta, .Ha, .Alif],
    [.Fa, .Ya],
    [.Alif, .Ra, .Ba, .Ain, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Seen, .Waw, .Alif, .Alif],
    [.Lam, .Lam, .Seen, .Alif, .Ya, .Lam, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 67 ∧ verseTotal .Arabic v0_9 = 2718 := ⟨rfl, rfl⟩

/-- 41:11 (Pym 67, 5066). -/
def v0_10 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Ha, .Ya],
    [.Dal, .Kha, .Alif, .Nun],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Lam, .Ha, .Alif],
    [.Waw, .Lam, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Ya, .Ta, .Ya, .Alif],
    [.Tta, .Waw, .Ain, .Alif],
    [.Alif, .Waw],
    [.Kaf, .Ra, .Ha, .Alif],
    [.Qaf, .Alif, .Lam, .Ta, .Alif],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Tta, .Alif, .Ya, .Ain, .Ya, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 67 ∧ verseTotal .Arabic v0_10 = 5066 := ⟨rfl, rfl⟩

/-- 41:12 (Pym 89, 5623). -/
def v0_11 : VerseOf .Arabic := [
    [.Fa, .Qaf, .Dad, .Alif, .Ha, .Nun],
    [.Seen, .Ba, .Ain],
    [.Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Fa, .Ya],
    [.Ya, .Waw, .Mim, .Ya, .Nun],
    [.Waw, .Alif, .Waw, .Hha, .Ya],
    [.Fa, .Ya],
    [.Kaf, .Lam],
    [.Seen, .Mim, .Alif, .Alif],
    [.Alif, .Mim, .Ra, .Ha, .Alif],
    [.Waw, .Zay, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Ba, .Mim, .Sad, .Alif, .Ba, .Ya, .Hha],
    [.Waw, .Hha, .Fa, .Zah, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ta, .Qaf, .Dal, .Ya, .Ra],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 89 ∧ verseTotal .Arabic v0_11 = 5623 := ⟨rfl, rfl⟩

/-- 41:13 (Pym 40, 4563). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Alif, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Fa, .Qaf, .Lam],
    [.Alif, .Nun, .Dhal, .Ra, .Ta, .Kaf, .Mim],
    [.Sad, .Alif, .Ain, .Qaf, .Ha],
    [.Mim, .Tha, .Lam],
    [.Sad, .Alif, .Ain, .Qaf, .Ha],
    [.Ain, .Alif, .Dal],
    [.Waw, .Tha, .Mim, .Waw, .Dal]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 40 ∧ verseTotal .Arabic v0_12 = 4563 := ⟨rfl, rfl⟩

/-- 41:14 (Pym 94, 5381). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Jim, .Alif, .Alif, .Ta, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw],
    [.Shin, .Alif, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Alif, .Nun, .Zay, .Lam],
    [.Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Fa, .Alif, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Ta, .Mim],
    [.Ba, .Ha],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 94 ∧ verseTotal .Arabic v0_13 = 5381 := ⟨rfl, rfl⟩

/-- 41:15 (Pym 102, 7300). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Ain, .Alif, .Dal],
    [.Fa, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun, .Alif],
    [.Qaf, .Waw, .Ha],
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Ha, .Mim],
    [.Ha, .Waw],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Ha],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ya, .Jim, .Hha, .Dal, .Waw, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 102 ∧ verseTotal .Arabic v0_14 = 7300 := ⟨rfl, rfl⟩

/-- 41:16 (Pym 89, 7387). -/
def v0_15 : VerseOf .Arabic := [
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ra, .Ya, .Hha, .Alif],
    [.Sad, .Ra, .Sad, .Ra, .Alif],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Mim],
    [.Nun, .Hha, .Seen, .Alif, .Ta],
    [.Lam, .Nun, .Dhal, .Ya, .Qaf, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Kha, .Zay, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Alif, .Kha, .Zay, .Ya],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 89 ∧ verseTotal .Arabic v0_15 = 7387 := ⟨rfl, rfl⟩

/-- 41:17 (Pym 74, 4919). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Tha, .Mim, .Waw, .Dal],
    [.Fa, .Ha, .Dal, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Ta, .Hha, .Ba, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Mim, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Fa, .Alif, .Kha, .Dhal, .Ta, .Ha, .Mim],
    [.Sad, .Alif, .Ain, .Qaf, .Ha],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ha, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Kaf, .Seen, .Ba, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 74 ∧ verseTotal .Arabic v0_16 = 4919 := ⟨rfl, rfl⟩

/-- 41:18 (Pym 27, 1659). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Nun, .Jim, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ta, .Qaf, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 27 ∧ verseTotal .Arabic v0_17 = 1659 := ⟨rfl, rfl⟩

/-- 41:19 (Pym 34, 1320). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Hha, .Shin, .Ra],
    [.Alif, .Ain, .Dal, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Fa, .Ha, .Mim],
    [.Ya, .Waw, .Zay, .Ain, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 34 ∧ verseTotal .Arabic v0_18 = 1320 := ⟨rfl, rfl⟩

/-- 41:20 (Pym 56, 2623). -/
def v0_19 : VerseOf .Arabic := [
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Mim, .Alif],
    [.Jim, .Alif, .Alif, .Waw, .Ha, .Alif],
    [.Shin, .Ha, .Dal],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Seen, .Mim, .Ain, .Ha, .Mim],
    [.Waw, .Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Jim, .Lam, .Waw, .Dal, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 56 ∧ verseTotal .Arabic v0_19 = 2623 := ⟨rfl, rfl⟩

/-- 41:21 (Pym 78, 4789). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Jim, .Lam, .Waw, .Dal, .Ha, .Mim],
    [.Lam, .Mim],
    [.Shin, .Ha, .Dal, .Ta, .Mim],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Tta, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Nun, .Tta, .Qaf],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Waw, .Ha, .Waw],
    [.Kha, .Lam, .Qaf, .Kaf, .Mim],
    [.Alif, .Waw, .Lam],
    [.Mim, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 78 ∧ verseTotal .Arabic v0_20 = 4789 := ⟨rfl, rfl⟩

/-- 41:22 (Pym 84, 6626). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Seen, .Ta, .Ta, .Ra, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Shin, .Ha, .Dal],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Seen, .Mim, .Ain, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Jim, .Lam, .Waw, .Dal, .Kaf, .Mim],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Zah, .Nun, .Nun, .Ta, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Kaf, .Tha, .Ya, .Ra, .Alif],
    [.Mim, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 84 ∧ verseTotal .Arabic v0_21 = 6626 := ⟨rfl, rfl⟩

/-- 41:23 (Pym 46, 6180). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Dhal, .Lam, .Kaf, .Mim],
    [.Zah, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Zah, .Nun, .Nun, .Ta, .Mim],
    [.Ba, .Ra, .Ba, .Kaf, .Mim],
    [.Alif, .Ra, .Dal, .Alif, .Kaf, .Mim],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Ta, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 46 ∧ verseTotal .Arabic v0_22 = 6180 := ⟨rfl, rfl⟩

/-- 41:24 (Pym 48, 3298). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Ya, .Sad, .Ba, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Lam, .Nun, .Alif, .Ra],
    [.Mim, .Tha, .Waw, .Ya],
    [.Lam, .Ha, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ya, .Seen, .Ta, .Ain, .Ta, .Ba, .Waw, .Alif],
    [.Fa, .Mim, .Alif],
    [.Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ain, .Ta, .Ba, .Ya, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 48 ∧ verseTotal .Arabic v0_23 = 3298 := ⟨rfl, rfl⟩

/-- 41:25 (Pym 99, 6023). -/
def v0_24 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ya, .Dad, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Qaf, .Ra, .Nun, .Alif, .Alif],
    [.Fa, .Zay, .Ya, .Nun, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kha, .Lam, .Fa, .Ha, .Mim],
    [.Waw, .Hha, .Qaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Fa, .Ya],
    [.Alif, .Mim, .Mim],
    [.Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Seen],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Kha, .Alif, .Seen, .Ra, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 99 ∧ verseTotal .Arabic v0_24 = 6023 := ⟨rfl, rfl⟩

/-- 41:26 (Pym 52, 5778). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Seen, .Mim, .Ain, .Waw, .Alif],
    [.Lam, .Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Waw, .Alif, .Lam, .Ghain, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ghain, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 52 ∧ verseTotal .Arabic v0_25 = 5778 := ⟨rfl, rfl⟩

/-- 41:27 (Pym 55, 4505). -/
def v0_26 : VerseOf .Arabic := [
    [.Fa, .Lam, .Nun, .Dhal, .Ya, .Qaf, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ain, .Dhal, .Alif, .Ba, .Alif],
    [.Shin, .Dal, .Ya, .Dal, .Alif],
    [.Waw, .Lam, .Nun, .Jim, .Zay, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 55 ∧ verseTotal .Arabic v0_26 = 4505 := ⟨rfl, rfl⟩

/-- 41:28 (Pym 61, 2907). -/
def v0_27 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Ain, .Dal, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Dal, .Alif, .Ra],
    [.Alif, .Lam, .Kha, .Lam, .Dal],
    [.Jim, .Zay, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ya, .Jim, .Hha, .Dal, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 61 ∧ verseTotal .Arabic v0_27 = 2907 := ⟨rfl, rfl⟩

/-- 41:29 (Pym 79, 5439). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ra, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Dad, .Lam, .Alif, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Waw, .Alif, .Lam, .Alif, .Nun, .Seen],
    [.Nun, .Jim, .Ain, .Lam, .Ha, .Mim, .Alif],
    [.Ta, .Hha, .Ta],
    [.Alif, .Qaf, .Dal, .Alif, .Mim, .Nun, .Alif],
    [.Lam, .Ya, .Kaf, .Waw, .Nun, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Seen, .Fa, .Lam, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 79 ∧ verseTotal .Arabic v0_28 = 5439 := ⟨rfl, rfl⟩

/-- 41:30 (Pym 93, 7350). -/
def v0_29 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Ta, .Ta, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Lam, .Alif, .Ya, .Kaf, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ta, .Kha, .Alif, .Fa, .Waw, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun, .Waw, .Alif],
    [.Waw, .Alif, .Ba, .Shin, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Lam, .Ta, .Ya],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 93 ∧ verseTotal .Arabic v0_29 = 7350 := ⟨rfl, rfl⟩

/-- 41:31 (Pym 70, 3758). -/
def v0_30 : VerseOf .Arabic := [
    [.Nun, .Hha, .Nun],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Waw, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Alif],
    [.Ta, .Shin, .Ta, .Ha, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 70 ∧ verseTotal .Arabic v0_30 = 3758 := ⟨rfl, rfl⟩

/-- 41:32 (Pym 14, 1722). -/
def v0_31 : VerseOf .Arabic := [
    [.Nun, .Zay, .Lam, .Alif],
    [.Mim, .Nun],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 14 ∧ verseTotal .Arabic v0_31 = 1722 := ⟨rfl, rfl⟩

/-- 41:33 (Pym 51, 1539). -/
def v0_32 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Hha, .Seen, .Nun],
    [.Qaf, .Waw, .Lam, .Alif],
    [.Mim, .Mim, .Nun],
    [.Dal, .Ain, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 51 ∧ verseTotal .Arabic v0_32 = 1539 := ⟨rfl, rfl⟩

/-- 41:34 (Pym 71, 3936). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Waw, .Lam, .Alif],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Alif, .Dal, .Fa, .Ain],
    [.Ba, .Alif, .Lam, .Ta, .Ya],
    [.Ha, .Ya],
    [.Alif, .Hha, .Seen, .Nun],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ba, .Ya, .Nun, .Kaf],
    [.Waw, .Ba, .Ya, .Nun, .Ha],
    [.Ain, .Dal, .Alif, .Waw, .Ha],
    [.Kaf, .Alif, .Nun, .Ha],
    [.Waw, .Lam, .Ya],
    [.Hha, .Mim, .Ya, .Mim]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 71 ∧ verseTotal .Arabic v0_33 = 3936 := ⟨rfl, rfl⟩

/-- 41:35 (Pym 42, 4176). -/
def v0_34 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Ya, .Lam, .Qaf, .Alif, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Lam, .Qaf, .Alif, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Dhal, .Waw],
    [.Hha, .Zah],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 42 ∧ verseTotal .Arabic v0_34 = 4176 := ⟨rfl, rfl⟩

/-- 41:36 (Pym 50, 4571). -/
def v0_35 : VerseOf .Arabic := [
    [.Waw, .Alif, .Mim, .Alif],
    [.Ya, .Nun, .Zay, .Ghain, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Nun, .Zay, .Ghain],
    [.Fa, .Alif, .Seen, .Ta, .Ain, .Dhal],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Seen, .Mim, .Ya, .Ain],
    [.Alif, .Lam, .Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 50 ∧ verseTotal .Arabic v0_35 = 4571 := ⟨rfl, rfl⟩

/-- 41:37 (Pym 88, 5905). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Alif, .Lam, .Qaf, .Mim, .Ra],
    [.Lam, .Alif],
    [.Ta, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Lam, .Shin, .Mim, .Seen],
    [.Waw, .Lam, .Alif],
    [.Lam, .Lam, .Qaf, .Mim, .Ra],
    [.Waw, .Alif, .Seen, .Jim, .Dal, .Waw, .Alif],
    [.Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf, .Ha, .Nun],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Alif, .Ya, .Alif, .Ha],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 88 ∧ verseTotal .Arabic v0_36 = 5905 := ⟨rfl, rfl⟩

/-- 41:38 (Pym 55, 2854). -/
def v0_37 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Alif],
    [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Kaf],
    [.Ya, .Seen, .Ba, .Hha, .Waw, .Nun],
    [.Lam, .Ha],
    [.Ba, .Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Seen, .Alif, .Mim, .Waw, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 55 ∧ verseTotal .Arabic v0_37 = 2854 := ⟨rfl, rfl⟩

/-- 41:39 (Pym 91, 7977). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Nun, .Kaf],
    [.Ta, .Ra, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kha, .Alif, .Shin, .Ain, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Alif, .Alif],
    [.Alif, .Ha, .Ta, .Zay, .Ta],
    [.Waw, .Ra, .Ba, .Ta],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Hha, .Ya, .Alif, .Ha, .Alif],
    [.Lam, .Mim, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 91 ∧ verseTotal .Arabic v0_38 = 7977 := ⟨rfl, rfl⟩

/-- 41:40 (Pym 101, 6767). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Lam, .Hha, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ya, .Kha, .Fa, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Alif, .Fa, .Mim, .Nun],
    [.Ya, .Lam, .Qaf, .Ya],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Kha, .Ya, .Ra],
    [.Alif, .Mim],
    [.Mim, .Nun],
    [.Ya, .Alif, .Ta, .Ya],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Alif, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Shin, .Ya, .Ta, .Mim],
    [.Alif, .Nun, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 101 ∧ verseTotal .Arabic v0_39 = 6767 := ⟨rfl, rfl⟩

/-- 41:41 (Pym 39, 2832). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Dhal, .Kaf, .Ra],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ha],
    [.Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 39 ∧ verseTotal .Arabic v0_40 = 2832 := ⟨rfl, rfl⟩

/-- 41:42 (Pym 46, 2280). -/
def v0_41 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Alif, .Ta, .Ya, .Ha],
    [.Alif, .Lam, .Ba, .Alif, .Tta, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Lam, .Alif],
    [.Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha],
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Mim, .Nun],
    [.Hha, .Kaf, .Ya, .Mim],
    [.Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 46 ∧ verseTotal .Arabic v0_41 = 2280 := ⟨rfl, rfl⟩

/-- 41:43 (Pym 53, 4441). -/
def v0_42 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Ya, .Qaf, .Alif, .Lam],
    [.Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Qaf, .Dal],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Lam, .Ra, .Seen, .Lam],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Dhal, .Waw],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Dhal, .Waw],
    [.Ain, .Qaf, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 53 ∧ verseTotal .Arabic v0_42 = 4441 := ⟨rfl, rfl⟩

/-- 41:44 (Pym 129, 6759). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw],
    [.Jim, .Ain, .Lam, .Nun, .Alif, .Ha],
    [.Qaf, .Ra, .Alif, .Nun, .Alif],
    [.Alif, .Ain, .Jim, .Mim, .Ya, .Alif],
    [.Lam, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Fa, .Sad, .Lam, .Ta],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Alif, .Alif, .Ain, .Jim, .Mim, .Ya],
    [.Waw, .Ain, .Ra, .Ba, .Ya],
    [.Qaf, .Lam],
    [.Ha, .Waw],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ha, .Dal, .Ya],
    [.Waw, .Shin, .Fa, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Dhal, .Alif, .Nun, .Ha, .Mim],
    [.Waw, .Qaf, .Ra],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Ain, .Mim, .Ya],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Nun, .Alif, .Dal, .Waw, .Nun],
    [.Mim, .Nun],
    [.Mim, .Kaf, .Alif, .Nun],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 129 ∧ verseTotal .Arabic v0_43 = 6759 := ⟨rfl, rfl⟩

/-- 41:45 (Pym 72, 5436). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Alif, .Kha, .Ta, .Lam, .Fa],
    [.Fa, .Ya, .Ha],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Kaf, .Lam, .Mim, .Ha],
    [.Seen, .Ba, .Qaf, .Ta],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Qaf, .Dad, .Ya],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Fa, .Ya],
    [.Shin, .Kaf],
    [.Mim, .Nun, .Ha],
    [.Mim, .Ra, .Ya, .Ba]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 72 ∧ verseTotal .Arabic v0_44 = 5436 := ⟨rfl, rfl⟩

/-- 41:46 (Pym 46, 2408). -/
def v0_45 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Lam, .Nun, .Fa, .Seen, .Ha],
    [.Waw, .Mim, .Nun],
    [.Alif, .Seen, .Alif, .Alif],
    [.Fa, .Ain, .Lam, .Ya, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ra, .Ba, .Kaf],
    [.Ba, .Zah, .Lam, .Alif, .Mim],
    [.Lam, .Lam, .Ain, .Ba, .Ya, .Dal]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 46 ∧ verseTotal .Arabic v0_45 = 2408 := ⟨rfl, rfl⟩

/-- 41:47 (Pym 107, 8143). -/
def v0_46 : VerseOf .Arabic := [
    [.Alif, .Lam, .Ya, .Ha],
    [.Ya, .Ra, .Dal],
    [.Ain, .Lam, .Mim],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Waw, .Mim, .Alif],
    [.Ta, .Kha, .Ra, .Jim],
    [.Mim, .Nun],
    [.Tha, .Mim, .Ra, .Alif, .Ta],
    [.Mim, .Nun],
    [.Alif, .Kaf, .Mim, .Alif, .Mim, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ta, .Hha, .Mim, .Lam],
    [.Mim, .Nun],
    [.Alif, .Nun, .Tha, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Dad, .Ain],
    [.Alif, .Lam, .Alif],
    [.Ba, .Ain, .Lam, .Mim, .Ha],
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Nun, .Alif, .Dal, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Ya],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Dhal, .Nun, .Alif, .Kaf],
    [.Mim, .Alif],
    [.Mim, .Nun, .Alif],
    [.Mim, .Nun],
    [.Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 107 ∧ verseTotal .Arabic v0_46 = 8143 := ⟨rfl, rfl⟩

/-- 41:48 (Pym 40, 2799). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Dad, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Waw, .Zah, .Nun, .Waw, .Alif],
    [.Mim, .Alif],
    [.Lam, .Ha, .Mim],
    [.Mim, .Nun],
    [.Mim, .Hha, .Ya, .Sad]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 40 ∧ verseTotal .Arabic v0_47 = 2799 := ⟨rfl, rfl⟩

/-- 41:49 (Pym 43, 2366). -/
def v0_48 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Alif, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Mim, .Nun],
    [.Dal, .Ain, .Alif, .Alif],
    [.Alif, .Lam, .Kha, .Ya, .Ra],
    [.Waw, .Alif, .Nun],
    [.Mim, .Seen, .Ha],
    [.Alif, .Lam, .Shin, .Ra],
    [.Fa, .Ya, .Ya, .Waw, .Seen],
    [.Qaf, .Nun, .Waw, .Tta]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 43 ∧ verseTotal .Arabic v0_48 = 2366 := ⟨rfl, rfl⟩

/-- 41:50 (Pym 130, 12047). -/
def v0_49 : VerseOf .Arabic := [
    [.Waw, .Lam, .Ya, .Nun],
    [.Alif, .Dhal, .Qaf, .Nun, .Alif, .Ha],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dad, .Ra, .Alif, .Alif],
    [.Mim, .Seen, .Ta, .Ha],
    [.Lam, .Ya, .Qaf, .Waw, .Lam, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Lam, .Ya],
    [.Waw, .Mim, .Alif],
    [.Alif, .Zah, .Nun],
    [.Alif, .Lam, .Seen, .Alif, .Ain, .Ha],
    [.Qaf, .Alif, .Ya, .Mim, .Ha],
    [.Waw, .Lam, .Ya, .Nun],
    [.Ra, .Jim, .Ain, .Ta],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Ya],
    [.Alif, .Nun],
    [.Lam, .Ya],
    [.Ain, .Nun, .Dal, .Ha],
    [.Lam, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Fa, .Lam, .Nun, .Nun, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Lam, .Nun, .Dhal, .Ya, .Qaf, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ghain, .Lam, .Ya, .Zah]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 130 ∧ verseTotal .Arabic v0_49 = 12047 := ⟨rfl, rfl⟩

/-- 41:51 (Pym 56, 5710). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Alif, .Nun, .Ain, .Mim, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Ain, .Ra, .Dad],
    [.Waw, .Nun, .Alif, .Ya],
    [.Ba, .Jim, .Alif, .Nun, .Ba, .Ha],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Mim, .Seen, .Ha],
    [.Alif, .Lam, .Shin, .Ra],
    [.Fa, .Dhal, .Waw],
    [.Dal, .Ain, .Alif, .Alif],
    [.Ain, .Ra, .Ya, .Dad]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 56 ∧ verseTotal .Arabic v0_50 = 5710 := ⟨rfl, rfl⟩

/-- 41:52 (Pym 51, 4210). -/
def v0_51 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Kaf, .Fa, .Ra, .Ta, .Mim],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Alif, .Dad, .Lam],
    [.Mim, .Mim, .Nun],
    [.Ha, .Waw],
    [.Fa, .Ya],
    [.Shin, .Qaf, .Alif, .Qaf],
    [.Ba, .Ain, .Ya, .Dal]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 51 ∧ verseTotal .Arabic v0_51 = 4210 := ⟨rfl, rfl⟩

/-- 41:53 (Pym 73, 3880). -/
def v0_52 : VerseOf .Arabic := [
    [.Seen, .Nun, .Ra, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Fa, .Alif, .Qaf],
    [.Waw, .Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ta, .Ba, .Ya, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Fa],
    [.Ba, .Ra, .Ba, .Kaf],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Shin, .Ha, .Ya, .Dal]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 73 ∧ verseTotal .Arabic v0_52 = 3880 := ⟨rfl, rfl⟩

/-- 41:54 (Pym 39, 1460). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Mim, .Ra, .Ya, .Ha],
    [.Mim, .Nun],
    [.Lam, .Qaf, .Alif, .Alif],
    [.Ra, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Mim, .Hha, .Ya, .Tta]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 39 ∧ verseTotal .Arabic v0_53 = 1460 := ⟨rfl, rfl⟩
