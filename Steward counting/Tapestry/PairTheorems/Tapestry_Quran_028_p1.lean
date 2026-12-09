/-!
# The Tapestry — Quran 028, part 1 of 1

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


/-- 28:1 (Pym 22, 895). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Tta, .Seen, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 22 ∧ verseTotal .Arabic v0_0 = 895 := ⟨rfl, rfl⟩

/-- 28:2 (Pym 19, 1449). -/
def v0_1 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 19 ∧ verseTotal .Arabic v0_1 = 1449 := ⟨rfl, rfl⟩

/-- 28:3 (Pym 38, 1766). -/
def v0_2 : VerseOf .Arabic := [
    [.Nun, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Mim, .Nun],
    [.Nun, .Ba, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Qaf, .Waw, .Mim],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 38 ∧ verseTotal .Arabic v0_2 = 1766 := ⟨rfl, rfl⟩

/-- 28:4 (Pym 85, 5845). -/
def v0_3 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ain, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Jim, .Ain, .Lam],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Shin, .Ya, .Ain, .Alif],
    [.Ya, .Seen, .Ta, .Dad, .Ain, .Fa],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Ya, .Dhal, .Ba, .Hha],
    [.Alif, .Ba, .Nun, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Ya, .Seen, .Ta, .Hha, .Ya, .Ya],
    [.Nun, .Seen, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Nun, .Ha],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 85 ∧ verseTotal .Arabic v0_3 = 5845 := ⟨rfl, rfl⟩

/-- 28:5 (Pym 59, 5164). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Nun, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Nun, .Mim, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Seen, .Ta, .Dad, .Ain, .Fa, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Nun, .Jim, .Ain, .Lam, .Ha, .Mim],
    [.Alif, .Ya, .Mim, .Ha],
    [.Waw, .Nun, .Jim, .Ain, .Lam, .Ha, .Mim],
    [.Alif, .Lam, .Waw, .Alif, .Ra, .Tha, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 59 ∧ verseTotal .Arabic v0_4 = 5164 := ⟨rfl, rfl⟩

/-- 28:6 (Pym 55, 3481). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Nun, .Mim, .Kaf, .Nun],
    [.Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Nun, .Ra, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Ha, .Alif, .Mim, .Alif, .Nun],
    [.Waw, .Jim, .Nun, .Waw, .Dal, .Ha, .Mim, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Hha, .Dhal, .Ra, .Waw, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 55 ∧ verseTotal .Arabic v0_5 = 3481 := ⟨rfl, rfl⟩

/-- 28:7 (Pym 92, 6392). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Waw, .Hha, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Ra, .Dad, .Ain, .Ya, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Kha, .Fa, .Ta],
    [.Ain, .Lam, .Ya, .Ha],
    [.Fa, .Alif, .Lam, .Qaf, .Ya, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ya, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Alif, .Fa, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun, .Ya],
    [.Alif, .Nun, .Alif],
    [.Ra, .Alif, .Dal, .Waw, .Ha],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Jim, .Alif, .Ain, .Lam, .Waw, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 92 ∧ verseTotal .Arabic v0_6 = 6392 := ⟨rfl, rfl⟩

/-- 28:8 (Pym 63, 2839). -/
def v0_7 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ta, .Qaf, .Tta, .Ha],
    [.Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Lam, .Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dal, .Waw, .Alif],
    [.Waw, .Hha, .Zay, .Nun, .Alif],
    [.Alif, .Nun],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Ha, .Alif, .Mim, .Alif, .Nun],
    [.Waw, .Jim, .Nun, .Waw, .Dal, .Ha, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Kha, .Alif, .Tta, .Ya, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 63 ∧ verseTotal .Arabic v0_7 = 2839 := ⟨rfl, rfl⟩

/-- 28:9 (Pym 67, 6456). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Mim, .Ra, .Alif, .Ta],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Qaf, .Ra, .Ta],
    [.Ain, .Ya, .Nun],
    [.Lam, .Ya],
    [.Waw, .Lam, .Kaf],
    [.Lam, .Alif],
    [.Ta, .Qaf, .Ta, .Lam, .Waw, .Ha],
    [.Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Nun, .Fa, .Ain, .Nun, .Alif],
    [.Alif, .Waw],
    [.Nun, .Ta, .Kha, .Dhal, .Ha],
    [.Waw, .Lam, .Dal, .Alif],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 67 ∧ verseTotal .Arabic v0_8 = 6456 := ⟨rfl, rfl⟩

/-- 28:10 (Pym 67, 4017). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Ba, .Hha],
    [.Fa, .Waw, .Alif, .Dal],
    [.Alif, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Fa, .Alif, .Ra, .Ghain, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Dal, .Ta],
    [.Lam, .Ta, .Ba, .Dal, .Ya],
    [.Ba, .Ha],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ra, .Ba, .Tta, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Lam, .Ba, .Ha, .Alif],
    [.Lam, .Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 67 ∧ verseTotal .Arabic v0_9 = 4017 := ⟨rfl, rfl⟩

/-- 28:11 (Pym 37, 3450). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Ta],
    [.Lam, .Alif, .Kha, .Ta, .Ha],
    [.Qaf, .Sad, .Ya, .Ha],
    [.Fa, .Ba, .Sad, .Ra, .Ta],
    [.Ba, .Ha],
    [.Ain, .Nun],
    [.Jim, .Nun, .Ba],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ain, .Ra, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 37 ∧ verseTotal .Arabic v0_10 = 3450 := ⟨rfl, rfl⟩

/-- 28:12 (Pym 64, 3665). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Hha, .Ra, .Mim, .Nun, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Mim, .Ra, .Alif, .Dad, .Ain],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Qaf, .Alif, .Lam, .Ta],
    [.Ha, .Lam],
    [.Alif, .Dal, .Lam, .Kaf, .Mim],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ha, .Lam],
    [.Ba, .Ya, .Ta],
    [.Ya, .Kaf, .Fa, .Lam, .Waw, .Nun, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Ha, .Mim],
    [.Lam, .Ha],
    [.Nun, .Alif, .Sad, .Hha, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 64 ∧ verseTotal .Arabic v0_11 = 3665 := ⟨rfl, rfl⟩

/-- 28:13 (Pym 65, 3789). -/
def v0_12 : VerseOf .Arabic := [
    [.Fa, .Ra, .Dal, .Dal, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Ya],
    [.Alif, .Mim, .Ha],
    [.Kaf, .Ya],
    [.Ta, .Qaf, .Ra],
    [.Ain, .Ya, .Nun, .Ha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ta, .Hha, .Zay, .Nun],
    [.Waw, .Lam, .Ta, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 65 ∧ verseTotal .Arabic v0_12 = 3789 := ⟨rfl, rfl⟩

/-- 28:14 (Pym 49, 3680). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Ba, .Lam, .Ghain],
    [.Alif, .Shin, .Dal, .Ha],
    [.Waw, .Alif, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Hha, .Kaf, .Mim, .Alif],
    [.Waw, .Ain, .Lam, .Mim, .Alif],
    [.Waw, .Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 49 ∧ verseTotal .Arabic v0_13 = 3680 := ⟨rfl, rfl⟩

/-- 28:15 (Pym 148, 14750). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Dal, .Kha, .Lam],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Hha, .Ya, .Nun],
    [.Ghain, .Fa, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Fa, .Waw, .Jim, .Dal],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ra, .Jim, .Lam, .Ya, .Nun],
    [.Ya, .Qaf, .Ta, .Ta, .Lam, .Alif, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Nun],
    [.Shin, .Ya, .Ain, .Ta, .Ha],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Mim, .Nun],
    [.Ain, .Dal, .Waw, .Ha],
    [.Fa, .Alif, .Seen, .Ta, .Ghain, .Alif, .Tha, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Mim, .Nun],
    [.Shin, .Ya, .Ain, .Ta, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Mim, .Nun],
    [.Ain, .Dal, .Waw, .Ha],
    [.Fa, .Waw, .Kaf, .Zay, .Ha],
    [.Mim, .Waw, .Seen, .Ya],
    [.Fa, .Qaf, .Dad, .Ya],
    [.Ain, .Lam, .Ya, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Mim, .Nun],
    [.Ain, .Mim, .Lam],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Nun, .Ha],
    [.Ain, .Dal, .Waw],
    [.Mim, .Dad, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 148 ∧ verseTotal .Arabic v0_14 = 14750 := ⟨rfl, rfl⟩

/-- 28:16 (Pym 46, 6433). -/
def v0_15 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Zah, .Lam, .Mim, .Ta],
    [.Nun, .Fa, .Seen, .Ya],
    [.Fa, .Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Ya],
    [.Fa, .Ghain, .Fa, .Ra],
    [.Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 46 ∧ verseTotal .Arabic v0_15 = 6433 := ⟨rfl, rfl⟩

/-- 28:17 (Pym 36, 2803). -/
def v0_16 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Ba, .Mim, .Alif],
    [.Alif, .Nun, .Ain, .Mim, .Ta],
    [.Ain, .Lam, .Ya],
    [.Fa, .Lam, .Nun],
    [.Alif, .Kaf, .Waw, .Nun],
    [.Zah, .Ha, .Ya, .Ra, .Alif],
    [.Lam, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 36 ∧ verseTotal .Arabic v0_16 = 2803 := ⟨rfl, rfl⟩

/-- 28:18 (Pym 72, 7144). -/
def v0_17 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Hha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Kha, .Alif, .Ya, .Fa, .Alif],
    [.Ya, .Ta, .Ra, .Qaf, .Ba],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Seen, .Ta, .Nun, .Sad, .Ra, .Ha],
    [.Ba, .Alif, .Lam, .Alif, .Mim, .Seen],
    [.Ya, .Seen, .Ta, .Sad, .Ra, .Kha, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun, .Kaf],
    [.Lam, .Ghain, .Waw, .Ya],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 72 ∧ verseTotal .Arabic v0_17 = 7144 := ⟨rfl, rfl⟩

/-- 28:19 (Pym 119, 9010). -/
def v0_18 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Nun],
    [.Alif, .Ra, .Alif, .Dal],
    [.Alif, .Nun],
    [.Ya, .Ba, .Tta, .Shin],
    [.Ba, .Alif, .Lam, .Dhal, .Ya],
    [.Ha, .Waw],
    [.Ain, .Dal, .Waw],
    [.Lam, .Ha, .Mim, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Ta, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ta, .Qaf, .Ta, .Lam, .Nun, .Ya],
    [.Kaf, .Mim, .Alif],
    [.Qaf, .Ta, .Lam, .Ta],
    [.Nun, .Fa, .Seen, .Alif],
    [.Ba, .Alif, .Lam, .Alif, .Mim, .Seen],
    [.Alif, .Nun],
    [.Ta, .Ra, .Ya, .Dal],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Jim, .Ba, .Alif, .Ra, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ta, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Sad, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 119 ∧ verseTotal .Arabic v0_18 = 9010 := ⟨rfl, rfl⟩

/-- 28:20 (Pym 76, 3886). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Jim, .Alif, .Alif],
    [.Ra, .Jim, .Lam],
    [.Mim, .Nun],
    [.Alif, .Qaf, .Sad, .Ya],
    [.Alif, .Lam, .Mim, .Dal, .Ya, .Nun, .Ha],
    [.Ya, .Seen, .Ain, .Ya],
    [.Qaf, .Alif, .Lam],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Ya, .Alif, .Ta, .Mim, .Ra, .Waw, .Nun],
    [.Ba, .Kaf],
    [.Lam, .Ya, .Qaf, .Ta, .Lam, .Waw, .Kaf],
    [.Fa, .Alif, .Kha, .Ra, .Jim],
    [.Alif, .Nun, .Ya],
    [.Lam, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Sad, .Hha, .Ya, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 76 ∧ verseTotal .Arabic v0_19 = 3886 := ⟨rfl, rfl⟩

/-- 28:21 (Pym 42, 4158). -/
def v0_20 : VerseOf .Arabic := [
    [.Fa, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Kha, .Alif, .Ya, .Fa, .Alif],
    [.Ya, .Ta, .Ra, .Qaf, .Ba],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Nun, .Jim, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 42 ∧ verseTotal .Arabic v0_20 = 4158 := ⟨rfl, rfl⟩

/-- 28:22 (Pym 44, 1951). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Ta, .Waw, .Jim, .Ha],
    [.Ta, .Lam, .Qaf, .Alif, .Alif],
    [.Mim, .Dal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Ain, .Seen, .Ya],
    [.Ra, .Ba, .Ya],
    [.Alif, .Nun],
    [.Ya, .Ha, .Dal, .Ya, .Nun, .Ya],
    [.Seen, .Waw, .Alif, .Alif],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 44 ∧ verseTotal .Arabic v0_21 = 1951 := ⟨rfl, rfl⟩

/-- 28:23 (Pym 108, 7002). -/
def v0_22 : VerseOf .Arabic := [
    [.Waw, .Lam, .Mim, .Alif],
    [.Waw, .Ra, .Dal],
    [.Mim, .Alif, .Alif],
    [.Mim, .Dal, .Ya, .Nun],
    [.Waw, .Jim, .Dal],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Mim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ya, .Seen, .Qaf, .Waw, .Nun],
    [.Waw, .Waw, .Jim, .Dal],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha, .Mim],
    [.Alif, .Mim, .Ra, .Alif, .Ta, .Ya, .Nun],
    [.Ta, .Dhal, .Waw, .Dal, .Alif, .Nun],
    [.Qaf, .Alif, .Lam],
    [.Mim, .Alif],
    [.Kha, .Tta, .Ba, .Kaf, .Mim, .Alif],
    [.Qaf, .Alif, .Lam, .Ta, .Alif],
    [.Lam, .Alif],
    [.Nun, .Seen, .Qaf, .Ya],
    [.Hha, .Ta, .Ya],
    [.Ya, .Sad, .Dal, .Ra],
    [.Alif, .Lam, .Ra, .Ain, .Alif, .Alif],
    [.Waw, .Alif, .Ba, .Waw, .Nun, .Alif],
    [.Shin, .Ya, .Kha],
    [.Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 108 ∧ verseTotal .Arabic v0_22 = 7002 := ⟨rfl, rfl⟩

/-- 28:24 (Pym 50, 4678). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Seen, .Qaf, .Ya],
    [.Lam, .Ha, .Mim, .Alif],
    [.Tha, .Mim],
    [.Ta, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Zah, .Lam],
    [.Fa, .Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Lam, .Mim, .Alif],
    [.Alif, .Nun, .Zay, .Lam, .Ta],
    [.Alif, .Lam, .Ya],
    [.Mim, .Nun],
    [.Kha, .Ya, .Ra],
    [.Fa, .Qaf, .Ya, .Ra]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 50 ∧ verseTotal .Arabic v0_23 = 4678 := ⟨rfl, rfl⟩

/-- 28:25 (Pym 106, 7385). -/
def v0_24 : VerseOf .Arabic := [
    [.Fa, .Jim, .Alif, .Alif, .Ta, .Ha],
    [.Alif, .Hha, .Dal, .Alif, .Ha, .Mim, .Alif],
    [.Ta, .Mim, .Shin, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Seen, .Ta, .Hha, .Ya, .Alif, .Alif],
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Nun],
    [.Alif, .Ba, .Ya],
    [.Ya, .Dal, .Ain, .Waw, .Kaf],
    [.Lam, .Ya, .Jim, .Zay, .Ya, .Kaf],
    [.Alif, .Jim, .Ra],
    [.Mim, .Alif],
    [.Seen, .Qaf, .Ya, .Ta],
    [.Lam, .Nun, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha],
    [.Waw, .Qaf, .Sad],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Lam, .Qaf, .Sad, .Sad],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ta, .Kha, .Fa],
    [.Nun, .Jim, .Waw, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 106 ∧ verseTotal .Arabic v0_24 = 7385 := ⟨rfl, rfl⟩

/-- 28:26 (Pym 48, 3970). -/
def v0_25 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Ta],
    [.Alif, .Hha, .Dal, .Alif, .Ha, .Mim, .Alif],
    [.Ya, .Alif],
    [.Alif, .Ba, .Ta],
    [.Alif, .Seen, .Ta, .Alif, .Jim, .Ra, .Ha],
    [.Alif, .Nun],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun],
    [.Alif, .Seen, .Ta, .Alif, .Jim, .Ra, .Ta],
    [.Alif, .Lam, .Qaf, .Waw, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ya, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 48 ∧ verseTotal .Arabic v0_25 = 3970 := ⟨rfl, rfl⟩

/-- 28:27 (Pym 110, 6946). -/
def v0_26 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Alif, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Alif, .Nun, .Kaf, .Hha, .Kaf],
    [.Alif, .Hha, .Dal, .Ya],
    [.Alif, .Ba, .Nun, .Ta, .Ya],
    [.Ha, .Alif, .Ta, .Ya, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ta, .Alif, .Jim, .Ra, .Nun, .Ya],
    [.Tha, .Mim, .Alif, .Nun, .Ya],
    [.Hha, .Jim, .Jim],
    [.Fa, .Alif, .Nun],
    [.Alif, .Ta, .Mim, .Mim, .Ta],
    [.Ain, .Shin, .Ra, .Alif],
    [.Fa, .Mim, .Nun],
    [.Ain, .Nun, .Dal, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ra, .Ya, .Dal],
    [.Alif, .Nun],
    [.Alif, .Shin, .Qaf],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Seen, .Ta, .Jim, .Dal, .Nun, .Ya],
    [.Alif, .Nun],
    [.Shin, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 110 ∧ verseTotal .Arabic v0_26 = 6946 := ⟨rfl, rfl⟩

/-- 28:28 (Pym 59, 3355). -/
def v0_27 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Kaf],
    [.Alif, .Ya, .Mim, .Alif],
    [.Alif, .Lam, .Alif, .Jim, .Lam, .Ya, .Nun],
    [.Qaf, .Dad, .Ya, .Ta],
    [.Fa, .Lam, .Alif],
    [.Ain, .Dal, .Waw, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Nun, .Qaf, .Waw, .Lam],
    [.Waw, .Kaf, .Ya, .Lam]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 59 ∧ verseTotal .Arabic v0_27 = 3355 := ⟨rfl, rfl⟩

/-- 28:29 (Pym 109, 7280). -/
def v0_28 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Qaf, .Dad, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Alif, .Jim, .Lam],
    [.Waw, .Seen, .Alif, .Ra],
    [.Ba, .Alif, .Ha, .Lam, .Ha],
    [.Alif, .Nun, .Seen],
    [.Mim, .Nun],
    [.Jim, .Alif, .Nun, .Ba],
    [.Alif, .Lam, .Tta, .Waw, .Ra],
    [.Nun, .Alif, .Ra, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Alif, .Ha, .Lam, .Ha],
    [.Alif, .Mim, .Kaf, .Tha, .Waw, .Alif],
    [.Alif, .Nun, .Ya],
    [.Alif, .Nun, .Seen, .Ta],
    [.Nun, .Alif, .Ra, .Alif],
    [.Lam, .Ain, .Lam, .Ya],
    [.Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Ba, .Kha, .Ba, .Ra],
    [.Alif, .Waw],
    [.Jim, .Dhal, .Waw, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Sad, .Tta, .Lam, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 109 ∧ verseTotal .Arabic v0_28 = 7280 := ⟨rfl, rfl⟩

/-- 28:30 (Pym 82, 3230). -/
def v0_29 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Alif],
    [.Nun, .Waw, .Dal, .Ya],
    [.Mim, .Nun],
    [.Shin, .Alif, .Tta, .Ya],
    [.Alif, .Lam, .Waw, .Alif, .Dal],
    [.Alif, .Lam, .Alif, .Ya, .Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ba, .Qaf, .Ain, .Ha],
    [.Alif, .Lam, .Mim, .Ba, .Alif, .Ra, .Kaf, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Jim, .Ra, .Ha],
    [.Alif, .Nun],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Nun, .Ya],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 82 ∧ verseTotal .Arabic v0_29 = 3230 := ⟨rfl, rfl⟩

/-- 28:31 (Pym 73, 3941). -/
def v0_30 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Qaf],
    [.Ain, .Sad, .Alif, .Kaf],
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Ha, .Alif],
    [.Ta, .Ha, .Ta, .Zay],
    [.Kaf, .Alif, .Nun, .Ha, .Alif],
    [.Jim, .Alif, .Nun],
    [.Waw, .Lam, .Ya],
    [.Mim, .Dal, .Ba, .Ra, .Alif],
    [.Waw, .Lam, .Mim],
    [.Ya, .Ain, .Qaf, .Ba],
    [.Ya, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Qaf, .Ba, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kha, .Fa],
    [.Alif, .Nun, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 73 ∧ verseTotal .Arabic v0_30 = 3941 := ⟨rfl, rfl⟩

/-- 28:32 (Pym 100, 7644). -/
def v0_31 : VerseOf .Arabic := [
    [.Alif, .Seen, .Lam, .Kaf],
    [.Ya, .Dal, .Kaf],
    [.Fa, .Ya],
    [.Jim, .Ya, .Ba, .Kaf],
    [.Ta, .Kha, .Ra, .Jim],
    [.Ba, .Ya, .Dad, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Seen, .Waw, .Alif],
    [.Waw, .Alif, .Dad, .Mim, .Mim],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Jim, .Nun, .Alif, .Hha, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Ha, .Ba],
    [.Fa, .Dhal, .Alif, .Nun, .Kaf],
    [.Ba, .Ra, .Ha, .Alif, .Nun, .Alif, .Nun],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Waw, .Mim, .Lam, .Ya, .Ha],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 100 ∧ verseTotal .Arabic v0_31 = 7644 := ⟨rfl, rfl⟩

/-- 28:33 (Pym 33, 3059). -/
def v0_32 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Nun, .Ya],
    [.Qaf, .Ta, .Lam, .Ta],
    [.Mim, .Nun, .Ha, .Mim],
    [.Nun, .Fa, .Seen, .Alif],
    [.Fa, .Alif, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Ta, .Lam, .Waw, .Nun]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 33 ∧ verseTotal .Arabic v0_32 = 3059 := ⟨rfl, rfl⟩

/-- 28:34 (Pym 57, 3859). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Alif, .Kha, .Ya],
    [.Ha, .Alif, .Ra, .Waw, .Nun],
    [.Ha, .Waw],
    [.Alif, .Fa, .Sad, .Hha],
    [.Mim, .Nun, .Ya],
    [.Lam, .Seen, .Alif, .Nun, .Alif],
    [.Fa, .Alif, .Ra, .Seen, .Lam, .Ha],
    [.Mim, .Ain, .Ya],
    [.Ra, .Dal, .Alif, .Alif],
    [.Ya, .Sad, .Dal, .Qaf, .Nun, .Ya],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 57 ∧ verseTotal .Arabic v0_33 = 3859 := ⟨rfl, rfl⟩

/-- 28:35 (Pym 75, 5579). -/
def v0_34 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Seen, .Nun, .Shin, .Dal],
    [.Ain, .Dad, .Dal, .Kaf],
    [.Ba, .Alif, .Kha, .Ya, .Kaf],
    [.Waw, .Nun, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim, .Alif],
    [.Seen, .Lam, .Tta, .Alif, .Nun, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ya, .Sad, .Lam, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Kaf, .Mim, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Nun, .Ta, .Mim, .Alif],
    [.Waw, .Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Kaf, .Mim, .Alif],
    [.Alif, .Lam, .Ghain, .Alif, .Lam, .Ba, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 75 ∧ verseTotal .Arabic v0_34 = 5579 := ⟨rfl, rfl⟩

/-- 28:36 (Pym 73, 4419). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Mim, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Seen, .Hha, .Ra],
    [.Mim, .Fa, .Ta, .Ra, .Ya],
    [.Waw, .Mim, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Fa, .Ya],
    [.Alif, .Ba, .Alif, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 73 ∧ verseTotal .Arabic v0_35 = 4419 := ⟨rfl, rfl⟩

/-- 28:37 (Pym 69, 3268). -/
def v0_36 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Mim, .Waw, .Seen, .Ya],
    [.Ra, .Ba, .Ya],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ta, .Kaf, .Waw, .Nun],
    [.Lam, .Ha],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 69 ∧ verseTotal .Arabic v0_36 = 3268 := ⟨rfl, rfl⟩

/-- 28:38 (Pym 108, 6162). -/
def v0_37 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Fa, .Ra, .Ain, .Waw, .Nun],
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Mim, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ain, .Lam, .Mim, .Ta],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra, .Ya],
    [.Fa, .Alif, .Waw, .Qaf, .Dal],
    [.Lam, .Ya],
    [.Ya, .Alif],
    [.Ha, .Alif, .Mim, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Tta, .Ya, .Nun],
    [.Fa, .Alif, .Jim, .Ain, .Lam],
    [.Lam, .Ya],
    [.Sad, .Ra, .Hha, .Alif],
    [.Lam, .Ain, .Lam, .Ya],
    [.Alif, .Tta, .Lam, .Ain],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Ha],
    [.Mim, .Waw, .Seen, .Ya],
    [.Waw, .Alif, .Nun, .Ya],
    [.Lam, .Alif, .Zah, .Nun, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 108 ∧ verseTotal .Arabic v0_37 = 6162 := ⟨rfl, rfl⟩

/-- 28:39 (Pym 52, 4768). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra],
    [.Ha, .Waw],
    [.Waw, .Jim, .Nun, .Waw, .Dal, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Zah, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 52 ∧ verseTotal .Arabic v0_38 = 4768 := ⟨rfl, rfl⟩

/-- 28:40 (Pym 51, 5262). -/
def v0_39 : VerseOf .Arabic := [
    [.Fa, .Alif, .Kha, .Dhal, .Nun, .Alif, .Ha],
    [.Waw, .Jim, .Nun, .Waw, .Dal, .Ha],
    [.Fa, .Nun, .Ba, .Dhal, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Ya, .Mim],
    [.Fa, .Alif, .Nun, .Zah, .Ra],
    [.Kaf, .Ya, .Fa],
    [.Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 51 ∧ verseTotal .Arabic v0_39 = 5262 := ⟨rfl, rfl⟩

/-- 28:41 (Pym 44, 1410). -/
def v0_40 : VerseOf .Arabic := [
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Ya, .Mim, .Ha],
    [.Ya, .Dal, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Lam, .Alif],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 44 ∧ verseTotal .Arabic v0_40 = 1410 := ⟨rfl, rfl⟩

/-- 28:42 (Pym 48, 2257). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ta, .Ba, .Ain, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya],
    [.Ha, .Dhal, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Lam, .Ain, .Nun, .Ha],
    [.Waw, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Qaf, .Ba, .Waw, .Hha, .Ya, .Nun]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 48 ∧ verseTotal .Arabic v0_41 = 2257 := ⟨rfl, rfl⟩

/-- 28:43 (Pym 75, 4270). -/
def v0_42 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ta, .Ya, .Nun, .Alif],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Alif],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya],
    [.Ba, .Sad, .Alif, .Ya, .Ra],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Ha, .Dal, .Ya],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 75 ∧ verseTotal .Arabic v0_42 = 4270 := ⟨rfl, rfl⟩

/-- 28:44 (Pym 52, 4917). -/
def v0_43 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Ba, .Jim, .Alif, .Nun, .Ba],
    [.Alif, .Lam, .Ghain, .Ra, .Ba, .Ya],
    [.Alif, .Dhal],
    [.Qaf, .Dad, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Ra],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Shin, .Alif, .Ha, .Dal, .Ya, .Nun]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 52 ∧ verseTotal .Arabic v0_43 = 4917 := ⟨rfl, rfl⟩

/-- 28:45 (Pym 81, 5176). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Nun, .Alif],
    [.Alif, .Nun, .Shin, .Alif, .Nun, .Alif],
    [.Qaf, .Ra, .Waw, .Nun, .Alif],
    [.Fa, .Ta, .Tta, .Alif, .Waw, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Ain, .Mim, .Ra],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Tha, .Alif, .Waw, .Ya, .Alif],
    [.Fa, .Ya],
    [.Alif, .Ha, .Lam],
    [.Mim, .Dal, .Ya, .Nun],
    [.Ta, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Lam, .Kaf, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 81 ∧ verseTotal .Arabic v0_44 = 5176 := ⟨rfl, rfl⟩

/-- 28:46 (Pym 77, 7177). -/
def v0_45 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Ba, .Jim, .Alif, .Nun, .Ba],
    [.Alif, .Lam, .Tta, .Waw, .Ra],
    [.Alif, .Dhal],
    [.Nun, .Alif, .Dal, .Ya, .Nun, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Lam, .Ta, .Nun, .Dhal, .Ra],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Mim, .Alif],
    [.Alif, .Ta, .Alif, .Ha, .Mim],
    [.Mim, .Nun],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 77 ∧ verseTotal .Arabic v0_45 = 7177 := ⟨rfl, rfl⟩

/-- 28:47 (Pym 86, 4591). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Ta, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Mim, .Sad, .Ya, .Ba, .Ha],
    [.Ba, .Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Ta],
    [.Alif, .Lam, .Ya, .Nun, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Fa, .Nun, .Ta, .Ba, .Ain],
    [.Alif, .Ya, .Alif, .Ta, .Kaf],
    [.Waw, .Nun, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 86 ∧ verseTotal .Arabic v0_46 = 4591 := ⟨rfl, rfl⟩

/-- 28:48 (Pym 106, 6132). -/
def v0_47 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal, .Nun, .Alif],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Waw, .Ta, .Ya],
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya],
    [.Mim, .Waw, .Seen, .Ya],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Seen, .Hha, .Ra, .Alif, .Nun],
    [.Ta, .Zah, .Alif, .Ha, .Ra, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Alif],
    [.Ba, .Kaf, .Lam],
    [.Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 106 ∧ verseTotal .Arabic v0_47 = 6132 := ⟨rfl, rfl⟩

/-- 28:49 (Pym 49, 2784). -/
def v0_48 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Fa, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Ha, .Dal, .Ya],
    [.Mim, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Ta, .Ba, .Ain, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 49 ∧ verseTotal .Arabic v0_48 = 2784 := ⟨rfl, rfl⟩

/-- 28:50 (Pym 92, 6003). -/
def v0_49 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ya, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Lam, .Kaf],
    [.Fa, .Alif, .Ain, .Lam, .Mim],
    [.Alif, .Nun, .Mim, .Alif],
    [.Ya, .Ta, .Ba, .Ain, .Waw, .Nun],
    [.Alif, .Ha, .Waw, .Alif, .Alif, .Ha, .Mim],
    [.Waw, .Mim, .Nun],
    [.Alif, .Dad, .Lam],
    [.Mim, .Mim, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Ha, .Waw, .Alif, .Ha],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 92 ∧ verseTotal .Arabic v0_49 = 6003 := ⟨rfl, rfl⟩

/-- 28:51 (Pym 29, 2120). -/
def v0_50 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Waw, .Sad, .Lam, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 29 ∧ verseTotal .Arabic v0_50 = 2120 := ⟨rfl, rfl⟩

/-- 28:52 (Pym 34, 2193). -/
def v0_51 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Ha, .Mim],
    [.Ba, .Ha],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 34 ∧ verseTotal .Arabic v0_51 = 2193 := ⟨rfl, rfl⟩

/-- 28:53 (Pym 55, 2668). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ya, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Ha],
    [.Alif, .Nun, .Ha],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Mim, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 55 ∧ verseTotal .Arabic v0_52 = 2668 := ⟨rfl, rfl⟩

/-- 28:54 (Pym 65, 3165). -/
def v0_53 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ya, .Waw, .Ta, .Waw, .Nun],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Mim, .Ra, .Ta, .Ya, .Nun],
    [.Ba, .Mim, .Alif],
    [.Sad, .Ba, .Ra, .Waw, .Alif],
    [.Waw, .Ya, .Dal, .Ra, .Alif, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Waw, .Mim, .Mim, .Alif],
    [.Ra, .Zay, .Qaf, .Nun, .Alif, .Ha, .Mim],
    [.Ya, .Nun, .Fa, .Qaf, .Waw, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 65 ∧ verseTotal .Arabic v0_53 = 3165 := ⟨rfl, rfl⟩

/-- 28:55 (Pym 74, 5795). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Seen, .Mim, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ghain, .Waw],
    [.Alif, .Ain, .Ra, .Dad, .Waw, .Alif],
    [.Ain, .Nun, .Ha],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Lam, .Nun, .Alif],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Nun, .Alif],
    [.Waw, .Lam, .Kaf, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Kaf, .Mim],
    [.Seen, .Lam, .Alif, .Mim],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Nun, .Ba, .Ta, .Ghain, .Ya],
    [.Alif, .Lam, .Jim, .Alif, .Ha, .Lam, .Ya, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 74 ∧ verseTotal .Arabic v0_54 = 5795 := ⟨rfl, rfl⟩

/-- 28:56 (Pym 50, 2327). -/
def v0_55 : VerseOf .Arabic := [
    [.Alif, .Nun, .Kaf],
    [.Lam, .Alif],
    [.Ta, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Alif, .Hha, .Ba, .Ba, .Ta],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Alif, .Lam, .Mim, .Ha, .Ta, .Dal, .Ya, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 50 ∧ verseTotal .Arabic v0_55 = 2327 := ⟨rfl, rfl⟩

/-- 28:57 (Pym 97, 6996). -/
def v0_56 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun],
    [.Nun, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Ha, .Dal, .Ya],
    [.Mim, .Ain, .Kaf],
    [.Nun, .Ta, .Kha, .Tta, .Fa],
    [.Mim, .Nun],
    [.Alif, .Ra, .Dad, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Mim],
    [.Nun, .Mim, .Kaf, .Nun],
    [.Lam, .Ha, .Mim],
    [.Hha, .Ra, .Mim, .Alif],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ya, .Jim, .Ba, .Ya],
    [.Alif, .Lam, .Ya, .Ha],
    [.Tha, .Mim, .Ra, .Alif, .Ta],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ra, .Zay, .Qaf, .Alif],
    [.Mim, .Nun],
    [.Lam, .Dal, .Nun, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Kaf, .Tha, .Ra, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 97 ∧ verseTotal .Arabic v0_56 = 6996 := ⟨rfl, rfl⟩

/-- 28:58 (Pym 73, 4758). -/
def v0_57 : VerseOf .Arabic := [
    [.Waw, .Kaf, .Mim],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ra, .Ya, .Ha],
    [.Ba, .Tta, .Ra, .Ta],
    [.Mim, .Ain, .Ya, .Shin, .Ta, .Ha, .Alif],
    [.Fa, .Ta, .Lam, .Kaf],
    [.Mim, .Seen, .Alif, .Kaf, .Nun, .Ha, .Mim],
    [.Lam, .Mim],
    [.Ta, .Seen, .Kaf, .Nun],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Qaf, .Lam, .Ya, .Lam, .Alif],
    [.Waw, .Kaf, .Nun, .Alif],
    [.Nun, .Hha, .Nun],
    [.Alif, .Lam, .Waw, .Alif, .Ra, .Tha, .Ya, .Nun]
  ]
theorem v0_57_pair : verseCount .Arabic v0_57 = 73 ∧ verseTotal .Arabic v0_57 = 4758 := ⟨rfl, rfl⟩

/-- 28:59 (Pym 82, 4945). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Mim, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Hha, .Ta, .Ya],
    [.Ya, .Ba, .Ain, .Tha],
    [.Fa, .Ya],
    [.Alif, .Mim, .Ha, .Alif],
    [.Ra, .Seen, .Waw, .Lam, .Alif],
    [.Ya, .Ta, .Lam, .Waw],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Alif],
    [.Mim, .Ha, .Lam, .Kaf, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Waw, .Alif, .Ha, .Lam, .Ha, .Alif],
    [.Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 82 ∧ verseTotal .Arabic v0_58 = 4945 := ⟨rfl, rfl⟩

/-- 28:60 (Pym 66, 4460). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya, .Ta, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Fa, .Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Zay, .Ya, .Nun, .Ta, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Waw, .Alif, .Ba, .Qaf, .Ya],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 66 ∧ verseTotal .Arabic v0_59 = 4460 := ⟨rfl, rfl⟩

/-- 28:61 (Pym 75, 4105). -/
def v0_60 : VerseOf .Arabic := [
    [.Alif, .Fa, .Mim, .Nun],
    [.Waw, .Ain, .Dal, .Nun, .Alif, .Ha],
    [.Waw, .Ain, .Dal, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Fa, .Ha, .Waw],
    [.Lam, .Alif, .Qaf, .Ya, .Ha],
    [.Kaf, .Mim, .Nun],
    [.Mim, .Ta, .Ain, .Nun, .Alif, .Ha],
    [.Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Tha, .Mim],
    [.Ha, .Waw],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Dad, .Ra, .Ya, .Nun]
  ]
theorem v0_60_pair : verseCount .Arabic v0_60 = 75 ∧ verseTotal .Arabic v0_60 = 4105 := ⟨rfl, rfl⟩

/-- 28:62 (Pym 40, 2884). -/
def v0_61 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Nun, .Alif, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Ya, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Zay, .Ain, .Mim, .Waw, .Nun]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 40 ∧ verseTotal .Arabic v0_61 = 2884 := ⟨rfl, rfl⟩

/-- 28:63 (Pym 84, 6787). -/
def v0_62 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Hha, .Qaf],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Qaf, .Waw, .Lam],
    [.Ra, .Ba, .Nun, .Alif],
    [.Ha, .Waw, .Lam, .Alif, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ghain, .Waw, .Ya, .Nun, .Alif],
    [.Alif, .Ghain, .Waw, .Ya, .Nun, .Alif, .Ha, .Mim],
    [.Kaf, .Mim, .Alif],
    [.Ghain, .Waw, .Ya, .Nun, .Alif],
    [.Ta, .Ba, .Ra, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Alif, .Ya, .Alif, .Nun, .Alif],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 84 ∧ verseTotal .Arabic v0_62 = 6787 := ⟨rfl, rfl⟩

/-- 28:64 (Pym 64, 3435). -/
def v0_63 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Ya, .Lam],
    [.Alif, .Dal, .Ain, .Waw, .Alif],
    [.Shin, .Ra, .Kaf, .Alif, .Alif, .Kaf, .Mim],
    [.Fa, .Dal, .Ain, .Waw, .Ha, .Mim],
    [.Fa, .Lam, .Mim],
    [.Ya, .Seen, .Ta, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Waw, .Ra, .Alif, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Lam, .Waw],
    [.Alif, .Nun, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Nun]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 64 ∧ verseTotal .Arabic v0_63 = 3435 := ⟨rfl, rfl⟩

/-- 28:65 (Pym 33, 2017). -/
def v0_64 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Nun, .Alif, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Alif, .Jim, .Ba, .Ta, .Mim],
    [.Alif, .Lam, .Mim, .Ra, .Seen, .Lam, .Ya, .Nun]
  ]
theorem v0_64_pair : verseCount .Arabic v0_64 = 33 ∧ verseTotal .Arabic v0_64 = 2017 := ⟨rfl, rfl⟩

/-- 28:66 (Pym 35, 2321). -/
def v0_65 : VerseOf .Arabic := [
    [.Fa, .Ain, .Mim, .Ya, .Ta],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Nun, .Ba, .Alif, .Alif],
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Fa, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ta, .Seen, .Alif, .Alif, .Lam, .Waw, .Nun]
  ]
theorem v0_65_pair : verseCount .Arabic v0_65 = 35 ∧ verseTotal .Arabic v0_65 = 2321 := ⟨rfl, rfl⟩

/-- 28:67 (Pym 42, 1684). -/
def v0_66 : VerseOf .Arabic := [
    [.Fa, .Alif, .Mim, .Alif],
    [.Mim, .Nun],
    [.Ta, .Alif, .Ba],
    [.Waw, .Alif, .Mim, .Nun],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Fa, .Ain, .Seen, .Ya],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Ya, .Nun]
  ]
theorem v0_66_pair : verseCount .Arabic v0_66 = 42 ∧ verseTotal .Arabic v0_66 = 1684 := ⟨rfl, rfl⟩

/-- 28:68 (Pym 58, 4972). -/
def v0_67 : VerseOf .Arabic := [
    [.Waw, .Ra, .Ba, .Kaf],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Kha, .Ta, .Alif, .Ra],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Kha, .Ya, .Ra, .Ha],
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ta, .Ain, .Alif, .Lam, .Ya],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_67_pair : verseCount .Arabic v0_67 = 58 ∧ verseTotal .Arabic v0_67 = 4972 := ⟨rfl, rfl⟩

/-- 28:69 (Pym 28, 1497). -/
def v0_68 : VerseOf .Arabic := [
    [.Waw, .Ra, .Ba, .Kaf],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Kaf, .Nun],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Lam, .Nun, .Waw, .Nun]
  ]
theorem v0_68_pair : verseCount .Arabic v0_68 = 28 ∧ verseTotal .Arabic v0_68 = 1497 := ⟨rfl, rfl⟩

/-- 28:70 (Pym 58, 2243). -/
def v0_69 : VerseOf .Arabic := [
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Lam, .Ha],
    [.Alif, .Lam, .Hha, .Mim, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_69_pair : verseCount .Arabic v0_69 = 58 ∧ verseTotal .Arabic v0_69 = 2243 := ⟨rfl, rfl⟩

/-- 28:71 (Pym 78, 5297). -/
def v0_70 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Seen, .Ra, .Mim, .Dal, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Ba, .Dad, .Ya, .Alif, .Alif],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Seen, .Mim, .Ain, .Waw, .Nun]
  ]
theorem v0_70_pair : verseCount .Arabic v0_70 = 78 ∧ verseTotal .Arabic v0_70 = 5297 := ⟨rfl, rfl⟩

/-- 28:72 (Pym 87, 5544). -/
def v0_71 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Seen, .Ra, .Mim, .Dal, .Alif],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ha],
    [.Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Alif, .Ta, .Ya, .Kaf, .Mim],
    [.Ba, .Lam, .Ya, .Lam],
    [.Ta, .Seen, .Kaf, .Nun, .Waw, .Nun],
    [.Fa, .Ya, .Ha],
    [.Alif, .Fa, .Lam, .Alif],
    [.Ta, .Ba, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_71_pair : verseCount .Arabic v0_71 = 87 ∧ verseTotal .Arabic v0_71 = 5544 := ⟨rfl, rfl⟩

/-- 28:73 (Pym 62, 6020). -/
def v0_72 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Lam, .Ta, .Seen, .Kaf, .Nun, .Waw, .Alif],
    [.Fa, .Ya, .Ha],
    [.Waw, .Lam, .Ta, .Ba, .Ta, .Ghain, .Waw, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Shin, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_72_pair : verseCount .Arabic v0_72 = 62 ∧ verseTotal .Arabic v0_72 = 6020 := ⟨rfl, rfl⟩

/-- 28:74 (Pym 40, 2884). -/
def v0_73 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Nun, .Alif, .Dal, .Ya, .Ha, .Mim],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Ya, .Nun],
    [.Shin, .Ra, .Kaf, .Alif, .Ya, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Zay, .Ain, .Mim, .Waw, .Nun]
  ]
theorem v0_73_pair : verseCount .Arabic v0_73 = 40 ∧ verseTotal .Arabic v0_73 = 2884 := ⟨rfl, rfl⟩

/-- 28:75 (Pym 70, 4030). -/
def v0_74 : VerseOf .Arabic := [
    [.Waw, .Nun, .Zay, .Ain, .Nun, .Alif],
    [.Mim, .Nun],
    [.Kaf, .Lam],
    [.Alif, .Mim, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Fa, .Qaf, .Lam, .Nun, .Alif],
    [.Ha, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Ra, .Ha, .Alif, .Nun, .Kaf, .Mim],
    [.Fa, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Lam, .Lam, .Ha],
    [.Waw, .Dad, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_74_pair : verseCount .Arabic v0_74 = 70 ∧ verseTotal .Arabic v0_74 = 4030 := ⟨rfl, rfl⟩

/-- 28:76 (Pym 109, 6541). -/
def v0_75 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Qaf, .Alif, .Ra, .Waw, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Waw, .Mim],
    [.Mim, .Waw, .Seen, .Ya],
    [.Fa, .Ba, .Ghain, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Nun, .Waw, .Zay],
    [.Mim, .Alif],
    [.Alif, .Nun],
    [.Mim, .Fa, .Alif, .Ta, .Hha, .Ha],
    [.Lam, .Ta, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Ain, .Sad, .Ba, .Ha],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Ha],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Ha],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Lam, .Alif],
    [.Ta, .Fa, .Ra, .Hha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Fa, .Ra, .Hha, .Ya, .Nun]
  ]
theorem v0_75_pair : verseCount .Arabic v0_75 = 109 ∧ verseTotal .Arabic v0_75 = 6541 := ⟨rfl, rfl⟩

/-- 28:77 (Pym 105, 7618). -/
def v0_76 : VerseOf .Arabic := [
    [.Waw, .Alif, .Ba, .Ta, .Ghain],
    [.Fa, .Ya, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Kaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Nun, .Seen],
    [.Nun, .Sad, .Ya, .Ba, .Kaf],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Hha, .Seen, .Nun],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Hha, .Seen, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Ba, .Ghain],
    [.Alif, .Lam, .Fa, .Seen, .Alif, .Dal],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Alif, .Lam, .Mim, .Fa, .Seen, .Dal, .Ya, .Nun]
  ]
theorem v0_76_pair : verseCount .Arabic v0_76 = 105 ∧ verseTotal .Arabic v0_76 = 7618 := ⟨rfl, rfl⟩

/-- 28:78 (Pym 102, 5521). -/
def v0_77 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya, .Ta, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ain, .Lam, .Mim],
    [.Ain, .Nun, .Dal, .Ya],
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Dal],
    [.Alif, .Ha, .Lam, .Kaf],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ha, .Waw],
    [.Alif, .Shin, .Dal],
    [.Mim, .Nun, .Ha],
    [.Qaf, .Waw, .Ha],
    [.Waw, .Alif, .Kaf, .Tha, .Ra],
    [.Jim, .Mim, .Ain, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Seen, .Alif, .Lam],
    [.Ain, .Nun],
    [.Dhal, .Nun, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Waw, .Nun]
  ]
theorem v0_77_pair : verseCount .Arabic v0_77 = 102 ∧ verseTotal .Arabic v0_77 = 5521 := ⟨rfl, rfl⟩

/-- 28:79 (Pym 78, 7696). -/
def v0_78 : VerseOf .Arabic := [
    [.Fa, .Kha, .Ra, .Jim],
    [.Ain, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Fa, .Ya],
    [.Zay, .Ya, .Nun, .Ta, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Ya, .Alif],
    [.Lam, .Ya, .Ta],
    [.Lam, .Nun, .Alif],
    [.Mim, .Tha, .Lam],
    [.Mim, .Alif],
    [.Alif, .Waw, .Ta, .Ya],
    [.Qaf, .Alif, .Ra, .Waw, .Nun],
    [.Alif, .Nun, .Ha],
    [.Lam, .Dhal, .Waw],
    [.Hha, .Zah],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_78_pair : verseCount .Arabic v0_78 = 78 ∧ verseTotal .Arabic v0_78 = 7696 := ⟨rfl, rfl⟩

/-- 28:80 (Pym 70, 4087). -/
def v0_79 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Waw, .Ya, .Lam, .Kaf, .Mim],
    [.Tha, .Waw, .Alif, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Lam, .Mim, .Nun],
    [.Alif, .Mim, .Nun],
    [.Waw, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Waw, .Lam, .Alif],
    [.Ya, .Lam, .Qaf, .Alif, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Ba, .Ra, .Waw, .Nun]
  ]
theorem v0_79_pair : verseCount .Arabic v0_79 = 70 ∧ verseTotal .Arabic v0_79 = 4087 := ⟨rfl, rfl⟩

/-- 28:81 (Pym 65, 4246). -/
def v0_80 : VerseOf .Arabic := [
    [.Fa, .Kha, .Seen, .Fa, .Nun, .Alif],
    [.Ba, .Ha],
    [.Waw, .Ba, .Dal, .Alif, .Ra, .Ha],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Ya, .Ha],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Nun, .Ta, .Sad, .Ra, .Ya, .Nun]
  ]
theorem v0_80_pair : verseCount .Arabic v0_80 = 65 ∧ verseTotal .Arabic v0_80 = 4246 := ⟨rfl, rfl⟩

/-- 28:82 (Pym 113, 5240). -/
def v0_81 : VerseOf .Arabic := [
    [.Waw, .Alif, .Sad, .Ba, .Hha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Kaf, .Alif, .Nun, .Ha],
    [.Ba, .Alif, .Lam, .Alif, .Mim, .Seen],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Waw, .Ya, .Kaf, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ba, .Seen, .Tta],
    [.Alif, .Lam, .Ra, .Zay, .Qaf],
    [.Lam, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Ha],
    [.Waw, .Ya, .Qaf, .Dal, .Ra],
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Nun, .Alif],
    [.Lam, .Kha, .Seen, .Fa],
    [.Ba, .Nun, .Alif],
    [.Waw, .Ya, .Kaf, .Alif, .Nun, .Ha],
    [.Lam, .Alif],
    [.Ya, .Fa, .Lam, .Hha],
    [.Alif, .Lam, .Kaf, .Alif, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_81_pair : verseCount .Arabic v0_81 = 113 ∧ verseTotal .Arabic v0_81 = 5240 := ⟨rfl, rfl⟩

/-- 28:83 (Pym 67, 5100). -/
def v0_82 : VerseOf .Arabic := [
    [.Ta, .Lam, .Kaf],
    [.Alif, .Lam, .Dal, .Alif, .Ra],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Nun, .Jim, .Ain, .Lam, .Ha, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Lam, .Alif],
    [.Ya, .Ra, .Ya, .Dal, .Waw, .Nun],
    [.Ain, .Lam, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Fa, .Seen, .Alif, .Dal, .Alif],
    [.Waw, .Alif, .Lam, .Ain, .Alif, .Qaf, .Ba, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_82_pair : verseCount .Arabic v0_82 = 67 ∧ verseTotal .Arabic v0_82 = 5100 := ⟨rfl, rfl⟩

/-- 28:84 (Pym 75, 3439). -/
def v0_83 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Seen, .Nun, .Ha],
    [.Fa, .Lam, .Ha],
    [.Kha, .Ya, .Ra],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Seen, .Ya, .Ya, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ya, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Seen, .Ya, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_83_pair : verseCount .Arabic v0_83 = 75 ∧ verseTotal .Arabic v0_83 = 3439 := ⟨rfl, rfl⟩

/-- 28:85 (Pym 66, 4585). -/
def v0_84 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Fa, .Ra, .Dad],
    [.Ain, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Lam, .Ra, .Alif, .Dal, .Kaf],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ain, .Alif, .Dal],
    [.Qaf, .Lam],
    [.Ra, .Ba, .Ya],
    [.Alif, .Ain, .Lam, .Mim],
    [.Mim, .Nun],
    [.Jim, .Alif, .Alif],
    [.Ba, .Alif, .Lam, .Ha, .Dal, .Ya],
    [.Waw, .Mim, .Nun],
    [.Ha, .Waw],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_84_pair : verseCount .Arabic v0_84 = 66 ∧ verseTotal .Arabic v0_84 = 4585 := ⟨rfl, rfl⟩

/-- 28:86 (Pym 59, 4613). -/
def v0_85 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Ta, .Ra, .Jim, .Waw],
    [.Alif, .Nun],
    [.Ya, .Lam, .Qaf, .Ya],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Alif],
    [.Ra, .Hha, .Mim, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf],
    [.Fa, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Zah, .Ha, .Ya, .Ra, .Alif],
    [.Lam, .Lam, .Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_85_pair : verseCount .Arabic v0_85 = 59 ∧ verseTotal .Arabic v0_85 = 4613 := ⟨rfl, rfl⟩

/-- 28:87 (Pym 60, 3783). -/
def v0_86 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Sad, .Dal, .Nun, .Kaf],
    [.Ain, .Nun],
    [.Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Ain, .Dal],
    [.Alif, .Dhal],
    [.Alif, .Nun, .Zay, .Lam, .Ta],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Alif, .Dal, .Ain],
    [.Alif, .Lam, .Ya],
    [.Ra, .Ba, .Kaf],
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Shin, .Ra, .Kaf, .Ya, .Nun]
  ]
theorem v0_86_pair : verseCount .Arabic v0_86 = 60 ∧ verseTotal .Arabic v0_86 = 3783 := ⟨rfl, rfl⟩

/-- 28:88 (Pym 63, 3018). -/
def v0_87 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Dal, .Ain],
    [.Mim, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ha, .Alif],
    [.Alif, .Kha, .Ra],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ha, .Alif, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Waw, .Jim, .Ha, .Ha],
    [.Lam, .Ha],
    [.Alif, .Lam, .Hha, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Ya, .Ha],
    [.Ta, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_87_pair : verseCount .Arabic v0_87 = 63 ∧ verseTotal .Arabic v0_87 = 3018 := ⟨rfl, rfl⟩
