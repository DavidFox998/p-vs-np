/-!
# The Tapestry — Quran 057, part 1 of 1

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


/-- 57:1 (Pym 58, 2880). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Seen, .Ba, .Hha],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 58 ∧ verseTotal .Arabic v0_0 = 2880 := ⟨rfl, rfl⟩

/-- 57:2 (Pym 43, 3008). -/
def v0_1 : VerseOf .Arabic := [
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ya, .Hha, .Ya, .Ya],
    [.Waw, .Ya, .Mim, .Ya, .Ta],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 43 ∧ verseTotal .Arabic v0_1 = 3008 := ⟨rfl, rfl⟩

/-- 57:3 (Pym 40, 2689). -/
def v0_2 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Alif, .Waw, .Lam],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Alif, .Lam, .Zah, .Alif, .Ha, .Ra],
    [.Waw, .Alif, .Lam, .Ba, .Alif, .Tta, .Nun],
    [.Waw, .Ha, .Waw],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 40 ∧ verseTotal .Arabic v0_2 = 2689 := ⟨rfl, rfl⟩

/-- 57:4 (Pym 134, 10311). -/
def v0_3 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Fa, .Ya],
    [.Seen, .Ta, .Ha],
    [.Alif, .Ya, .Alif, .Mim],
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Waw, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ain, .Ra, .Shin],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ya, .Lam, .Jim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ya, .Kha, .Ra, .Jim],
    [.Mim, .Nun, .Ha, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ya, .Ain, .Ra, .Jim],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Ha, .Waw],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Alif, .Ya, .Nun],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ba, .Sad, .Ya, .Ra]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 134 ∧ verseTotal .Arabic v0_3 = 10311 := ⟨rfl, rfl⟩

/-- 57:5 (Pym 37, 2766). -/
def v0_4 : VerseOf .Arabic := [
    [.Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Ra, .Jim, .Ain],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Ra]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 37 ∧ verseTotal .Arabic v0_4 = 2766 := ⟨rfl, rfl⟩

/-- 57:6 (Pym 52, 2661). -/
def v0_5 : VerseOf .Arabic := [
    [.Ya, .Waw, .Lam, .Jim],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Waw, .Ya, .Waw, .Lam, .Jim],
    [.Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Ha, .Waw],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Dhal, .Alif, .Ta],
    [.Alif, .Lam, .Sad, .Dal, .Waw, .Ra]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 52 ∧ verseTotal .Arabic v0_5 = 2661 := ⟨rfl, rfl⟩

/-- 57:7 (Pym 74, 4200). -/
def v0_6 : VerseOf .Arabic := [
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Mim, .Alif],
    [.Jim, .Ain, .Lam, .Kaf, .Mim],
    [.Mim, .Seen, .Ta, .Kha, .Lam, .Fa, .Ya, .Nun],
    [.Fa, .Ya, .Ha],
    [.Fa, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra],
    [.Kaf, .Ba, .Ya, .Ra]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 74 ∧ verseTotal .Arabic v0_6 = 4200 := ⟨rfl, rfl⟩

/-- 57:8 (Pym 69, 4947). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ya, .Dal, .Ain, .Waw, .Kaf, .Mim],
    [.Lam, .Ta, .Waw, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Qaf, .Dal],
    [.Alif, .Kha, .Dhal],
    [.Mim, .Ya, .Tha, .Alif, .Qaf, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 69 ∧ verseTotal .Arabic v0_7 = 4947 := ⟨rfl, rfl⟩

/-- 57:9 (Pym 69, 5398). -/
def v0_8 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Nun, .Zay, .Lam],
    [.Ain, .Lam, .Ya],
    [.Ain, .Ba, .Dal, .Ha],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Lam, .Ya, .Kha, .Ra, .Jim, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Waw, .Ra],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Mim],
    [.Lam, .Ra, .Alif, .Waw, .Fa],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 69 ∧ verseTotal .Arabic v0_8 = 5398 := ⟨rfl, rfl⟩

/-- 57:10 (Pym 153, 10733). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Ta, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Ya, .Ra, .Alif, .Tha],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Nun, .Fa, .Qaf],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Lam, .Fa, .Ta, .Hha],
    [.Waw, .Qaf, .Alif, .Ta, .Lam],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Ain, .Zah, .Mim],
    [.Dal, .Ra, .Jim, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Nun, .Fa, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Waw, .Qaf, .Alif, .Ta, .Lam, .Waw, .Alif],
    [.Waw, .Kaf, .Lam, .Alif],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Kha, .Ba, .Ya, .Ra]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 153 ∧ verseTotal .Arabic v0_9 = 10733 := ⟨rfl, rfl⟩

/-- 57:11 (Pym 43, 5524). -/
def v0_10 : VerseOf .Arabic := [
    [.Mim, .Nun],
    [.Dhal, .Alif],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Ya, .Qaf, .Ra, .Dad],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ra, .Dad, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Fa, .Ya, .Dad, .Alif, .Ain, .Fa, .Ha],
    [.Lam, .Ha],
    [.Waw, .Lam, .Ha],
    [.Alif, .Jim, .Ra],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 43 ∧ verseTotal .Arabic v0_10 = 5524 := ⟨rfl, rfl⟩

/-- 57:12 (Pym 109, 7841). -/
def v0_11 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Ra, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Ya, .Seen, .Ain, .Ya],
    [.Nun, .Waw, .Ra, .Ha, .Mim],
    [.Ba, .Ya, .Nun],
    [.Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Ba, .Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Ba, .Shin, .Ra, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Ya, .Waw, .Mim],
    [.Jim, .Nun, .Alif, .Ta],
    [.Ta, .Jim, .Ra, .Ya],
    [.Mim, .Nun],
    [.Ta, .Hha, .Ta, .Ha, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Ha, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Dhal, .Lam, .Kaf],
    [.Ha, .Waw],
    [.Alif, .Lam, .Fa, .Waw, .Zay],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 109 ∧ verseTotal .Arabic v0_11 = 7841 := ⟨rfl, rfl⟩

/-- 57:13 (Pym 132, 10068). -/
def v0_12 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ya, .Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Alif, .Fa, .Qaf, .Alif, .Ta],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Zah, .Ra, .Waw, .Nun, .Alif],
    [.Nun, .Qaf, .Ta, .Ba, .Seen],
    [.Mim, .Nun],
    [.Nun, .Waw, .Ra, .Kaf, .Mim],
    [.Qaf, .Ya, .Lam],
    [.Alif, .Ra, .Jim, .Ain, .Waw, .Alif],
    [.Waw, .Ra, .Alif, .Alif, .Kaf, .Mim],
    [.Fa, .Alif, .Lam, .Ta, .Mim, .Seen, .Waw, .Alif],
    [.Nun, .Waw, .Ra, .Alif],
    [.Fa, .Dad, .Ra, .Ba],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Ba, .Seen, .Waw, .Ra],
    [.Lam, .Ha],
    [.Ba, .Alif, .Ba],
    [.Ba, .Alif, .Tta, .Nun, .Ha],
    [.Fa, .Ya, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Ha],
    [.Waw, .Zah, .Alif, .Ha, .Ra, .Ha],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 132 ∧ verseTotal .Arabic v0_12 = 10068 := ⟨rfl, rfl⟩

/-- 57:14 (Pym 99, 9581). -/
def v0_13 : VerseOf .Arabic := [
    [.Ya, .Nun, .Alif, .Dal, .Waw, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Mim],
    [.Nun, .Kaf, .Nun],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam, .Ya],
    [.Waw, .Lam, .Kaf, .Nun, .Kaf, .Mim],
    [.Fa, .Ta, .Nun, .Ta, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Waw, .Ta, .Ra, .Ba, .Sad, .Ta, .Mim],
    [.Waw, .Alif, .Ra, .Ta, .Ba, .Ta, .Mim],
    [.Waw, .Ghain, .Ra, .Ta, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Mim, .Alif, .Nun, .Ya],
    [.Hha, .Ta, .Ya],
    [.Jim, .Alif, .Alif],
    [.Alif, .Mim, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ghain, .Ra, .Kaf, .Mim],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ghain, .Ra, .Waw, .Ra]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 99 ∧ verseTotal .Arabic v0_13 = 9581 := ⟨rfl, rfl⟩

/-- 57:15 (Pym 64, 3979). -/
def v0_14 : VerseOf .Arabic := [
    [.Fa, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Waw, .Kha, .Dhal],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Fa, .Dal, .Ya, .Ha],
    [.Waw, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Alif, .Waw, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Ha, .Ya],
    [.Mim, .Waw, .Lam, .Alif, .Kaf, .Mim],
    [.Waw, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 64 ∧ verseTotal .Arabic v0_14 = 3979 := ⟨rfl, rfl⟩

/-- 57:16 (Pym 118, 8406). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ya, .Alif, .Nun],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Nun],
    [.Ta, .Kha, .Shin, .Ain],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Lam, .Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Mim, .Alif],
    [.Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Lam, .Alif],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Fa, .Tta, .Alif, .Lam],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Alif, .Mim, .Dal],
    [.Fa, .Qaf, .Seen, .Ta],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Waw, .Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 118 ∧ verseTotal .Arabic v0_15 = 8406 := ⟨rfl, rfl⟩

/-- 57:17 (Pym 55, 3409). -/
def v0_16 : VerseOf .Arabic := [
    [.Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Ta, .Ha, .Alif],
    [.Qaf, .Dal],
    [.Ba, .Ya, .Nun, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 55 ∧ verseTotal .Arabic v0_16 = 3409 := ⟨rfl, rfl⟩

/-- 57:18 (Pym 57, 5039). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Mim, .Sad, .Dal, .Qaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Sad, .Dal, .Qaf, .Alif, .Ta],
    [.Waw, .Alif, .Qaf, .Ra, .Dad, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ra, .Dad, .Alif],
    [.Hha, .Seen, .Nun, .Alif],
    [.Ya, .Dad, .Alif, .Ain, .Fa],
    [.Lam, .Ha, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 57 ∧ verseTotal .Arabic v0_17 = 5039 := ⟨rfl, rfl⟩

/-- 57:19 (Pym 105, 5582). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Sad, .Dal, .Ya, .Qaf, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Dal, .Alif, .Alif],
    [.Ain, .Nun, .Dal],
    [.Ra, .Ba, .Ha, .Mim],
    [.Lam, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Waw, .Nun, .Waw, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Waw, .Kaf, .Dhal, .Ba, .Waw, .Alif],
    [.Ba, .Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Hha, .Ya, .Mim]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 105 ∧ verseTotal .Arabic v0_18 = 5582 := ⟨rfl, rfl⟩

/-- 57:20 (Pym 180, 15500). -/
def v0_19 : VerseOf .Arabic := [
    [.Alif, .Ain, .Lam, .Mim, .Waw, .Alif],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Lam, .Ain, .Ba],
    [.Waw, .Lam, .Ha, .Waw],
    [.Waw, .Zay, .Ya, .Nun, .Ha],
    [.Waw, .Ta, .Fa, .Alif, .Kha, .Ra],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Ta, .Kaf, .Alif, .Tha, .Ra],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Mim, .Waw, .Alif, .Lam],
    [.Waw, .Alif, .Lam, .Alif, .Waw, .Lam, .Alif, .Dal],
    [.Kaf, .Mim, .Tha, .Lam],
    [.Ghain, .Ya, .Tha],
    [.Alif, .Ain, .Jim, .Ba],
    [.Alif, .Lam, .Kaf, .Fa, .Alif, .Ra],
    [.Nun, .Ba, .Alif, .Ta, .Ha],
    [.Tha, .Mim],
    [.Ya, .Ha, .Ya, .Jim],
    [.Fa, .Ta, .Ra, .Alif, .Ha],
    [.Mim, .Sad, .Fa, .Ra, .Alif],
    [.Tha, .Mim],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Hha, .Tta, .Alif, .Mim, .Alif],
    [.Waw, .Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Shin, .Dal, .Ya, .Dal],
    [.Waw, .Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Dad, .Waw, .Alif, .Nun],
    [.Waw, .Mim, .Alif],
    [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Alif, .Lam, .Alif],
    [.Mim, .Ta, .Alif, .Ain],
    [.Alif, .Lam, .Ghain, .Ra, .Waw, .Ra]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 180 ∧ verseTotal .Arabic v0_19 = 15500 := ⟨rfl, rfl⟩

/-- 57:21 (Pym 108, 12380). -/
def v0_20 : VerseOf .Arabic := [
    [.Seen, .Alif, .Ba, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Mim, .Nun],
    [.Ra, .Ba, .Kaf, .Mim],
    [.Waw, .Jim, .Nun, .Ha],
    [.Ain, .Ra, .Dad, .Ha, .Alif],
    [.Kaf, .Ain, .Ra, .Dad],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Ain, .Dal, .Ta],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Ta, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 108 ∧ verseTotal .Arabic v0_20 = 12380 := ⟨rfl, rfl⟩

/-- 57:22 (Pym 69, 4206). -/
def v0_21 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Sad, .Alif, .Ba],
    [.Mim, .Nun],
    [.Mim, .Sad, .Ya, .Ba, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Alif],
    [.Fa, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Alif, .Nun],
    [.Nun, .Ba, .Ra, .Alif, .Ha, .Alif],
    [.Alif, .Nun],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ya, .Ra]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 69 ∧ verseTotal .Arabic v0_21 = 4206 := ⟨rfl, rfl⟩

/-- 57:23 (Pym 58, 4618). -/
def v0_22 : VerseOf .Arabic := [
    [.Lam, .Kaf, .Ya, .Lam, .Alif],
    [.Ta, .Alif, .Seen, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Mim, .Alif],
    [.Fa, .Alif, .Ta, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ta, .Fa, .Ra, .Hha, .Waw, .Alif],
    [.Ba, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Hha, .Ba],
    [.Kaf, .Lam],
    [.Mim, .Kha, .Ta, .Alif, .Lam],
    [.Fa, .Kha, .Waw, .Ra]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 58 ∧ verseTotal .Arabic v0_22 = 4618 := ⟨rfl, rfl⟩

/-- 57:24 (Pym 56, 4543). -/
def v0_23 : VerseOf .Arabic := [
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ba, .Kha, .Lam, .Waw, .Nun],
    [.Waw, .Ya, .Alif, .Mim, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Ba, .Kha, .Lam],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Waw, .Lam],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Nun, .Ya],
    [.Alif, .Lam, .Hha, .Mim, .Ya, .Dal]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 56 ∧ verseTotal .Arabic v0_23 = 4543 := ⟨rfl, rfl⟩

/-- 57:25 (Pym 138, 6208). -/
def v0_24 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ra, .Seen, .Lam, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Mim, .Ain, .Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Waw, .Alif, .Lam, .Mim, .Ya, .Zay, .Alif, .Nun],
    [.Lam, .Ya, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Ba, .Alif, .Lam, .Qaf, .Seen, .Tta],
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Hha, .Dal, .Ya, .Dal],
    [.Fa, .Ya, .Ha],
    [.Ba, .Alif, .Seen],
    [.Shin, .Dal, .Ya, .Dal],
    [.Waw, .Mim, .Nun, .Alif, .Fa, .Ain],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Waw, .Lam, .Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Ya, .Nun, .Sad, .Ra, .Ha],
    [.Waw, .Ra, .Seen, .Lam, .Ha],
    [.Ba, .Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Waw, .Ya],
    [.Ain, .Zay, .Ya, .Zay]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 138 ∧ verseTotal .Arabic v0_24 = 6208 := ⟨rfl, rfl⟩

/-- 57:26 (Pym 74, 4804). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Nun, .Waw, .Hha, .Alif],
    [.Waw, .Alif, .Ba, .Ra, .Alif, .Ha, .Ya, .Mim],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Dhal, .Ra, .Ya, .Ta, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Nun, .Ba, .Waw, .Ha],
    [.Waw, .Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Ha, .Ta, .Dal],
    [.Waw, .Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 74 ∧ verseTotal .Arabic v0_25 = 4804 := ⟨rfl, rfl⟩

/-- 57:27 (Pym 191, 13713). -/
def v0_26 : VerseOf .Arabic := [
    [.Tha, .Mim],
    [.Qaf, .Fa, .Ya, .Nun, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Tha, .Alif, .Ra, .Ha, .Mim],
    [.Ba, .Ra, .Seen, .Lam, .Nun, .Alif],
    [.Waw, .Qaf, .Fa, .Ya, .Nun, .Alif],
    [.Ba, .Ain, .Ya, .Seen, .Ya],
    [.Alif, .Ba, .Nun],
    [.Mim, .Ra, .Ya, .Mim],
    [.Waw, .Alif, .Ta, .Ya, .Nun, .Alif, .Ha],
    [.Alif, .Lam, .Alif, .Nun, .Jim, .Ya, .Lam],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Ba, .Ain, .Waw, .Ha],
    [.Ra, .Alif, .Fa, .Ha],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Waw, .Ra, .Ha, .Ba, .Alif, .Nun, .Ya, .Ha],
    [.Alif, .Ba, .Ta, .Dal, .Ain, .Waw, .Ha, .Alif],
    [.Mim, .Alif],
    [.Kaf, .Ta, .Ba, .Nun, .Alif, .Ha, .Alif],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Alif],
    [.Alif, .Ba, .Ta, .Ghain, .Alif, .Alif],
    [.Ra, .Dad, .Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Mim, .Alif],
    [.Ra, .Ain, .Waw, .Ha, .Alif],
    [.Hha, .Qaf],
    [.Ra, .Ain, .Alif, .Ya, .Ta, .Ha, .Alif],
    [.Fa, .Alif, .Ta, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Nun, .Ha, .Mim],
    [.Alif, .Jim, .Ra, .Ha, .Mim],
    [.Waw, .Kaf, .Tha, .Ya, .Ra],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 191 ∧ verseTotal .Arabic v0_26 = 13713 := ⟨rfl, rfl⟩

/-- 57:28 (Pym 94, 7578). -/
def v0_27 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Ya, .Waw, .Ta, .Kaf, .Mim],
    [.Kaf, .Fa, .Lam, .Ya, .Nun],
    [.Mim, .Nun],
    [.Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Ya, .Jim, .Ain, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Nun, .Waw, .Ra, .Alif],
    [.Ta, .Mim, .Shin, .Waw, .Nun],
    [.Ba, .Ha],
    [.Waw, .Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 94 ∧ verseTotal .Arabic v0_27 = 7578 := ⟨rfl, rfl⟩

/-- 57:29 (Pym 85, 7283). -/
def v0_28 : VerseOf .Arabic := [
    [.Lam, .Ya, .Lam, .Alif],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Alif, .Lam, .Alif],
    [.Ya, .Qaf, .Dal, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Shin, .Ya, .Alif],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Ba, .Ya, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Waw, .Ta, .Ya, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Alif, .Lam, .Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 85 ∧ verseTotal .Arabic v0_28 = 7283 := ⟨rfl, rfl⟩
