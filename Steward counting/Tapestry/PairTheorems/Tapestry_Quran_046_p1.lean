/-!
# The Tapestry — Quran 046, part 1 of 1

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


/-- 46:1 (Pym 21, 834). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Hha, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 21 ∧ verseTotal .Arabic v0_0 = 834 := ⟨rfl, rfl⟩

/-- 46:2 (Pym 29, 1341). -/
def v0_1 : VerseOf .Arabic := [
    [.Ta, .Nun, .Zay, .Ya, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 29 ∧ verseTotal .Arabic v0_1 = 1341 := ⟨rfl, rfl⟩

/-- 46:3 (Pym 72, 6256). -/
def v0_2 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Kha, .Lam, .Qaf, .Nun, .Alif],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif],
    [.Ba, .Ya, .Nun, .Ha, .Mim, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Jim, .Lam],
    [.Mim, .Seen, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ain, .Mim, .Alif],
    [.Alif, .Nun, .Dhal, .Ra, .Waw, .Alif],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 72 ∧ verseTotal .Arabic v0_2 = 6256 := ⟨rfl, rfl⟩

/-- 46:4 (Pym 106, 9292). -/
def v0_3 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Mim, .Alif],
    [.Ta, .Dal, .Ain, .Waw, .Nun],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Ra, .Waw, .Nun, .Ya],
    [.Mim, .Alif, .Dhal, .Alif],
    [.Kha, .Lam, .Qaf, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Alif, .Mim],
    [.Lam, .Ha, .Mim],
    [.Shin, .Ra, .Kaf],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Alif, .Ya, .Ta, .Waw, .Nun, .Ya],
    [.Ba, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Waw],
    [.Alif, .Tha, .Alif, .Ra, .Ha],
    [.Mim, .Nun],
    [.Ain, .Lam, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 106 ∧ verseTotal .Arabic v0_3 = 9292 := ⟨rfl, rfl⟩

/-- 46:5 (Pym 64, 3756). -/
def v0_4 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Alif, .Dad, .Lam],
    [.Mim, .Mim, .Nun],
    [.Ya, .Dal, .Ain, .Waw],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Jim, .Ya, .Ba],
    [.Lam, .Ha],
    [.Alif, .Lam, .Ya],
    [.Ya, .Waw, .Mim],
    [.Alif, .Lam, .Qaf, .Ya, .Alif, .Mim, .Ha],
    [.Waw, .Ha, .Mim],
    [.Ain, .Nun],
    [.Dal, .Ain, .Alif, .Ya, .Ha, .Mim],
    [.Ghain, .Alif, .Fa, .Lam, .Waw, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 64 ∧ verseTotal .Arabic v0_4 = 3756 := ⟨rfl, rfl⟩

/-- 46:6 (Pym 45, 2557). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Hha, .Shin, .Ra],
    [.Alif, .Lam, .Nun, .Alif, .Seen],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Alif, .Ain, .Dal, .Alif, .Alif],
    [.Waw, .Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ain, .Ba, .Alif, .Dal, .Ta, .Ha, .Mim],
    [.Kaf, .Alif, .Fa, .Ra, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 45 ∧ verseTotal .Arabic v0_5 = 2557 := ⟨rfl, rfl⟩

/-- 46:7 (Pym 59, 5223). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ta, .Ta, .Lam, .Ya],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Hha, .Qaf],
    [.Lam, .Mim, .Alif],
    [.Jim, .Alif, .Alif, .Ha, .Mim],
    [.Ha, .Dhal, .Alif],
    [.Seen, .Hha, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 59 ∧ verseTotal .Arabic v0_6 = 5223 := ⟨rfl, rfl⟩

/-- 46:8 (Pym 99, 7277). -/
def v0_7 : VerseOf .Arabic := [
    [.Alif, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Alif, .Ha],
    [.Qaf, .Lam],
    [.Alif, .Nun],
    [.Alif, .Fa, .Ta, .Ra, .Ya, .Ta, .Ha],
    [.Fa, .Lam, .Alif],
    [.Ta, .Mim, .Lam, .Kaf, .Waw, .Nun],
    [.Lam, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Ha, .Waw],
    [.Alif, .Ain, .Lam, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ta, .Fa, .Ya, .Dad, .Waw, .Nun],
    [.Fa, .Ya, .Ha],
    [.Kaf, .Fa, .Ya],
    [.Ba, .Ha],
    [.Shin, .Ha, .Ya, .Dal, .Alif],
    [.Ba, .Ya, .Nun, .Ya],
    [.Waw, .Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ghain, .Fa, .Waw, .Ra],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 99 ∧ verseTotal .Arabic v0_7 = 7277 := ⟨rfl, rfl⟩

/-- 46:9 (Pym 74, 3598). -/
def v0_8 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Mim, .Alif],
    [.Kaf, .Nun, .Ta],
    [.Ba, .Dal, .Ain, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Waw, .Mim, .Alif],
    [.Alif, .Dal, .Ra, .Ya],
    [.Mim, .Alif],
    [.Ya, .Fa, .Ain, .Lam],
    [.Ba, .Ya],
    [.Waw, .Lam, .Alif],
    [.Ba, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Alif, .Ta, .Ba, .Ain],
    [.Alif, .Lam, .Alif],
    [.Mim, .Alif],
    [.Ya, .Waw, .Hha, .Ya],
    [.Alif, .Lam, .Ya],
    [.Waw, .Mim, .Alif],
    [.Alif, .Nun, .Alif],
    [.Alif, .Lam, .Alif],
    [.Nun, .Dhal, .Ya, .Ra],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 74 ∧ verseTotal .Arabic v0_8 = 3598 := ⟨rfl, rfl⟩

/-- 46:10 (Pym 95, 6427). -/
def v0_9 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Ra, .Alif, .Ya, .Ta, .Mim],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Kaf, .Fa, .Ra, .Ta, .Mim],
    [.Ba, .Ha],
    [.Waw, .Shin, .Ha, .Dal],
    [.Shin, .Alif, .Ha, .Dal],
    [.Mim, .Nun],
    [.Ba, .Nun, .Ya],
    [.Alif, .Seen, .Ra, .Alif, .Ya, .Ya, .Lam],
    [.Ain, .Lam, .Ya],
    [.Mim, .Tha, .Lam, .Ha],
    [.Fa, .Alif, .Mim, .Nun],
    [.Waw, .Alif, .Seen, .Ta, .Kaf, .Ba, .Ra, .Ta, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Alif],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 95 ∧ verseTotal .Arabic v0_9 = 6427 := ⟨rfl, rfl⟩

/-- 46:11 (Pym 76, 5890). -/
def v0_10 : VerseOf .Arabic := [
    [.Waw, .Qaf, .Alif, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Kha, .Ya, .Ra, .Alif],
    [.Mim, .Alif],
    [.Seen, .Ba, .Qaf, .Waw, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Waw, .Alif, .Dhal],
    [.Lam, .Mim],
    [.Ya, .Ha, .Ta, .Dal, .Waw, .Alif],
    [.Ba, .Ha],
    [.Fa, .Seen, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Fa, .Kaf],
    [.Qaf, .Dal, .Ya, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 76 ∧ verseTotal .Arabic v0_10 = 5890 := ⟨rfl, rfl⟩

/-- 46:12 (Pym 75, 6462). -/
def v0_11 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Waw, .Seen, .Ya],
    [.Alif, .Mim, .Alif, .Mim, .Alif],
    [.Waw, .Ra, .Hha, .Mim, .Ha],
    [.Waw, .Ha, .Dhal, .Alif],
    [.Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Sad, .Dal, .Qaf],
    [.Lam, .Seen, .Alif, .Nun, .Alif],
    [.Ain, .Ra, .Ba, .Ya, .Alif],
    [.Lam, .Ya, .Nun, .Dhal, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Zah, .Lam, .Mim, .Waw, .Alif],
    [.Waw, .Ba, .Shin, .Ra, .Ya],
    [.Lam, .Lam, .Mim, .Hha, .Seen, .Nun, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 75 ∧ verseTotal .Arabic v0_11 = 6462 := ⟨rfl, rfl⟩

/-- 46:13 (Pym 52, 3613). -/
def v0_12 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Tha, .Mim],
    [.Alif, .Seen, .Ta, .Qaf, .Alif, .Mim, .Waw, .Alif],
    [.Fa, .Lam, .Alif],
    [.Kha, .Waw, .Fa],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ha, .Mim],
    [.Ya, .Hha, .Zay, .Nun, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 52 ∧ verseTotal .Arabic v0_12 = 3613 := ⟨rfl, rfl⟩

/-- 46:14 (Pym 43, 1388). -/
def v0_13 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Jim, .Zay, .Alif, .Alif],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 43 ∧ verseTotal .Arabic v0_13 = 1388 := ⟨rfl, rfl⟩

/-- 46:15 (Pym 193, 16214). -/
def v0_14 : VerseOf .Arabic := [
    [.Waw, .Waw, .Sad, .Ya, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Ba, .Waw, .Alif, .Lam, .Dal, .Ya, .Ha],
    [.Alif, .Hha, .Seen, .Alif, .Nun, .Alif],
    [.Hha, .Mim, .Lam, .Ta, .Ha],
    [.Alif, .Mim, .Ha],
    [.Kaf, .Ra, .Ha, .Alif],
    [.Waw, .Waw, .Dad, .Ain, .Ta, .Ha],
    [.Kaf, .Ra, .Ha, .Alif],
    [.Waw, .Hha, .Mim, .Lam, .Ha],
    [.Waw, .Fa, .Sad, .Alif, .Lam, .Ha],
    [.Tha, .Lam, .Alif, .Tha, .Waw, .Nun],
    [.Shin, .Ha, .Ra, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain],
    [.Alif, .Shin, .Dal, .Ha],
    [.Waw, .Ba, .Lam, .Ghain],
    [.Alif, .Ra, .Ba, .Ain, .Ya, .Nun],
    [.Seen, .Nun, .Ha],
    [.Qaf, .Alif, .Lam],
    [.Ra, .Ba],
    [.Alif, .Waw, .Zay, .Ain, .Nun, .Ya],
    [.Alif, .Nun],
    [.Alif, .Shin, .Kaf, .Ra],
    [.Nun, .Ain, .Mim, .Ta, .Kaf],
    [.Alif, .Lam, .Ta, .Ya],
    [.Alif, .Nun, .Ain, .Mim, .Ta],
    [.Ain, .Lam, .Ya],
    [.Waw, .Ain, .Lam, .Ya],
    [.Waw, .Alif, .Lam, .Dal, .Ya],
    [.Waw, .Alif, .Nun],
    [.Alif, .Ain, .Mim, .Lam],
    [.Sad, .Alif, .Lam, .Hha, .Alif],
    [.Ta, .Ra, .Dad, .Alif, .Ha],
    [.Waw, .Alif, .Sad, .Lam, .Hha],
    [.Lam, .Ya],
    [.Fa, .Ya],
    [.Dhal, .Ra, .Ya, .Ta, .Ya],
    [.Alif, .Nun, .Ya],
    [.Ta, .Ba, .Ta],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Waw, .Alif, .Nun, .Ya],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Seen, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 193 ∧ verseTotal .Arabic v0_14 = 16214 := ⟨rfl, rfl⟩

/-- 46:16 (Pym 81, 4582). -/
def v0_15 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Nun, .Ta, .Qaf, .Ba, .Lam],
    [.Ain, .Nun, .Ha, .Mim],
    [.Alif, .Hha, .Seen, .Nun],
    [.Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Nun, .Ta, .Jim, .Alif, .Waw, .Zay],
    [.Ain, .Nun],
    [.Seen, .Ya, .Ya, .Alif, .Ta, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Sad, .Dal, .Qaf],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 81 ∧ verseTotal .Arabic v0_15 = 4582 := ⟨rfl, rfl⟩

/-- 46:17 (Pym 113, 8361). -/
def v0_16 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Waw, .Alif, .Lam, .Dal, .Ya, .Ha],
    [.Alif, .Fa],
    [.Lam, .Kaf, .Mim, .Alif],
    [.Alif, .Ta, .Ain, .Dal, .Alif, .Nun, .Nun, .Ya],
    [.Alif, .Nun],
    [.Alif, .Kha, .Ra, .Jim],
    [.Waw, .Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Alif, .Lam, .Qaf, .Ra, .Waw, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ya],
    [.Waw, .Ha, .Mim, .Alif],
    [.Ya, .Seen, .Ta, .Ghain, .Ya, .Tha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Lam, .Kaf],
    [.Alif, .Mim, .Nun],
    [.Alif, .Nun],
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Hha, .Qaf],
    [.Fa, .Ya, .Qaf, .Waw, .Lam],
    [.Mim, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Seen, .Alif, .Tta, .Ya, .Ra],
    [.Alif, .Lam, .Alif, .Waw, .Lam, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 113 ∧ verseTotal .Arabic v0_16 = 8361 := ⟨rfl, rfl⟩

/-- 46:18 (Pym 66, 4277). -/
def v0_17 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Hha, .Qaf],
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
theorem v0_17_pair : verseCount .Arabic v0_17 = 66 ∧ verseTotal .Arabic v0_17 = 4277 := ⟨rfl, rfl⟩

/-- 46:19 (Pym 43, 2414). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Lam, .Kaf, .Lam],
    [.Dal, .Ra, .Jim, .Alif, .Ta],
    [.Mim, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Lam, .Ya, .Waw, .Fa, .Ya, .Ha, .Mim],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Waw, .Ha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Zah, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 43 ∧ verseTotal .Arabic v0_18 = 2414 := ⟨rfl, rfl⟩

/-- 46:20 (Pym 129, 13269). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Ain, .Ra, .Dad],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Dhal, .Ha, .Ba, .Ta, .Mim],
    [.Tta, .Ya, .Ba, .Alif, .Ta, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Hha, .Ya, .Alif, .Ta, .Kaf, .Mim],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Seen, .Ta, .Mim, .Ta, .Ain, .Ta, .Mim],
    [.Ba, .Ha, .Alif],
    [.Fa, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Ta, .Jim, .Zay, .Waw, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ha, .Waw, .Nun],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Seen, .Ta, .Kaf, .Ba, .Ra, .Waw, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Fa, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 129 ∧ verseTotal .Arabic v0_19 = 13269 := ⟨rfl, rfl⟩

/-- 46:21 (Pym 95, 10118). -/
def v0_20 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Kaf, .Ra],
    [.Alif, .Kha, .Alif],
    [.Ain, .Alif, .Dal],
    [.Alif, .Dhal],
    [.Alif, .Nun, .Dhal, .Ra],
    [.Qaf, .Waw, .Mim, .Ha],
    [.Ba, .Alif, .Lam, .Alif, .Hha, .Qaf, .Alif, .Fa],
    [.Waw, .Qaf, .Dal],
    [.Kha, .Lam, .Ta],
    [.Alif, .Lam, .Nun, .Dhal, .Ra],
    [.Mim, .Nun],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Waw, .Mim, .Nun],
    [.Kha, .Lam, .Fa, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ta, .Ain, .Ba, .Dal, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ya, .Waw, .Mim],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 95 ∧ verseTotal .Arabic v0_20 = 10118 := ⟨rfl, rfl⟩

/-- 46:22 (Pym 54, 3789). -/
def v0_21 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Jim, .Ya, .Ta, .Nun, .Alif],
    [.Lam, .Ta, .Alif, .Fa, .Kaf, .Nun, .Alif],
    [.Ain, .Nun],
    [.Alif, .Lam, .Ha, .Ta, .Nun, .Alif],
    [.Fa, .Alif, .Ta, .Nun, .Alif],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Dal, .Nun, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 54 ∧ verseTotal .Arabic v0_21 = 3789 := ⟨rfl, rfl⟩

/-- 46:23 (Pym 55, 3441). -/
def v0_22 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Ain, .Lam, .Mim],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Ba, .Lam, .Ghain, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Alif, .Ra, .Seen, .Lam, .Ta],
    [.Ba, .Ha],
    [.Waw, .Lam, .Kaf, .Nun, .Ya],
    [.Alif, .Ra, .Alif, .Kaf, .Mim],
    [.Qaf, .Waw, .Mim, .Alif],
    [.Ta, .Jim, .Ha, .Lam, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 55 ∧ verseTotal .Arabic v0_22 = 3441 := ⟨rfl, rfl⟩

/-- 46:24 (Pym 75, 7051). -/
def v0_23 : VerseOf .Arabic := [
    [.Fa, .Lam, .Mim, .Alif],
    [.Ra, .Alif, .Waw, .Ha],
    [.Ain, .Alif, .Ra, .Dad, .Alif],
    [.Mim, .Seen, .Ta, .Qaf, .Ba, .Lam],
    [.Alif, .Waw, .Dal, .Ya, .Ta, .Ha, .Mim],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Ain, .Alif, .Ra, .Dad],
    [.Mim, .Mim, .Tta, .Ra, .Nun, .Alif],
    [.Ba, .Lam],
    [.Ha, .Waw],
    [.Mim, .Alif],
    [.Alif, .Seen, .Ta, .Ain, .Jim, .Lam, .Ta, .Mim],
    [.Ba, .Ha],
    [.Ra, .Ya, .Hha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 75 ∧ verseTotal .Arabic v0_23 = 7051 := ⟨rfl, rfl⟩

/-- 46:25 (Pym 60, 3534). -/
def v0_24 : VerseOf .Arabic := [
    [.Ta, .Dal, .Mim, .Ra],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ba, .Alif, .Mim, .Ra],
    [.Ra, .Ba, .Ha, .Alif],
    [.Fa, .Alif, .Sad, .Ba, .Hha, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Ra, .Ya],
    [.Alif, .Lam, .Alif],
    [.Mim, .Seen, .Alif, .Kaf, .Nun, .Ha, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Nun, .Jim, .Zay, .Ya],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Mim, .Jim, .Ra, .Mim, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 60 ∧ verseTotal .Arabic v0_24 = 3534 := ⟨rfl, rfl⟩

/-- 46:26 (Pym 138, 6649). -/
def v0_25 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Mim, .Kaf, .Nun, .Alif, .Ha, .Mim],
    [.Fa, .Ya, .Mim, .Alif],
    [.Alif, .Nun],
    [.Mim, .Kaf, .Nun, .Alif, .Kaf, .Mim],
    [.Fa, .Ya, .Ha],
    [.Waw, .Jim, .Ain, .Lam, .Nun, .Alif],
    [.Lam, .Ha, .Mim],
    [.Seen, .Mim, .Ain, .Alif],
    [.Waw, .Alif, .Ba, .Sad, .Alif, .Ra, .Alif],
    [.Waw, .Alif, .Fa, .Ya, .Dal, .Ha],
    [.Fa, .Mim, .Alif],
    [.Alif, .Ghain, .Nun, .Ya],
    [.Ain, .Nun, .Ha, .Mim],
    [.Seen, .Mim, .Ain, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Alif, .Fa, .Ya, .Dal, .Ta, .Ha, .Mim],
    [.Mim, .Nun],
    [.Shin, .Ya, .Alif],
    [.Alif, .Dhal],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Jim, .Hha, .Dal, .Waw, .Nun],
    [.Ba, .Alif, .Ya, .Alif, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Hha, .Alif, .Qaf],
    [.Ba, .Ha, .Mim],
    [.Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Seen, .Ta, .Ha, .Zay, .Ya, .Waw, .Nun]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 138 ∧ verseTotal .Arabic v0_25 = 6649 := ⟨rfl, rfl⟩

/-- 46:27 (Pym 47, 2207). -/
def v0_26 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Ha, .Lam, .Kaf, .Nun, .Alif],
    [.Mim, .Alif],
    [.Hha, .Waw, .Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Waw, .Sad, .Ra, .Fa, .Nun, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 47 ∧ verseTotal .Arabic v0_26 = 2207 := ⟨rfl, rfl⟩

/-- 46:28 (Pym 73, 6449). -/
def v0_27 : VerseOf .Arabic := [
    [.Fa, .Lam, .Waw, .Lam, .Alif],
    [.Nun, .Sad, .Ra, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Ta, .Kha, .Dhal, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Qaf, .Ra, .Ba, .Alif, .Nun, .Alif],
    [.Alif, .Lam, .Ha, .Ha],
    [.Ba, .Lam],
    [.Dad, .Lam, .Waw, .Alif],
    [.Ain, .Nun, .Ha, .Mim],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Alif, .Fa, .Kaf, .Ha, .Mim],
    [.Waw, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Fa, .Ta, .Ra, .Waw, .Nun]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 73 ∧ verseTotal .Arabic v0_27 = 6449 := ⟨rfl, rfl⟩

/-- 46:29 (Pym 80, 6954). -/
def v0_28 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal],
    [.Sad, .Ra, .Fa, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf],
    [.Nun, .Fa, .Ra, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Jim, .Nun],
    [.Ya, .Seen, .Ta, .Mim, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Fa, .Lam, .Mim, .Alif],
    [.Hha, .Dad, .Ra, .Waw, .Ha],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Alif, .Nun, .Sad, .Ta, .Waw, .Alif],
    [.Fa, .Lam, .Mim, .Alif],
    [.Qaf, .Dad, .Ya],
    [.Waw, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Qaf, .Waw, .Mim, .Ha, .Mim],
    [.Mim, .Nun, .Dhal, .Ra, .Ya, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 80 ∧ verseTotal .Arabic v0_28 = 6954 := ⟨rfl, rfl⟩

/-- 46:30 (Pym 78, 3035). -/
def v0_29 : VerseOf .Arabic := [
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim, .Nun, .Alif],
    [.Alif, .Nun, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Kaf, .Ta, .Alif, .Ba, .Alif],
    [.Alif, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Mim, .Waw, .Seen, .Ya],
    [.Mim, .Sad, .Dal, .Qaf, .Alif],
    [.Lam, .Mim, .Alif],
    [.Ba, .Ya, .Nun],
    [.Ya, .Dal, .Ya, .Ha],
    [.Ya, .Ha, .Dal, .Ya],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Alif, .Lam, .Ya],
    [.Tta, .Ra, .Ya, .Qaf],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 78 ∧ verseTotal .Arabic v0_29 = 3035 := ⟨rfl, rfl⟩

/-- 46:31 (Pym 60, 4004). -/
def v0_30 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Qaf, .Waw, .Mim, .Nun, .Alif],
    [.Alif, .Jim, .Ya, .Ba, .Waw, .Alif],
    [.Dal, .Alif, .Ain, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Ha],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Dhal, .Nun, .Waw, .Ba, .Kaf, .Mim],
    [.Waw, .Ya, .Jim, .Ra, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_30_pair : verseCount .Arabic v0_30 = 60 ∧ verseTotal .Arabic v0_30 = 4004 := ⟨rfl, rfl⟩

/-- 46:32 (Pym 65, 3182). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Lam, .Alif],
    [.Ya, .Jim, .Ba],
    [.Dal, .Alif, .Ain, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Lam, .Ya, .Seen],
    [.Ba, .Mim, .Ain, .Jim, .Zay],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Ya, .Seen],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Dal, .Waw, .Nun, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Alif, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Fa, .Ya],
    [.Dad, .Lam, .Alif, .Lam],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 65 ∧ verseTotal .Arabic v0_31 = 3182 := ⟨rfl, rfl⟩

/-- 46:33 (Pym 85, 6288). -/
def v0_32 : VerseOf .Arabic := [
    [.Alif, .Waw, .Lam, .Mim],
    [.Ya, .Ra, .Waw, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Lam, .Mim],
    [.Ya, .Ain, .Ya],
    [.Ba, .Kha, .Lam, .Qaf, .Ha, .Nun],
    [.Ba, .Qaf, .Alif, .Dal, .Ra],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun],
    [.Ya, .Hha, .Ya, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Ta, .Ya],
    [.Ba, .Lam, .Ya],
    [.Alif, .Nun, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_32_pair : verseCount .Arabic v0_32 = 85 ∧ verseTotal .Arabic v0_32 = 6288 := ⟨rfl, rfl⟩

/-- 46:34 (Pym 79, 7156). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Ain, .Ra, .Dad],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Alif, .Lam, .Ya, .Seen],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Alif, .Lam, .Hha, .Qaf],
    [.Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ba, .Lam, .Ya],
    [.Waw, .Ra, .Ba, .Nun, .Alif],
    [.Qaf, .Alif, .Lam],
    [.Fa, .Dhal, .Waw, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Kaf, .Fa, .Ra, .Waw, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 79 ∧ verseTotal .Arabic v0_33 = 7156 := ⟨rfl, rfl⟩

/-- 46:35 (Pym 107, 5911). -/
def v0_34 : VerseOf .Arabic := [
    [.Fa, .Alif, .Sad, .Ba, .Ra],
    [.Kaf, .Mim, .Alif],
    [.Sad, .Ba, .Ra],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Ra, .Seen, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ta, .Seen, .Ta, .Ain, .Jim, .Lam],
    [.Lam, .Ha, .Mim],
    [.Kaf, .Alif, .Nun, .Ha, .Mim],
    [.Ya, .Waw, .Mim],
    [.Ya, .Ra, .Waw, .Nun],
    [.Mim, .Alif],
    [.Ya, .Waw, .Ain, .Dal, .Waw, .Nun],
    [.Lam, .Mim],
    [.Ya, .Lam, .Ba, .Tha, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Seen, .Alif, .Ain, .Ha],
    [.Mim, .Nun],
    [.Nun, .Ha, .Alif, .Ra],
    [.Ba, .Lam, .Alif, .Ghain],
    [.Fa, .Ha, .Lam],
    [.Ya, .Ha, .Lam, .Kaf],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Qaf, .Waw, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_34_pair : verseCount .Arabic v0_34 = 107 ∧ verseTotal .Arabic v0_34 = 5911 := ⟨rfl, rfl⟩
