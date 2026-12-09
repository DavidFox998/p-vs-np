/-!
# The Tapestry — Quran 059, part 1 of 1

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


/-- 59:1 (Pym 62, 3011). -/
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
    [.Waw, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 62 ∧ verseTotal .Arabic v0_0 = 3011 := ⟨rfl, rfl⟩

/-- 59:2 (Pym 185, 14586). -/
def v0_1 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Kha, .Ra, .Jim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Ha, .Mim],
    [.Lam, .Alif, .Waw, .Lam],
    [.Alif, .Lam, .Hha, .Shin, .Ra],
    [.Mim, .Alif],
    [.Zah, .Nun, .Nun, .Ta, .Mim],
    [.Alif, .Nun],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Waw, .Zah, .Nun, .Waw, .Alif],
    [.Alif, .Nun, .Ha, .Mim],
    [.Mim, .Alif, .Nun, .Ain, .Ta, .Ha, .Mim],
    [.Hha, .Sad, .Waw, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Ta, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Hha, .Ya, .Tha],
    [.Lam, .Mim],
    [.Ya, .Hha, .Ta, .Seen, .Ba, .Waw, .Alif],
    [.Waw, .Qaf, .Dhal, .Fa],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Alif, .Lam, .Ra, .Ain, .Ba],
    [.Ya, .Kha, .Ra, .Ba, .Waw, .Nun],
    [.Ba, .Ya, .Waw, .Ta, .Ha, .Mim],
    [.Ba, .Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Ya, .Dal, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Fa, .Alif, .Ain, .Ta, .Ba, .Ra, .Waw, .Alif],
    [.Ya, .Alif],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 185 ∧ verseTotal .Arabic v0_1 = 14586 := ⟨rfl, rfl⟩

/-- 59:3 (Pym 60, 3929). -/
def v0_2 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Ta, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Jim, .Lam, .Alif, .Alif],
    [.Lam, .Ain, .Dhal, .Ba, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Lam, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 60 ∧ verseTotal .Arabic v0_2 = 3929 := ⟨rfl, rfl⟩

/-- 59:4 (Pym 51, 2921). -/
def v0_3 : VerseOf .Arabic := [
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Shin, .Alif, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Shin, .Alif, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 51 ∧ verseTotal .Arabic v0_3 = 2921 := ⟨rfl, rfl⟩

/-- 59:5 (Pym 60, 4217). -/
def v0_4 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Qaf, .Tta, .Ain, .Ta, .Mim],
    [.Mim, .Nun],
    [.Lam, .Ya, .Nun, .Ha],
    [.Alif, .Waw],
    [.Ta, .Ra, .Kaf, .Ta, .Mim, .Waw, .Ha, .Alif],
    [.Qaf, .Alif, .Ya, .Mim, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Sad, .Waw, .Lam, .Ha, .Alif],
    [.Fa, .Ba, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Kha, .Zay, .Ya],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Ya, .Nun]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 60 ∧ verseTotal .Arabic v0_4 = 4217 := ⟨rfl, rfl⟩

/-- 59:6 (Pym 90, 4443). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Mim, .Alif],
    [.Alif, .Fa, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Fa, .Mim, .Alif],
    [.Alif, .Waw, .Jim, .Fa, .Ta, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Nun],
    [.Kha, .Ya, .Lam],
    [.Waw, .Lam, .Alif],
    [.Ra, .Kaf, .Alif, .Ba],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Lam, .Tta],
    [.Ra, .Seen, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 90 ∧ verseTotal .Arabic v0_5 = 4443 := ⟨rfl, rfl⟩

/-- 59:7 (Pym 166, 9347). -/
def v0_6 : VerseOf .Arabic := [
    [.Mim, .Alif],
    [.Alif, .Fa, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Ra, .Seen, .Waw, .Lam, .Ha],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Qaf, .Ra, .Ya],
    [.Fa, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Lam, .Dhal, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Ya, .Ta, .Alif, .Mim, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Ba, .Nun],
    [.Alif, .Lam, .Seen, .Ba, .Ya, .Lam],
    [.Kaf, .Ya],
    [.Lam, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Dal, .Waw, .Lam, .Ha],
    [.Ba, .Ya, .Nun],
    [.Alif, .Lam, .Alif, .Ghain, .Nun, .Ya, .Alif, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Mim, .Alif],
    [.Alif, .Ta, .Alif, .Kaf, .Mim],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Kha, .Dhal, .Waw, .Ha],
    [.Waw, .Mim, .Alif],
    [.Nun, .Ha, .Alif, .Kaf, .Mim],
    [.Ain, .Nun, .Ha],
    [.Fa, .Alif, .Nun, .Ta, .Ha, .Waw, .Alif],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Shin, .Dal, .Ya, .Dal],
    [.Alif, .Lam, .Ain, .Qaf, .Alif, .Ba]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 166 ∧ verseTotal .Arabic v0_6 = 9347 := ⟨rfl, rfl⟩

/-- 59:8 (Pym 98, 7641). -/
def v0_7 : VerseOf .Arabic := [
    [.Lam, .Lam, .Fa, .Qaf, .Ra, .Alif, .Alif],
    [.Alif, .Lam, .Mim, .Ha, .Alif, .Jim, .Ra, .Ya, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Mim, .Nun],
    [.Dal, .Ya, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Alif, .Mim, .Waw, .Alif, .Lam, .Ha, .Mim],
    [.Ya, .Ba, .Ta, .Ghain, .Waw, .Nun],
    [.Fa, .Dad, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Dad, .Waw, .Alif, .Nun, .Alif],
    [.Waw, .Ya, .Nun, .Sad, .Ra, .Waw, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Waw, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 98 ∧ verseTotal .Arabic v0_7 = 7641 := ⟨rfl, rfl⟩

/-- 59:9 (Pym 134, 6595). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Ba, .Waw, .Alif, .Waw, .Alif],
    [.Alif, .Lam, .Dal, .Alif, .Ra],
    [.Waw, .Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Ya, .Hha, .Ba, .Waw, .Nun],
    [.Mim, .Nun],
    [.Ha, .Alif, .Jim, .Ra],
    [.Alif, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Lam, .Alif],
    [.Ya, .Jim, .Dal, .Waw, .Nun],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Hha, .Alif, .Jim, .Ha],
    [.Mim, .Mim, .Alif],
    [.Alif, .Waw, .Ta, .Waw, .Alif],
    [.Waw, .Ya, .Waw, .Tha, .Ra, .Waw, .Nun],
    [.Ain, .Lam, .Ya],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Waw, .Lam, .Waw],
    [.Kaf, .Alif, .Nun],
    [.Ba, .Ha, .Mim],
    [.Kha, .Sad, .Alif, .Sad, .Ha],
    [.Waw, .Mim, .Nun],
    [.Ya, .Waw, .Qaf],
    [.Shin, .Hha],
    [.Nun, .Fa, .Seen, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 134 ∧ verseTotal .Arabic v0_8 = 6595 := ⟨rfl, rfl⟩

/-- 59:10 (Pym 106, 8364). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Jim, .Alif, .Alif, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal, .Ha, .Mim],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Ghain, .Fa, .Ra],
    [.Lam, .Nun, .Alif],
    [.Waw, .Lam, .Alif, .Kha, .Waw, .Alif, .Nun, .Nun, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Seen, .Ba, .Qaf, .Waw, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Alif, .Ya, .Mim, .Alif, .Nun],
    [.Waw, .Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam],
    [.Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Nun, .Alif],
    [.Ghain, .Lam, .Alif],
    [.Lam, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ra, .Ba, .Nun, .Alif],
    [.Alif, .Nun, .Kaf],
    [.Ra, .Alif, .Waw, .Fa],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 106 ∧ verseTotal .Arabic v0_9 = 8364 := ⟨rfl, rfl⟩

/-- 59:11 (Pym 129, 9998). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Nun, .Alif, .Fa, .Qaf, .Waw, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ha, .Lam],
    [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba],
    [.Lam, .Ya, .Nun],
    [.Alif, .Kha, .Ra, .Jim, .Ta, .Mim],
    [.Lam, .Nun, .Kha, .Ra, .Jim, .Nun],
    [.Mim, .Ain, .Kaf, .Mim],
    [.Waw, .Lam, .Alif],
    [.Nun, .Tta, .Ya, .Ain],
    [.Fa, .Ya, .Kaf, .Mim],
    [.Alif, .Hha, .Dal, .Alif],
    [.Alif, .Ba, .Dal, .Alif],
    [.Waw, .Alif, .Nun],
    [.Qaf, .Waw, .Ta, .Lam, .Ta, .Mim],
    [.Lam, .Nun, .Nun, .Sad, .Ra, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Shin, .Ha, .Dal],
    [.Alif, .Nun, .Ha, .Mim],
    [.Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 129 ∧ verseTotal .Arabic v0_10 = 9998 := ⟨rfl, rfl⟩

/-- 59:12 (Pym 73, 4906). -/
def v0_11 : VerseOf .Arabic := [
    [.Lam, .Ya, .Nun],
    [.Alif, .Kha, .Ra, .Jim, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Kha, .Ra, .Jim, .Waw, .Nun],
    [.Mim, .Ain, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Nun],
    [.Qaf, .Waw, .Ta, .Lam, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Nun],
    [.Nun, .Sad, .Ra, .Waw, .Ha, .Mim],
    [.Lam, .Ya, .Waw, .Lam, .Nun],
    [.Alif, .Lam, .Alif, .Dal, .Ba, .Alif, .Ra],
    [.Tha, .Mim],
    [.Lam, .Alif],
    [.Ya, .Nun, .Sad, .Ra, .Waw, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 73 ∧ verseTotal .Arabic v0_11 = 4906 := ⟨rfl, rfl⟩

/-- 59:13 (Pym 45, 2905). -/
def v0_12 : VerseOf .Arabic := [
    [.Lam, .Alif, .Nun, .Ta, .Mim],
    [.Alif, .Shin, .Dal],
    [.Ra, .Ha, .Ba, .Ha],
    [.Fa, .Ya],
    [.Sad, .Dal, .Waw, .Ra, .Ha, .Mim],
    [.Mim, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Fa, .Qaf, .Ha, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 45 ∧ verseTotal .Arabic v0_12 = 2905 := ⟨rfl, rfl⟩

/-- 59:14 (Pym 94, 5311). -/
def v0_13 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Qaf, .Alif, .Ta, .Lam, .Waw, .Nun, .Kaf, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Alif, .Lam, .Alif],
    [.Fa, .Ya],
    [.Qaf, .Ra, .Ya],
    [.Mim, .Hha, .Sad, .Nun, .Ha],
    [.Alif, .Waw],
    [.Mim, .Nun],
    [.Waw, .Ra, .Alif, .Alif],
    [.Jim, .Dal, .Ra],
    [.Ba, .Alif, .Seen, .Ha, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Shin, .Dal, .Ya, .Dal],
    [.Ta, .Hha, .Seen, .Ba, .Ha, .Mim],
    [.Jim, .Mim, .Ya, .Ain, .Alif],
    [.Waw, .Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Shin, .Ta, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Ba, .Alif, .Nun, .Ha, .Mim],
    [.Qaf, .Waw, .Mim],
    [.Lam, .Alif],
    [.Ya, .Ain, .Qaf, .Lam, .Waw, .Nun]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 94 ∧ verseTotal .Arabic v0_13 = 5311 := ⟨rfl, rfl⟩

/-- 59:15 (Pym 47, 4029). -/
def v0_14 : VerseOf .Arabic := [
    [.Kaf, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Qaf, .Ra, .Ya, .Ba, .Alif],
    [.Dhal, .Alif, .Qaf, .Waw, .Alif],
    [.Waw, .Ba, .Alif, .Lam],
    [.Alif, .Mim, .Ra, .Ha, .Mim],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 47 ∧ verseTotal .Arabic v0_14 = 4029 := ⟨rfl, rfl⟩

/-- 59:16 (Pym 68, 4555). -/
def v0_15 : VerseOf .Arabic := [
    [.Kaf, .Mim, .Tha, .Lam],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Alif, .Dhal],
    [.Qaf, .Alif, .Lam],
    [.Lam, .Lam, .Alif, .Nun, .Seen, .Alif, .Nun],
    [.Alif, .Kaf, .Fa, .Ra],
    [.Fa, .Lam, .Mim, .Alif],
    [.Kaf, .Fa, .Ra],
    [.Qaf, .Alif, .Lam],
    [.Alif, .Nun, .Ya],
    [.Ba, .Ra, .Ya, .Alif],
    [.Mim, .Nun, .Kaf],
    [.Alif, .Nun, .Ya],
    [.Alif, .Kha, .Alif, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Ba],
    [.Alif, .Lam, .Ain, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 68 ∧ verseTotal .Arabic v0_15 = 4555 := ⟨rfl, rfl⟩

/-- 59:17 (Pym 50, 3860). -/
def v0_16 : VerseOf .Arabic := [
    [.Fa, .Kaf, .Alif, .Nun],
    [.Ain, .Alif, .Qaf, .Ba, .Ta, .Ha, .Mim, .Alif],
    [.Alif, .Nun, .Ha, .Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Kha, .Alif, .Lam, .Dal, .Ya, .Nun],
    [.Fa, .Ya, .Ha, .Alif],
    [.Waw, .Dhal, .Lam, .Kaf],
    [.Jim, .Zay, .Alif, .Alif],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 50 ∧ verseTotal .Arabic v0_16 = 3860 := ⟨rfl, rfl⟩

/-- 59:18 (Pym 72, 7034). -/
def v0_17 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ta, .Nun, .Zah, .Ra],
    [.Nun, .Fa, .Seen],
    [.Mim, .Alif],
    [.Qaf, .Dal, .Mim, .Ta],
    [.Lam, .Ghain, .Dal],
    [.Waw, .Alif, .Ta, .Qaf, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 72 ∧ verseTotal .Arabic v0_17 = 7034 := ⟨rfl, rfl⟩

/-- 59:19 (Pym 51, 2427). -/
def v0_18 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ta, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Kaf, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Nun, .Seen, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Fa, .Alif, .Nun, .Seen, .Alif, .Ha, .Mim],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 51 ∧ verseTotal .Arabic v0_18 = 2427 := ⟨rfl, rfl⟩

/-- 59:20 (Pym 48, 1519). -/
def v0_19 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ya, .Seen, .Ta, .Waw, .Ya],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Alif, .Sad, .Hha, .Alif, .Ba],
    [.Alif, .Lam, .Jim, .Nun, .Ha],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Ya, .Zay, .Waw, .Nun]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 48 ∧ verseTotal .Arabic v0_19 = 1519 := ⟨rfl, rfl⟩

/-- 59:21 (Pym 84, 7931). -/
def v0_20 : VerseOf .Arabic := [
    [.Lam, .Waw],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Lam, .Qaf, .Ra, .Alif, .Nun],
    [.Ain, .Lam, .Ya],
    [.Jim, .Ba, .Lam],
    [.Lam, .Ra, .Alif, .Ya, .Ta, .Ha],
    [.Kha, .Alif, .Shin, .Ain, .Alif],
    [.Mim, .Ta, .Sad, .Dal, .Ain, .Alif],
    [.Mim, .Nun],
    [.Kha, .Shin, .Ya, .Ha],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ta, .Lam, .Kaf],
    [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam],
    [.Nun, .Dad, .Ra, .Ba, .Ha, .Alif],
    [.Lam, .Lam, .Nun, .Alif, .Seen],
    [.Lam, .Ain, .Lam, .Ha, .Mim],
    [.Ya, .Ta, .Fa, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 84 ∧ verseTotal .Arabic v0_20 = 7931 := ⟨rfl, rfl⟩

/-- 59:22 (Pym 51, 3093). -/
def v0_21 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Ain, .Alif, .Lam, .Mim],
    [.Alif, .Lam, .Ghain, .Ya, .Ba],
    [.Waw, .Alif, .Lam, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 51 ∧ verseTotal .Arabic v0_21 = 3093 := ⟨rfl, rfl⟩

/-- 59:23 (Pym 87, 3694). -/
def v0_22 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Lam, .Alif],
    [.Alif, .Lam, .Ha],
    [.Alif, .Lam, .Alif],
    [.Ha, .Waw],
    [.Alif, .Lam, .Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Qaf, .Dal, .Waw, .Seen],
    [.Alif, .Lam, .Seen, .Lam, .Alif, .Mim],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun],
    [.Alif, .Lam, .Mim, .Ha, .Ya, .Mim, .Nun],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Jim, .Ba, .Alif, .Ra],
    [.Alif, .Lam, .Mim, .Ta, .Kaf, .Ba, .Ra],
    [.Seen, .Ba, .Hha, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Mim, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 87 ∧ verseTotal .Arabic v0_22 = 3694 := ⟨rfl, rfl⟩

/-- 59:24 (Pym 78, 3852). -/
def v0_23 : VerseOf .Arabic := [
    [.Ha, .Waw],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Kha, .Alif, .Lam, .Qaf],
    [.Alif, .Lam, .Ba, .Alif, .Ra, .Ya],
    [.Alif, .Lam, .Mim, .Sad, .Waw, .Ra],
    [.Lam, .Ha],
    [.Alif, .Lam, .Alif, .Seen, .Mim, .Alif, .Alif],
    [.Alif, .Lam, .Hha, .Seen, .Nun, .Ya],
    [.Ya, .Seen, .Ba, .Hha],
    [.Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Ha, .Waw],
    [.Alif, .Lam, .Ain, .Zay, .Ya, .Zay],
    [.Alif, .Lam, .Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 78 ∧ verseTotal .Arabic v0_23 = 3852 := ⟨rfl, rfl⟩
