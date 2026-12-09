/-!
# The Tapestry — Quran 024, part 1 of 1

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


/-- 24:1 (Pym 70, 5027). -/
def v0_0 : VerseOf .Arabic := [
    [.Ba, .Seen, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Ra, .Hha, .Mim, .Nun],
    [.Alif, .Lam, .Ra, .Hha, .Ya, .Mim],
    [.Seen, .Waw, .Ra, .Ha],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif, .Ha, .Alif],
    [.Waw, .Fa, .Ra, .Dad, .Nun, .Alif, .Ha, .Alif],
    [.Waw, .Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Ya, .Alif, .Ta],
    [.Ba, .Ya, .Nun, .Alif, .Ta],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_0_pair : verseCount .Arabic v0_0 = 70 ∧ verseTotal .Arabic v0_0 = 5027 := ⟨rfl, rfl⟩

/-- 24:2 (Pym 122, 6691). -/
def v0_1 : VerseOf .Arabic := [
    [.Alif, .Lam, .Zay, .Alif, .Nun, .Ya, .Ha],
    [.Waw, .Alif, .Lam, .Zay, .Alif, .Nun, .Ya],
    [.Fa, .Alif, .Jim, .Lam, .Dal, .Waw, .Alif],
    [.Kaf, .Lam],
    [.Waw, .Alif, .Hha, .Dal],
    [.Mim, .Nun, .Ha, .Mim, .Alif],
    [.Mim, .Alif, .Ya, .Ha],
    [.Jim, .Lam, .Dal, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Alif, .Kha, .Dhal, .Kaf, .Mim],
    [.Ba, .Ha, .Mim, .Alif],
    [.Ra, .Alif, .Fa, .Ha],
    [.Fa, .Ya],
    [.Dal, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Ta, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Ya, .Waw, .Mim],
    [.Alif, .Lam, .Alif, .Kha, .Ra],
    [.Waw, .Lam, .Ya, .Shin, .Ha, .Dal],
    [.Ain, .Dhal, .Alif, .Ba, .Ha, .Mim, .Alif],
    [.Tta, .Alif, .Ya, .Fa, .Ha],
    [.Mim, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_1_pair : verseCount .Arabic v0_1 = 122 ∧ verseTotal .Arabic v0_1 = 6691 := ⟨rfl, rfl⟩

/-- 24:3 (Pym 73, 3128). -/
def v0_2 : VerseOf .Arabic := [
    [.Alif, .Lam, .Zay, .Alif, .Nun, .Ya],
    [.Lam, .Alif],
    [.Ya, .Nun, .Kaf, .Hha],
    [.Alif, .Lam, .Alif],
    [.Zay, .Alif, .Nun, .Ya, .Ha],
    [.Alif, .Waw],
    [.Mim, .Shin, .Ra, .Kaf, .Ha],
    [.Waw, .Alif, .Lam, .Zay, .Alif, .Nun, .Ya, .Ha],
    [.Lam, .Alif],
    [.Ya, .Nun, .Kaf, .Hha, .Ha, .Alif],
    [.Alif, .Lam, .Alif],
    [.Zay, .Alif, .Nun],
    [.Alif, .Waw],
    [.Mim, .Shin, .Ra, .Kaf],
    [.Waw, .Hha, .Ra, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_2_pair : verseCount .Arabic v0_2 = 73 ∧ verseTotal .Arabic v0_2 = 3128 := ⟨rfl, rfl⟩

/-- 24:4 (Pym 94, 5624). -/
def v0_3 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ra, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Sad, .Nun, .Alif, .Ta],
    [.Tha, .Mim],
    [.Lam, .Mim],
    [.Ya, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Alif, .Ra, .Ba, .Ain, .Ha],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Fa, .Alif, .Jim, .Lam, .Dal, .Waw, .Ha, .Mim],
    [.Tha, .Mim, .Alif, .Nun, .Ya, .Nun],
    [.Jim, .Lam, .Dal, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ta, .Qaf, .Ba, .Lam, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Shin, .Ha, .Alif, .Dal, .Ha],
    [.Alif, .Ba, .Dal, .Alif],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_3_pair : verseCount .Arabic v0_3 = 94 ∧ verseTotal .Arabic v0_3 = 5624 := ⟨rfl, rfl⟩

/-- 24:5 (Pym 43, 4032). -/
def v0_4 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ta, .Alif, .Ba, .Waw, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Alif, .Sad, .Lam, .Hha, .Waw, .Alif],
    [.Fa, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_4_pair : verseCount .Arabic v0_4 = 43 ∧ verseTotal .Arabic v0_4 = 4032 := ⟨rfl, rfl⟩

/-- 24:6 (Pym 81, 3943). -/
def v0_5 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ra, .Mim, .Waw, .Nun],
    [.Alif, .Zay, .Waw, .Alif, .Jim, .Ha, .Mim],
    [.Waw, .Lam, .Mim],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha, .Mim],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Fa, .Shin, .Ha, .Alif, .Dal, .Ha],
    [.Alif, .Hha, .Dal, .Ha, .Mim],
    [.Alif, .Ra, .Ba, .Ain],
    [.Shin, .Ha, .Alif, .Dal, .Alif, .Ta],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_5_pair : verseCount .Arabic v0_5 = 81 ∧ verseTotal .Arabic v0_5 = 3943 := ⟨rfl, rfl⟩

/-- 24:7 (Pym 37, 2551). -/
def v0_6 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Kha, .Alif, .Mim, .Seen, .Ha],
    [.Alif, .Nun],
    [.Lam, .Ain, .Nun, .Ta],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_6_pair : verseCount .Arabic v0_6 = 37 ∧ verseTotal .Arabic v0_6 = 2551 := ⟨rfl, rfl⟩

/-- 24:8 (Pym 50, 3953). -/
def v0_7 : VerseOf .Arabic := [
    [.Waw, .Ya, .Dal, .Ra, .Alif],
    [.Ain, .Nun, .Ha, .Alif],
    [.Alif, .Lam, .Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Nun],
    [.Ta, .Shin, .Ha, .Dal],
    [.Alif, .Ra, .Ba, .Ain],
    [.Shin, .Ha, .Alif, .Dal, .Alif, .Ta],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun, .Ha],
    [.Lam, .Mim, .Nun],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Ya, .Nun]
  ]
theorem v0_7_pair : verseCount .Arabic v0_7 = 50 ∧ verseTotal .Arabic v0_7 = 3953 := ⟨rfl, rfl⟩

/-- 24:9 (Pym 37, 3276). -/
def v0_8 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Kha, .Alif, .Mim, .Seen, .Ha],
    [.Alif, .Nun],
    [.Ghain, .Dad, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Alif, .Nun],
    [.Mim, .Nun],
    [.Alif, .Lam, .Sad, .Alif, .Dal, .Qaf, .Ya, .Nun]
  ]
theorem v0_8_pair : verseCount .Arabic v0_8 = 37 ∧ verseTotal .Arabic v0_8 = 3276 := ⟨rfl, rfl⟩

/-- 24:10 (Pym 38, 2488). -/
def v0_9 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ta, .Waw, .Alif, .Ba],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_9_pair : verseCount .Arabic v0_9 = 38 ∧ verseTotal .Arabic v0_9 = 2488 := ⟨rfl, rfl⟩

/-- 24:11 (Pym 102, 8386). -/
def v0_10 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Jim, .Alif, .Alif, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Alif, .Fa, .Kaf],
    [.Ain, .Sad, .Ba, .Ha],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Lam, .Alif],
    [.Ta, .Hha, .Seen, .Ba, .Waw, .Ha],
    [.Shin, .Ra, .Alif],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Lam],
    [.Ha, .Waw],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Kaf, .Lam],
    [.Alif, .Mim, .Ra, .Ya],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Alif],
    [.Alif, .Kaf, .Ta, .Seen, .Ba],
    [.Mim, .Nun],
    [.Alif, .Lam, .Alif, .Tha, .Mim],
    [.Waw, .Alif, .Lam, .Dhal, .Ya],
    [.Ta, .Waw, .Lam, .Ya],
    [.Kaf, .Ba, .Ra, .Ha],
    [.Mim, .Nun, .Ha, .Mim],
    [.Lam, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_10_pair : verseCount .Arabic v0_10 = 102 ∧ verseTotal .Arabic v0_10 = 8386 := ⟨rfl, rfl⟩

/-- 24:12 (Pym 59, 5238). -/
def v0_11 : VerseOf .Arabic := [
    [.Lam, .Waw, .Lam, .Alif],
    [.Alif, .Dhal],
    [.Seen, .Mim, .Ain, .Ta, .Mim, .Waw, .Ha],
    [.Zah, .Nun],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Ba, .Alif, .Nun, .Fa, .Seen, .Ha, .Mim],
    [.Kha, .Ya, .Ra, .Alif],
    [.Waw, .Qaf, .Alif, .Lam, .Waw, .Alif],
    [.Ha, .Dhal, .Alif],
    [.Alif, .Fa, .Kaf],
    [.Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_11_pair : verseCount .Arabic v0_11 = 59 ∧ verseTotal .Arabic v0_11 = 5238 := ⟨rfl, rfl⟩

/-- 24:13 (Pym 65, 3590). -/
def v0_12 : VerseOf .Arabic := [
    [.Lam, .Waw, .Lam, .Alif],
    [.Jim, .Alif, .Alif, .Waw, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Ba, .Alif, .Ra, .Ba, .Ain, .Ha],
    [.Shin, .Ha, .Dal, .Alif, .Alif],
    [.Fa, .Alif, .Dhal],
    [.Lam, .Mim],
    [.Ya, .Alif, .Ta, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Shin, .Ha, .Dal, .Alif, .Alif],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Mim],
    [.Alif, .Lam, .Kaf, .Alif, .Dhal, .Ba, .Waw, .Nun]
  ]
theorem v0_12_pair : verseCount .Arabic v0_12 = 65 ∧ verseTotal .Arabic v0_12 = 3590 := ⟨rfl, rfl⟩

/-- 24:14 (Pym 63, 6437). -/
def v0_13 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Lam, .Mim, .Seen, .Kaf, .Mim],
    [.Fa, .Ya],
    [.Mim, .Alif],
    [.Alif, .Fa, .Dad, .Ta, .Mim],
    [.Fa, .Ya, .Ha],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_13_pair : verseCount .Arabic v0_13 = 63 ∧ verseTotal .Arabic v0_13 = 6437 := ⟨rfl, rfl⟩

/-- 24:15 (Pym 70, 4856). -/
def v0_14 : VerseOf .Arabic := [
    [.Alif, .Dhal],
    [.Ta, .Lam, .Qaf, .Waw, .Nun, .Ha],
    [.Ba, .Alif, .Lam, .Seen, .Nun, .Ta, .Kaf, .Mim],
    [.Waw, .Ta, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Ba, .Alif, .Fa, .Waw, .Alif, .Ha, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Lam, .Ya, .Seen],
    [.Lam, .Kaf, .Mim],
    [.Ba, .Ha],
    [.Ain, .Lam, .Mim],
    [.Waw, .Ta, .Hha, .Seen, .Ba, .Waw, .Nun, .Ha],
    [.Ha, .Ya, .Nun, .Alif],
    [.Waw, .Ha, .Waw],
    [.Ain, .Nun, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_14_pair : verseCount .Arabic v0_14 = 70 ∧ verseTotal .Arabic v0_14 = 4856 := ⟨rfl, rfl⟩

/-- 24:16 (Pym 56, 5797). -/
def v0_15 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Alif, .Dhal],
    [.Seen, .Mim, .Ain, .Ta, .Mim, .Waw, .Ha],
    [.Qaf, .Lam, .Ta, .Mim],
    [.Mim, .Alif],
    [.Ya, .Kaf, .Waw, .Nun],
    [.Lam, .Nun, .Alif],
    [.Alif, .Nun],
    [.Nun, .Ta, .Kaf, .Lam, .Mim],
    [.Ba, .Ha, .Dhal, .Alif],
    [.Seen, .Ba, .Hha, .Alif, .Nun, .Kaf],
    [.Ha, .Dhal, .Alif],
    [.Ba, .Ha, .Ta, .Alif, .Nun],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_15_pair : verseCount .Arabic v0_15 = 56 ∧ verseTotal .Arabic v0_15 = 5797 := ⟨rfl, rfl⟩

/-- 24:17 (Pym 38, 3014). -/
def v0_16 : VerseOf .Arabic := [
    [.Ya, .Ain, .Zah, .Kaf, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ta, .Ain, .Waw, .Dal, .Waw, .Alif],
    [.Lam, .Mim, .Tha, .Lam, .Ha],
    [.Alif, .Ba, .Dal, .Alif],
    [.Alif, .Nun],
    [.Kaf, .Nun, .Ta, .Mim],
    [.Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_16_pair : verseCount .Arabic v0_16 = 38 ∧ verseTotal .Arabic v0_16 = 3014 := ⟨rfl, rfl⟩

/-- 24:18 (Pym 31, 977). -/
def v0_17 : VerseOf .Arabic := [
    [.Waw, .Ya, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_17_pair : verseCount .Arabic v0_17 = 31 ∧ verseTotal .Arabic v0_17 = 977 := ⟨rfl, rfl⟩

/-- 24:19 (Pym 85, 6457). -/
def v0_18 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ta, .Shin, .Ya, .Ain],
    [.Alif, .Lam, .Fa, .Alif, .Hha, .Shin, .Ha],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Waw, .Alif, .Nun, .Ta, .Mim],
    [.Lam, .Alif],
    [.Ta, .Ain, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_18_pair : verseCount .Arabic v0_18 = 85 ∧ verseTotal .Arabic v0_18 = 6457 := ⟨rfl, rfl⟩

/-- 24:20 (Pym 38, 2546). -/
def v0_19 : VerseOf .Arabic := [
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Waw, .Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ra, .Alif, .Waw, .Fa],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_19_pair : verseCount .Arabic v0_19 = 38 ∧ verseTotal .Arabic v0_19 = 2546 := ⟨rfl, rfl⟩

/-- 24:21 (Pym 150, 9636). -/
def v0_20 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Ta, .Ba, .Ain, .Waw, .Alif],
    [.Kha, .Tta, .Waw, .Alif, .Ta],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Waw, .Mim, .Nun],
    [.Ya, .Ta, .Ba, .Ain],
    [.Kha, .Tta, .Waw, .Alif, .Ta],
    [.Alif, .Lam, .Shin, .Ya, .Tta, .Alif, .Nun],
    [.Fa, .Alif, .Nun, .Ha],
    [.Ya, .Alif, .Mim, .Ra],
    [.Ba, .Alif, .Lam, .Fa, .Hha, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Mim, .Nun, .Kaf, .Ra],
    [.Waw, .Lam, .Waw, .Lam, .Alif],
    [.Fa, .Dad, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Waw, .Ra, .Hha, .Mim, .Ta, .Ha],
    [.Mim, .Alif],
    [.Zay, .Kaf, .Ya],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Mim, .Nun],
    [.Alif, .Hha, .Dal],
    [.Alif, .Ba, .Dal, .Alif],
    [.Waw, .Lam, .Kaf, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Zay, .Kaf, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_20_pair : verseCount .Arabic v0_20 = 150 ∧ verseTotal .Arabic v0_20 = 9636 := ⟨rfl, rfl⟩

/-- 24:22 (Pym 121, 7515). -/
def v0_21 : VerseOf .Arabic := [
    [.Waw, .Lam, .Alif],
    [.Ya, .Alif, .Ta, .Lam],
    [.Alif, .Waw, .Lam, .Waw],
    [.Alif, .Lam, .Fa, .Dad, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Seen, .Ain, .Ha],
    [.Alif, .Nun],
    [.Ya, .Waw, .Ta, .Waw, .Alif],
    [.Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Qaf, .Ra, .Ba, .Ya],
    [.Waw, .Alif, .Lam, .Mim, .Seen, .Alif, .Kaf, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Mim, .Ha, .Alif, .Jim, .Ra, .Ya, .Nun],
    [.Fa, .Ya],
    [.Seen, .Ba, .Ya, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Lam, .Ya, .Ain, .Fa, .Waw, .Alif],
    [.Waw, .Lam, .Ya, .Sad, .Fa, .Hha, .Waw, .Alif],
    [.Alif, .Lam, .Alif],
    [.Ta, .Hha, .Ba, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Ghain, .Fa, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_21_pair : verseCount .Arabic v0_21 = 121 ∧ verseTotal .Arabic v0_21 = 7515 := ⟨rfl, rfl⟩

/-- 24:23 (Pym 68, 6939). -/
def v0_22 : VerseOf .Arabic := [
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ra, .Mim, .Waw, .Nun],
    [.Alif, .Lam, .Mim, .Hha, .Sad, .Nun, .Alif, .Ta],
    [.Alif, .Lam, .Ghain, .Alif, .Fa, .Lam, .Alif, .Ta],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta],
    [.Lam, .Ain, .Nun, .Waw, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif],
    [.Waw, .Alif, .Lam, .Alif, .Kha, .Ra, .Ha],
    [.Waw, .Lam, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Ain, .Zah, .Ya, .Mim]
  ]
theorem v0_22_pair : verseCount .Arabic v0_22 = 68 ∧ verseTotal .Arabic v0_22 = 6939 := ⟨rfl, rfl⟩

/-- 24:24 (Pym 47, 2194). -/
def v0_23 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim],
    [.Ta, .Shin, .Ha, .Dal],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Seen, .Nun, .Ta, .Ha, .Mim],
    [.Waw, .Alif, .Ya, .Dal, .Ya, .Ha, .Mim],
    [.Waw, .Alif, .Ra, .Jim, .Lam, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Ya, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_23_pair : verseCount .Arabic v0_23 = 47 ∧ verseTotal .Arabic v0_23 = 2194 := ⟨rfl, rfl⟩

/-- 24:25 (Pym 49, 1843). -/
def v0_24 : VerseOf .Arabic := [
    [.Ya, .Waw, .Mim, .Ya, .Dhal],
    [.Ya, .Waw, .Fa, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Waw, .Ya, .Ain, .Lam, .Mim, .Waw, .Nun],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ha, .Waw],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_24_pair : verseCount .Arabic v0_24 = 49 ∧ verseTotal .Arabic v0_24 = 1843 := ⟨rfl, rfl⟩

/-- 24:26 (Pym 99, 9382). -/
def v0_25 : VerseOf .Arabic := [
    [.Alif, .Lam, .Kha, .Ba, .Ya, .Tha, .Alif, .Ta],
    [.Lam, .Lam, .Kha, .Ba, .Ya, .Tha, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Kha, .Ba, .Ya, .Tha, .Waw, .Nun],
    [.Lam, .Lam, .Kha, .Ba, .Ya, .Tha, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Lam, .Lam, .Tta, .Ya, .Ba, .Ya, .Nun],
    [.Waw, .Alif, .Lam, .Tta, .Ya, .Ba, .Waw, .Nun],
    [.Lam, .Lam, .Tta, .Ya, .Ba, .Alif, .Ta],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Mim, .Ba, .Ra, .Alif, .Waw, .Nun],
    [.Mim, .Mim, .Alif],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Lam, .Ha, .Mim],
    [.Mim, .Ghain, .Fa, .Ra, .Ha],
    [.Waw, .Ra, .Zay, .Qaf],
    [.Kaf, .Ra, .Ya, .Mim]
  ]
theorem v0_25_pair : verseCount .Arabic v0_25 = 99 ∧ verseTotal .Arabic v0_25 = 9382 := ⟨rfl, rfl⟩

/-- 24:27 (Pym 85, 9443). -/
def v0_26 : VerseOf .Arabic := [
    [.Ya, .Alif],
    [.Alif, .Ya, .Ha, .Alif],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Lam, .Alif],
    [.Ta, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ba, .Ya, .Waw, .Ta, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Ba, .Ya, .Waw, .Ta, .Kaf, .Mim],
    [.Hha, .Ta, .Ya],
    [.Ta, .Seen, .Ta, .Alif, .Nun, .Seen, .Waw, .Alif],
    [.Waw, .Ta, .Seen, .Lam, .Mim, .Waw, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ha, .Lam, .Ha, .Alif],
    [.Dhal, .Lam, .Kaf, .Mim],
    [.Kha, .Ya, .Ra],
    [.Lam, .Kaf, .Mim],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Dhal, .Kaf, .Ra, .Waw, .Nun]
  ]
theorem v0_26_pair : verseCount .Arabic v0_26 = 85 ∧ verseTotal .Arabic v0_26 = 9443 := ⟨rfl, rfl⟩

/-- 24:28 (Pym 87, 5085). -/
def v0_27 : VerseOf .Arabic := [
    [.Fa, .Alif, .Nun],
    [.Lam, .Mim],
    [.Ta, .Jim, .Dal, .Waw, .Alif],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Hha, .Dal, .Alif],
    [.Fa, .Lam, .Alif],
    [.Ta, .Dal, .Kha, .Lam, .Waw, .Ha, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Waw, .Dhal, .Nun],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Nun],
    [.Qaf, .Ya, .Lam],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ra, .Jim, .Ain, .Waw, .Alif],
    [.Fa, .Alif, .Ra, .Jim, .Ain, .Waw, .Alif],
    [.Ha, .Waw],
    [.Alif, .Zay, .Kaf, .Ya],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_27_pair : verseCount .Arabic v0_27 = 87 ∧ verseTotal .Arabic v0_27 = 5085 := ⟨rfl, rfl⟩

/-- 24:29 (Pym 70, 5619). -/
def v0_28 : VerseOf .Arabic := [
    [.Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Jim, .Nun, .Alif, .Hha],
    [.Alif, .Nun],
    [.Ta, .Dal, .Kha, .Lam, .Waw, .Alif],
    [.Ba, .Ya, .Waw, .Ta, .Alif],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Seen, .Kaf, .Waw, .Nun, .Ha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Ta, .Alif, .Ain],
    [.Lam, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Ta, .Ba, .Dal, .Waw, .Nun],
    [.Waw, .Mim, .Alif],
    [.Ta, .Kaf, .Ta, .Mim, .Waw, .Nun]
  ]
theorem v0_28_pair : verseCount .Arabic v0_28 = 70 ∧ verseTotal .Arabic v0_28 = 5619 := ⟨rfl, rfl⟩

/-- 24:30 (Pym 66, 6088). -/
def v0_29 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Ya, .Ghain, .Dad, .Waw, .Alif],
    [.Mim, .Nun],
    [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Mim],
    [.Waw, .Ya, .Hha, .Fa, .Zah, .Waw, .Alif],
    [.Fa, .Ra, .Waw, .Jim, .Ha, .Mim],
    [.Dhal, .Lam, .Kaf],
    [.Alif, .Zay, .Kaf, .Ya],
    [.Lam, .Ha, .Mim],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ya, .Sad, .Nun, .Ain, .Waw, .Nun]
  ]
theorem v0_29_pair : verseCount .Arabic v0_29 = 66 ∧ verseTotal .Arabic v0_29 = 6088 := ⟨rfl, rfl⟩

/-- 24:31 (Pym 350, 25614) — word-decomposed (long verse). -/
def v0_30_w0 : WordOf .Arabic := [.Waw, .Qaf, .Lam]
def v0_30_w1 : WordOf .Arabic := [.Lam, .Lam, .Mim, .Waw, .Mim, .Nun, .Alif, .Ta]
def v0_30_w2 : WordOf .Arabic := [.Ya, .Ghain, .Dad, .Dad, .Nun]
def v0_30_w3 : WordOf .Arabic := [.Mim, .Nun]
def v0_30_w4 : WordOf .Arabic := [.Alif, .Ba, .Sad, .Alif, .Ra, .Ha, .Nun]
def v0_30_w5 : WordOf .Arabic := [.Waw, .Ya, .Hha, .Fa, .Zah, .Nun]
def v0_30_w6 : WordOf .Arabic := [.Fa, .Ra, .Waw, .Jim, .Ha, .Nun]
def v0_30_w7 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_30_w8 : WordOf .Arabic := [.Ya, .Ba, .Dal, .Ya, .Nun]
def v0_30_w9 : WordOf .Arabic := [.Zay, .Ya, .Nun, .Ta, .Ha, .Nun]
def v0_30_w10 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_30_w11 : WordOf .Arabic := [.Mim, .Alif]
def v0_30_w12 : WordOf .Arabic := [.Zah, .Ha, .Ra]
def v0_30_w13 : WordOf .Arabic := [.Mim, .Nun, .Ha, .Alif]
def v0_30_w14 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Dad, .Ra, .Ba, .Nun]
def v0_30_w15 : WordOf .Arabic := [.Ba, .Kha, .Mim, .Ra, .Ha, .Nun]
def v0_30_w16 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_30_w17 : WordOf .Arabic := [.Jim, .Ya, .Waw, .Ba, .Ha, .Nun]
def v0_30_w18 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_30_w19 : WordOf .Arabic := [.Ya, .Ba, .Dal, .Ya, .Nun]
def v0_30_w20 : WordOf .Arabic := [.Zay, .Ya, .Nun, .Ta, .Ha, .Nun]
def v0_30_w21 : WordOf .Arabic := [.Alif, .Lam, .Alif]
def v0_30_w22 : WordOf .Arabic := [.Lam, .Ba, .Ain, .Waw, .Lam, .Ta, .Ha, .Nun]
def v0_30_w23 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w24 : WordOf .Arabic := [.Alif, .Ba, .Alif, .Ya, .Ha, .Nun]
def v0_30_w25 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w26 : WordOf .Arabic := [.Alif, .Ba, .Alif, .Alif]
def v0_30_w27 : WordOf .Arabic := [.Ba, .Ain, .Waw, .Lam, .Ta, .Ha, .Nun]
def v0_30_w28 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w29 : WordOf .Arabic := [.Alif, .Ba, .Nun, .Alif, .Ya, .Ha, .Nun]
def v0_30_w30 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w31 : WordOf .Arabic := [.Alif, .Ba, .Nun, .Alif, .Alif]
def v0_30_w32 : WordOf .Arabic := [.Ba, .Ain, .Waw, .Lam, .Ta, .Ha, .Nun]
def v0_30_w33 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w34 : WordOf .Arabic := [.Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Nun]
def v0_30_w35 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w36 : WordOf .Arabic := [.Ba, .Nun, .Ya]
def v0_30_w37 : WordOf .Arabic := [.Alif, .Kha, .Waw, .Alif, .Nun, .Ha, .Nun]
def v0_30_w38 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w39 : WordOf .Arabic := [.Ba, .Nun, .Ya]
def v0_30_w40 : WordOf .Arabic := [.Alif, .Kha, .Waw, .Alif, .Ta, .Ha, .Nun]
def v0_30_w41 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w42 : WordOf .Arabic := [.Nun, .Seen, .Alif, .Ya, .Ha, .Nun]
def v0_30_w43 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w44 : WordOf .Arabic := [.Mim, .Alif]
def v0_30_w45 : WordOf .Arabic := [.Mim, .Lam, .Kaf, .Ta]
def v0_30_w46 : WordOf .Arabic := [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Nun]
def v0_30_w47 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w48 : WordOf .Arabic := [.Alif, .Lam, .Ta, .Alif, .Ba, .Ain, .Ya, .Nun]
def v0_30_w49 : WordOf .Arabic := [.Ghain, .Ya, .Ra]
def v0_30_w50 : WordOf .Arabic := [.Alif, .Waw, .Lam, .Ya]
def v0_30_w51 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ra, .Ba, .Ha]
def v0_30_w52 : WordOf .Arabic := [.Mim, .Nun]
def v0_30_w53 : WordOf .Arabic := [.Alif, .Lam, .Ra, .Jim, .Alif, .Lam]
def v0_30_w54 : WordOf .Arabic := [.Alif, .Waw]
def v0_30_w55 : WordOf .Arabic := [.Alif, .Lam, .Tta, .Fa, .Lam]
def v0_30_w56 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_30_w57 : WordOf .Arabic := [.Lam, .Mim]
def v0_30_w58 : WordOf .Arabic := [.Ya, .Zah, .Ha, .Ra, .Waw, .Alif]
def v0_30_w59 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_30_w60 : WordOf .Arabic := [.Ain, .Waw, .Ra, .Alif, .Ta]
def v0_30_w61 : WordOf .Arabic := [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif]
def v0_30_w62 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_30_w63 : WordOf .Arabic := [.Ya, .Dad, .Ra, .Ba, .Nun]
def v0_30_w64 : WordOf .Arabic := [.Ba, .Alif, .Ra, .Jim, .Lam, .Ha, .Nun]
def v0_30_w65 : WordOf .Arabic := [.Lam, .Ya, .Ain, .Lam, .Mim]
def v0_30_w66 : WordOf .Arabic := [.Mim, .Alif]
def v0_30_w67 : WordOf .Arabic := [.Ya, .Kha, .Fa, .Ya, .Nun]
def v0_30_w68 : WordOf .Arabic := [.Mim, .Nun]
def v0_30_w69 : WordOf .Arabic := [.Zay, .Ya, .Nun, .Ta, .Ha, .Nun]
def v0_30_w70 : WordOf .Arabic := [.Waw, .Ta, .Waw, .Ba, .Waw, .Alif]
def v0_30_w71 : WordOf .Arabic := [.Alif, .Lam, .Ya]
def v0_30_w72 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_30_w73 : WordOf .Arabic := [.Jim, .Mim, .Ya, .Ain, .Alif]
def v0_30_w74 : WordOf .Arabic := [.Alif, .Ya, .Ha]
def v0_30_w75 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun]
def v0_30_w76 : WordOf .Arabic := [.Lam, .Ain, .Lam, .Kaf, .Mim]
def v0_30_w77 : WordOf .Arabic := [.Ta, .Fa, .Lam, .Hha, .Waw, .Nun]
def v0_30 : VerseOf .Arabic := [v0_30_w0, v0_30_w1, v0_30_w2, v0_30_w3, v0_30_w4, v0_30_w5, v0_30_w6, v0_30_w7, v0_30_w8, v0_30_w9, v0_30_w10, v0_30_w11, v0_30_w12, v0_30_w13, v0_30_w14, v0_30_w15, v0_30_w16, v0_30_w17, v0_30_w18, v0_30_w19, v0_30_w20, v0_30_w21, v0_30_w22, v0_30_w23, v0_30_w24, v0_30_w25, v0_30_w26, v0_30_w27, v0_30_w28, v0_30_w29, v0_30_w30, v0_30_w31, v0_30_w32, v0_30_w33, v0_30_w34, v0_30_w35, v0_30_w36, v0_30_w37, v0_30_w38, v0_30_w39, v0_30_w40, v0_30_w41, v0_30_w42, v0_30_w43, v0_30_w44, v0_30_w45, v0_30_w46, v0_30_w47, v0_30_w48, v0_30_w49, v0_30_w50, v0_30_w51, v0_30_w52, v0_30_w53, v0_30_w54, v0_30_w55, v0_30_w56, v0_30_w57, v0_30_w58, v0_30_w59, v0_30_w60, v0_30_w61, v0_30_w62, v0_30_w63, v0_30_w64, v0_30_w65, v0_30_w66, v0_30_w67, v0_30_w68, v0_30_w69, v0_30_w70, v0_30_w71, v0_30_w72, v0_30_w73, v0_30_w74, v0_30_w75, v0_30_w76, v0_30_w77]
theorem v0_30_pair : verseCount .Arabic v0_30 = 350 ∧ verseTotal .Arabic v0_30 = 25614 := ⟨rfl, rfl⟩

/-- 24:32 (Pym 83, 3967). -/
def v0_31 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun, .Kaf, .Hha, .Waw, .Alif],
    [.Alif, .Lam, .Alif, .Ya, .Alif, .Mim, .Ya],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Ya, .Nun],
    [.Mim, .Nun],
    [.Ain, .Ba, .Alif, .Dal, .Kaf, .Mim],
    [.Waw, .Alif, .Mim, .Alif, .Ya, .Kaf, .Mim],
    [.Alif, .Nun],
    [.Ya, .Kaf, .Waw, .Nun, .Waw, .Alif],
    [.Fa, .Qaf, .Ra, .Alif, .Alif],
    [.Ya, .Ghain, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Seen, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_31_pair : verseCount .Arabic v0_31 = 83 ∧ verseTotal .Arabic v0_31 = 3967 := ⟨rfl, rfl⟩

/-- 24:33 (Pym 217, 21041) — word-decomposed (long verse). -/
def v0_32_w0 : WordOf .Arabic := [.Waw, .Lam, .Ya, .Seen, .Ta, .Ain, .Fa, .Fa]
def v0_32_w1 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_32_w2 : WordOf .Arabic := [.Lam, .Alif]
def v0_32_w3 : WordOf .Arabic := [.Ya, .Jim, .Dal, .Waw, .Nun]
def v0_32_w4 : WordOf .Arabic := [.Nun, .Kaf, .Alif, .Hha, .Alif]
def v0_32_w5 : WordOf .Arabic := [.Hha, .Ta, .Ya]
def v0_32_w6 : WordOf .Arabic := [.Ya, .Ghain, .Nun, .Ya, .Ha, .Mim]
def v0_32_w7 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_32_w8 : WordOf .Arabic := [.Mim, .Nun]
def v0_32_w9 : WordOf .Arabic := [.Fa, .Dad, .Lam, .Ha]
def v0_32_w10 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_32_w11 : WordOf .Arabic := [.Ya, .Ba, .Ta, .Ghain, .Waw, .Nun]
def v0_32_w12 : WordOf .Arabic := [.Alif, .Lam, .Kaf, .Ta, .Alif, .Ba]
def v0_32_w13 : WordOf .Arabic := [.Mim, .Mim, .Alif]
def v0_32_w14 : WordOf .Arabic := [.Mim, .Lam, .Kaf, .Ta]
def v0_32_w15 : WordOf .Arabic := [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim]
def v0_32_w16 : WordOf .Arabic := [.Fa, .Kaf, .Alif, .Ta, .Ba, .Waw, .Ha, .Mim]
def v0_32_w17 : WordOf .Arabic := [.Alif, .Nun]
def v0_32_w18 : WordOf .Arabic := [.Ain, .Lam, .Mim, .Ta, .Mim]
def v0_32_w19 : WordOf .Arabic := [.Fa, .Ya, .Ha, .Mim]
def v0_32_w20 : WordOf .Arabic := [.Kha, .Ya, .Ra, .Alif]
def v0_32_w21 : WordOf .Arabic := [.Waw, .Alif, .Ta, .Waw, .Ha, .Mim]
def v0_32_w22 : WordOf .Arabic := [.Mim, .Nun]
def v0_32_w23 : WordOf .Arabic := [.Mim, .Alif, .Lam]
def v0_32_w24 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_32_w25 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya]
def v0_32_w26 : WordOf .Arabic := [.Alif, .Ta, .Alif, .Kaf, .Mim]
def v0_32_w27 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_32_w28 : WordOf .Arabic := [.Ta, .Kaf, .Ra, .Ha, .Waw, .Alif]
def v0_32_w29 : WordOf .Arabic := [.Fa, .Ta, .Ya, .Alif, .Ta, .Kaf, .Mim]
def v0_32_w30 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_32_w31 : WordOf .Arabic := [.Alif, .Lam, .Ba, .Ghain, .Alif, .Alif]
def v0_32_w32 : WordOf .Arabic := [.Alif, .Nun]
def v0_32_w33 : WordOf .Arabic := [.Alif, .Ra, .Dal, .Nun]
def v0_32_w34 : WordOf .Arabic := [.Ta, .Hha, .Sad, .Nun, .Alif]
def v0_32_w35 : WordOf .Arabic := [.Lam, .Ta, .Ba, .Ta, .Ghain, .Waw, .Alif]
def v0_32_w36 : WordOf .Arabic := [.Ain, .Ra, .Dad]
def v0_32_w37 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Ya, .Alif, .Ha]
def v0_32_w38 : WordOf .Arabic := [.Alif, .Lam, .Dal, .Nun, .Ya, .Alif]
def v0_32_w39 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_32_w40 : WordOf .Arabic := [.Ya, .Kaf, .Ra, .Ha, .Ha, .Nun]
def v0_32_w41 : WordOf .Arabic := [.Fa, .Alif, .Nun]
def v0_32_w42 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_32_w43 : WordOf .Arabic := [.Mim, .Nun]
def v0_32_w44 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_32_w45 : WordOf .Arabic := [.Alif, .Kaf, .Ra, .Alif, .Ha, .Ha, .Nun]
def v0_32_w46 : WordOf .Arabic := [.Ghain, .Fa, .Waw, .Ra]
def v0_32_w47 : WordOf .Arabic := [.Ra, .Hha, .Ya, .Mim]
def v0_32 : VerseOf .Arabic := [v0_32_w0, v0_32_w1, v0_32_w2, v0_32_w3, v0_32_w4, v0_32_w5, v0_32_w6, v0_32_w7, v0_32_w8, v0_32_w9, v0_32_w10, v0_32_w11, v0_32_w12, v0_32_w13, v0_32_w14, v0_32_w15, v0_32_w16, v0_32_w17, v0_32_w18, v0_32_w19, v0_32_w20, v0_32_w21, v0_32_w22, v0_32_w23, v0_32_w24, v0_32_w25, v0_32_w26, v0_32_w27, v0_32_w28, v0_32_w29, v0_32_w30, v0_32_w31, v0_32_w32, v0_32_w33, v0_32_w34, v0_32_w35, v0_32_w36, v0_32_w37, v0_32_w38, v0_32_w39, v0_32_w40, v0_32_w41, v0_32_w42, v0_32_w43, v0_32_w44, v0_32_w45, v0_32_w46, v0_32_w47]
theorem v0_32_pair : verseCount .Arabic v0_32 = 217 ∧ verseTotal .Arabic v0_32 = 21041 := ⟨rfl, rfl⟩

/-- 24:34 (Pym 61, 5359). -/
def v0_33 : VerseOf .Arabic := [
    [.Waw, .Lam, .Qaf, .Dal],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Lam, .Ya, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta],
    [.Mim, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Mim, .Tha, .Lam, .Alif],
    [.Mim, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kha, .Lam, .Waw, .Alif],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Kaf, .Mim],
    [.Waw, .Mim, .Waw, .Ain, .Zah, .Ha],
    [.Lam, .Lam, .Mim, .Ta, .Qaf, .Ya, .Nun]
  ]
theorem v0_33_pair : verseCount .Arabic v0_33 = 61 ∧ verseTotal .Arabic v0_33 = 5359 := ⟨rfl, rfl⟩

/-- 24:35 (Pym 203, 13447) — word-decomposed (long verse). -/
def v0_34_w0 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_34_w1 : WordOf .Arabic := [.Nun, .Waw, .Ra]
def v0_34_w2 : WordOf .Arabic := [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta]
def v0_34_w3 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad]
def v0_34_w4 : WordOf .Arabic := [.Mim, .Tha, .Lam]
def v0_34_w5 : WordOf .Arabic := [.Nun, .Waw, .Ra, .Ha]
def v0_34_w6 : WordOf .Arabic := [.Kaf, .Mim, .Shin, .Kaf, .Alif, .Ha]
def v0_34_w7 : WordOf .Arabic := [.Fa, .Ya, .Ha, .Alif]
def v0_34_w8 : WordOf .Arabic := [.Mim, .Sad, .Ba, .Alif, .Hha]
def v0_34_w9 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Sad, .Ba, .Alif, .Hha]
def v0_34_w10 : WordOf .Arabic := [.Fa, .Ya]
def v0_34_w11 : WordOf .Arabic := [.Zay, .Jim, .Alif, .Jim, .Ha]
def v0_34_w12 : WordOf .Arabic := [.Alif, .Lam, .Zay, .Jim, .Alif, .Jim, .Ha]
def v0_34_w13 : WordOf .Arabic := [.Kaf, .Alif, .Nun, .Ha, .Alif]
def v0_34_w14 : WordOf .Arabic := [.Kaf, .Waw, .Kaf, .Ba]
def v0_34_w15 : WordOf .Arabic := [.Dal, .Ra, .Ya]
def v0_34_w16 : WordOf .Arabic := [.Ya, .Waw, .Qaf, .Dal]
def v0_34_w17 : WordOf .Arabic := [.Mim, .Nun]
def v0_34_w18 : WordOf .Arabic := [.Shin, .Jim, .Ra, .Ha]
def v0_34_w19 : WordOf .Arabic := [.Mim, .Ba, .Alif, .Ra, .Kaf, .Ha]
def v0_34_w20 : WordOf .Arabic := [.Zay, .Ya, .Ta, .Waw, .Nun, .Ha]
def v0_34_w21 : WordOf .Arabic := [.Lam, .Alif]
def v0_34_w22 : WordOf .Arabic := [.Shin, .Ra, .Qaf, .Ya, .Ha]
def v0_34_w23 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_34_w24 : WordOf .Arabic := [.Ghain, .Ra, .Ba, .Ya, .Ha]
def v0_34_w25 : WordOf .Arabic := [.Ya, .Kaf, .Alif, .Dal]
def v0_34_w26 : WordOf .Arabic := [.Zay, .Ya, .Ta, .Ha, .Alif]
def v0_34_w27 : WordOf .Arabic := [.Ya, .Dad, .Ya, .Alif]
def v0_34_w28 : WordOf .Arabic := [.Waw, .Lam, .Waw]
def v0_34_w29 : WordOf .Arabic := [.Lam, .Mim]
def v0_34_w30 : WordOf .Arabic := [.Ta, .Mim, .Seen, .Seen, .Ha]
def v0_34_w31 : WordOf .Arabic := [.Nun, .Alif, .Ra]
def v0_34_w32 : WordOf .Arabic := [.Nun, .Waw, .Ra]
def v0_34_w33 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_34_w34 : WordOf .Arabic := [.Nun, .Waw, .Ra]
def v0_34_w35 : WordOf .Arabic := [.Ya, .Ha, .Dal, .Ya]
def v0_34_w36 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_34_w37 : WordOf .Arabic := [.Lam, .Nun, .Waw, .Ra, .Ha]
def v0_34_w38 : WordOf .Arabic := [.Mim, .Nun]
def v0_34_w39 : WordOf .Arabic := [.Ya, .Shin, .Alif, .Alif]
def v0_34_w40 : WordOf .Arabic := [.Waw, .Ya, .Dad, .Ra, .Ba]
def v0_34_w41 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_34_w42 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Mim, .Tha, .Alif, .Lam]
def v0_34_w43 : WordOf .Arabic := [.Lam, .Lam, .Nun, .Alif, .Seen]
def v0_34_w44 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_34_w45 : WordOf .Arabic := [.Ba, .Kaf, .Lam]
def v0_34_w46 : WordOf .Arabic := [.Shin, .Ya, .Alif]
def v0_34_w47 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim]
def v0_34 : VerseOf .Arabic := [v0_34_w0, v0_34_w1, v0_34_w2, v0_34_w3, v0_34_w4, v0_34_w5, v0_34_w6, v0_34_w7, v0_34_w8, v0_34_w9, v0_34_w10, v0_34_w11, v0_34_w12, v0_34_w13, v0_34_w14, v0_34_w15, v0_34_w16, v0_34_w17, v0_34_w18, v0_34_w19, v0_34_w20, v0_34_w21, v0_34_w22, v0_34_w23, v0_34_w24, v0_34_w25, v0_34_w26, v0_34_w27, v0_34_w28, v0_34_w29, v0_34_w30, v0_34_w31, v0_34_w32, v0_34_w33, v0_34_w34, v0_34_w35, v0_34_w36, v0_34_w37, v0_34_w38, v0_34_w39, v0_34_w40, v0_34_w41, v0_34_w42, v0_34_w43, v0_34_w44, v0_34_w45, v0_34_w46, v0_34_w47]
theorem v0_34_pair : verseCount .Arabic v0_34 = 203 ∧ verseTotal .Arabic v0_34 = 13447 := ⟨rfl, rfl⟩

/-- 24:36 (Pym 55, 4677). -/
def v0_35 : VerseOf .Arabic := [
    [.Fa, .Ya],
    [.Ba, .Ya, .Waw, .Ta],
    [.Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Ta, .Ra, .Fa, .Ain],
    [.Waw, .Ya, .Dhal, .Kaf, .Ra],
    [.Fa, .Ya, .Ha, .Alif],
    [.Alif, .Seen, .Mim, .Ha],
    [.Ya, .Seen, .Ba, .Hha],
    [.Lam, .Ha],
    [.Fa, .Ya, .Ha, .Alif],
    [.Ba, .Alif, .Lam, .Ghain, .Dal, .Waw],
    [.Waw, .Alif, .Lam, .Alif, .Sad, .Alif, .Lam]
  ]
theorem v0_35_pair : verseCount .Arabic v0_35 = 55 ∧ verseTotal .Arabic v0_35 = 4677 := ⟨rfl, rfl⟩

/-- 24:37 (Pym 87, 5708). -/
def v0_36 : VerseOf .Arabic := [
    [.Ra, .Jim, .Alif, .Lam],
    [.Lam, .Alif],
    [.Ta, .Lam, .Ha, .Ya, .Ha, .Mim],
    [.Ta, .Jim, .Alif, .Ra, .Ha],
    [.Waw, .Lam, .Alif],
    [.Ba, .Ya, .Ain],
    [.Ain, .Nun],
    [.Dhal, .Kaf, .Ra],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Qaf, .Alif, .Mim],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ya, .Ta, .Alif, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Ya, .Waw, .Mim, .Alif],
    [.Ta, .Ta, .Qaf, .Lam, .Ba],
    [.Fa, .Ya, .Ha],
    [.Alif, .Lam, .Qaf, .Lam, .Waw, .Ba],
    [.Waw, .Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra]
  ]
theorem v0_36_pair : verseCount .Arabic v0_36 = 87 ∧ verseTotal .Arabic v0_36 = 5708 := ⟨rfl, rfl⟩

/-- 24:38 (Pym 58, 3639). -/
def v0_37 : VerseOf .Arabic := [
    [.Lam, .Ya, .Jim, .Zay, .Ya, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Hha, .Seen, .Nun],
    [.Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Ya, .Zay, .Ya, .Dal, .Ha, .Mim],
    [.Mim, .Nun],
    [.Fa, .Dad, .Lam, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ra, .Zay, .Qaf],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Ba, .Ghain, .Ya, .Ra],
    [.Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_37_pair : verseCount .Arabic v0_37 = 58 ∧ verseTotal .Arabic v0_37 = 3639 := ⟨rfl, rfl⟩

/-- 24:39 (Pym 99, 5429). -/
def v0_38 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Alif, .Ain, .Mim, .Alif, .Lam, .Ha, .Mim],
    [.Kaf, .Seen, .Ra, .Alif, .Ba],
    [.Ba, .Qaf, .Ya, .Ain, .Ha],
    [.Ya, .Hha, .Seen, .Ba, .Ha],
    [.Alif, .Lam, .Zah, .Mim, .Alif, .Nun],
    [.Mim, .Alif, .Alif],
    [.Hha, .Ta, .Ya],
    [.Alif, .Dhal, .Alif],
    [.Jim, .Alif, .Alif, .Ha],
    [.Lam, .Mim],
    [.Ya, .Jim, .Dal, .Ha],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Waw, .Jim, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Nun, .Dal, .Ha],
    [.Fa, .Waw, .Fa, .Alif, .Ha],
    [.Hha, .Seen, .Alif, .Ba, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Ra, .Ya, .Ain],
    [.Alif, .Lam, .Hha, .Seen, .Alif, .Ba]
  ]
theorem v0_38_pair : verseCount .Arabic v0_38 = 99 ∧ verseTotal .Arabic v0_38 = 5429 := ⟨rfl, rfl⟩

/-- 24:40 (Pym 108, 10080). -/
def v0_39 : VerseOf .Arabic := [
    [.Alif, .Waw],
    [.Kaf, .Zah, .Lam, .Mim, .Alif, .Ta],
    [.Fa, .Ya],
    [.Ba, .Hha, .Ra],
    [.Lam, .Jim, .Ya],
    [.Ya, .Ghain, .Shin, .Alif, .Ha],
    [.Mim, .Waw, .Jim],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha],
    [.Mim, .Waw, .Jim],
    [.Mim, .Nun],
    [.Fa, .Waw, .Qaf, .Ha],
    [.Seen, .Hha, .Alif, .Ba],
    [.Zah, .Lam, .Mim, .Alif, .Ta],
    [.Ba, .Ain, .Dad, .Ha, .Alif],
    [.Fa, .Waw, .Qaf],
    [.Ba, .Ain, .Dad],
    [.Alif, .Dhal, .Alif],
    [.Alif, .Kha, .Ra, .Jim],
    [.Ya, .Dal, .Ha],
    [.Lam, .Mim],
    [.Ya, .Kaf, .Dal],
    [.Ya, .Ra, .Alif, .Ha, .Alif],
    [.Waw, .Mim, .Nun],
    [.Lam, .Mim],
    [.Ya, .Jim, .Ain, .Lam],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Ha],
    [.Nun, .Waw, .Ra, .Alif],
    [.Fa, .Mim, .Alif],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Nun, .Waw, .Ra]
  ]
theorem v0_39_pair : verseCount .Arabic v0_39 = 108 ∧ verseTotal .Arabic v0_39 = 10080 := ⟨rfl, rfl⟩

/-- 24:41 (Pym 83, 5310). -/
def v0_40 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Seen, .Ba, .Hha],
    [.Lam, .Ha],
    [.Mim, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Tta, .Ya, .Ra],
    [.Sad, .Alif, .Fa, .Alif, .Ta],
    [.Kaf, .Lam],
    [.Qaf, .Dal],
    [.Ain, .Lam, .Mim],
    [.Sad, .Lam, .Alif, .Ta, .Ha],
    [.Waw, .Ta, .Seen, .Ba, .Ya, .Hha, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ya, .Fa, .Ain, .Lam, .Waw, .Nun]
  ]
theorem v0_40_pair : verseCount .Arabic v0_40 = 83 ∧ verseTotal .Arabic v0_40 = 5310 := ⟨rfl, rfl⟩

/-- 24:42 (Pym 35, 2222). -/
def v0_41 : VerseOf .Arabic := [
    [.Waw, .Lam, .Lam, .Ha],
    [.Mim, .Lam, .Kaf],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_41_pair : verseCount .Arabic v0_41 = 35 ∧ verseTotal .Arabic v0_41 = 2222 := ⟨rfl, rfl⟩

/-- 24:43 (Pym 140, 8798). -/
def v0_42 : VerseOf .Arabic := [
    [.Alif, .Lam, .Mim],
    [.Ta, .Ra],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ya, .Zay, .Jim, .Ya],
    [.Seen, .Hha, .Alif, .Ba, .Alif],
    [.Tha, .Mim],
    [.Ya, .Waw, .Lam, .Fa],
    [.Ba, .Ya, .Nun, .Ha],
    [.Tha, .Mim],
    [.Ya, .Jim, .Ain, .Lam, .Ha],
    [.Ra, .Kaf, .Alif, .Mim, .Alif],
    [.Fa, .Ta, .Ra, .Ya],
    [.Alif, .Lam, .Waw, .Dal, .Qaf],
    [.Ya, .Kha, .Ra, .Jim],
    [.Mim, .Nun],
    [.Kha, .Lam, .Alif, .Lam, .Ha],
    [.Waw, .Ya, .Nun, .Zay, .Lam],
    [.Mim, .Nun],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Alif],
    [.Mim, .Nun],
    [.Jim, .Ba, .Alif, .Lam],
    [.Fa, .Ya, .Ha, .Alif],
    [.Mim, .Nun],
    [.Ba, .Ra, .Dal],
    [.Fa, .Ya, .Sad, .Ya, .Ba],
    [.Ba, .Ha],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Waw, .Ya, .Sad, .Ra, .Fa, .Ha],
    [.Ain, .Nun],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Ya, .Kaf, .Alif, .Dal],
    [.Seen, .Nun, .Alif],
    [.Ba, .Ra, .Qaf, .Ha],
    [.Ya, .Dhal, .Ha, .Ba],
    [.Ba, .Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra]
  ]
theorem v0_42_pair : verseCount .Arabic v0_42 = 140 ∧ verseTotal .Arabic v0_42 = 8798 := ⟨rfl, rfl⟩

/-- 24:44 (Pym 44, 2202). -/
def v0_43 : VerseOf .Arabic := [
    [.Ya, .Qaf, .Lam, .Ba],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Lam, .Ya, .Lam],
    [.Waw, .Alif, .Lam, .Nun, .Ha, .Alif, .Ra],
    [.Alif, .Nun],
    [.Fa, .Ya],
    [.Dhal, .Lam, .Kaf],
    [.Lam, .Ain, .Ba, .Ra, .Ha],
    [.Lam, .Alif, .Waw, .Lam, .Ya],
    [.Alif, .Lam, .Alif, .Ba, .Sad, .Alif, .Ra]
  ]
theorem v0_43_pair : verseCount .Arabic v0_43 = 44 ∧ verseTotal .Arabic v0_43 = 2202 := ⟨rfl, rfl⟩

/-- 24:45 (Pym 106, 5866). -/
def v0_44 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Kha, .Lam, .Qaf],
    [.Kaf, .Lam],
    [.Dal, .Alif, .Ba, .Ha],
    [.Mim, .Nun],
    [.Mim, .Alif, .Alif],
    [.Fa, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Mim, .Shin, .Ya],
    [.Ain, .Lam, .Ya],
    [.Ba, .Tta, .Nun, .Ha],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Mim, .Shin, .Ya],
    [.Ain, .Lam, .Ya],
    [.Ra, .Jim, .Lam, .Ya, .Nun],
    [.Waw, .Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ya, .Mim, .Shin, .Ya],
    [.Ain, .Lam, .Ya],
    [.Alif, .Ra, .Ba, .Ain],
    [.Ya, .Kha, .Lam, .Qaf],
    [.Alif, .Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya],
    [.Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Qaf, .Dal, .Ya, .Ra]
  ]
theorem v0_44_pair : verseCount .Arabic v0_44 = 106 ∧ verseTotal .Arabic v0_44 = 5866 := ⟨rfl, rfl⟩

/-- 24:46 (Pym 47, 2682). -/
def v0_45 : VerseOf .Arabic := [
    [.Lam, .Qaf, .Dal],
    [.Alif, .Nun, .Zay, .Lam, .Nun, .Alif],
    [.Alif, .Ya, .Alif, .Ta],
    [.Mim, .Ba, .Ya, .Nun, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ya, .Ha, .Dal, .Ya],
    [.Mim, .Nun],
    [.Ya, .Shin, .Alif, .Alif],
    [.Alif, .Lam, .Ya],
    [.Sad, .Ra, .Alif, .Tta],
    [.Mim, .Seen, .Ta, .Qaf, .Ya, .Mim]
  ]
theorem v0_45_pair : verseCount .Arabic v0_45 = 47 ∧ verseTotal .Arabic v0_45 = 2682 := ⟨rfl, rfl⟩

/-- 24:47 (Pym 70, 3620). -/
def v0_46 : VerseOf .Arabic := [
    [.Waw, .Ya, .Qaf, .Waw, .Lam, .Waw, .Nun],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ba, .Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Waw, .Alif, .Tta, .Ain, .Nun, .Alif],
    [.Tha, .Mim],
    [.Ya, .Ta, .Waw, .Lam, .Ya],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Waw, .Mim, .Alif],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ba, .Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun]
  ]
theorem v0_46_pair : verseCount .Arabic v0_46 = 70 ∧ verseTotal .Arabic v0_46 = 3620 := ⟨rfl, rfl⟩

/-- 24:48 (Pym 48, 3811). -/
def v0_47 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Lam, .Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Dhal, .Alif],
    [.Fa, .Ra, .Ya, .Qaf],
    [.Mim, .Nun, .Ha, .Mim],
    [.Mim, .Ain, .Ra, .Dad, .Waw, .Nun]
  ]
theorem v0_47_pair : verseCount .Arabic v0_47 = 48 ∧ verseTotal .Arabic v0_47 = 3811 := ⟨rfl, rfl⟩

/-- 24:49 (Pym 28, 1735). -/
def v0_48 : VerseOf .Arabic := [
    [.Waw, .Alif, .Nun],
    [.Ya, .Kaf, .Nun],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Hha, .Qaf],
    [.Ya, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Ya, .Ha],
    [.Mim, .Dhal, .Ain, .Nun, .Ya, .Nun]
  ]
theorem v0_48_pair : verseCount .Arabic v0_48 = 28 ∧ verseTotal .Arabic v0_48 = 1735 := ⟨rfl, rfl⟩

/-- 24:50 (Pym 67, 4643). -/
def v0_49 : VerseOf .Arabic := [
    [.Alif, .Fa, .Ya],
    [.Qaf, .Lam, .Waw, .Ba, .Ha, .Mim],
    [.Mim, .Ra, .Dad],
    [.Alif, .Mim],
    [.Alif, .Ra, .Ta, .Alif, .Ba, .Waw, .Alif],
    [.Alif, .Mim],
    [.Ya, .Kha, .Alif, .Fa, .Waw, .Nun],
    [.Alif, .Nun],
    [.Ya, .Hha, .Ya, .Fa],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Ha, .Mim],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Ba, .Lam],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Zah, .Alif, .Lam, .Mim, .Waw, .Nun]
  ]
theorem v0_49_pair : verseCount .Arabic v0_49 = 67 ∧ verseTotal .Arabic v0_49 = 4643 := ⟨rfl, rfl⟩

/-- 24:51 (Pym 83, 2863). -/
def v0_50 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Kaf, .Alif, .Nun],
    [.Qaf, .Waw, .Lam],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Ya, .Nun],
    [.Alif, .Dhal, .Alif],
    [.Dal, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ya],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Lam, .Ya, .Hha, .Kaf, .Mim],
    [.Ba, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Nun],
    [.Ya, .Qaf, .Waw, .Lam, .Waw, .Alif],
    [.Seen, .Mim, .Ain, .Nun, .Alif],
    [.Waw, .Alif, .Tta, .Ain, .Nun, .Alif],
    [.Waw, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Mim, .Fa, .Lam, .Hha, .Waw, .Nun]
  ]
theorem v0_50_pair : verseCount .Arabic v0_50 = 83 ∧ verseTotal .Arabic v0_50 = 2863 := ⟨rfl, rfl⟩

/-- 24:52 (Pym 45, 2438). -/
def v0_51 : VerseOf .Arabic := [
    [.Waw, .Mim, .Nun],
    [.Ya, .Tta, .Ain],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Ya, .Kha, .Shin],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ya, .Ta, .Qaf, .Ha],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Ya, .Zay, .Waw, .Nun]
  ]
theorem v0_51_pair : verseCount .Arabic v0_51 = 45 ∧ verseTotal .Arabic v0_51 = 2438 := ⟨rfl, rfl⟩

/-- 24:53 (Pym 76, 4932). -/
def v0_52 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Seen, .Mim, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Jim, .Ha, .Dal],
    [.Alif, .Ya, .Mim, .Alif, .Nun, .Ha, .Mim],
    [.Lam, .Ya, .Nun],
    [.Alif, .Mim, .Ra, .Ta, .Ha, .Mim],
    [.Lam, .Ya, .Kha, .Ra, .Jim, .Nun],
    [.Qaf, .Lam],
    [.Lam, .Alif],
    [.Ta, .Qaf, .Seen, .Mim, .Waw, .Alif],
    [.Tta, .Alif, .Ain, .Ha],
    [.Mim, .Ain, .Ra, .Waw, .Fa, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Kha, .Ba, .Ya, .Ra],
    [.Ba, .Mim, .Alif],
    [.Ta, .Ain, .Mim, .Lam, .Waw, .Nun]
  ]
theorem v0_52_pair : verseCount .Arabic v0_52 = 76 ∧ verseTotal .Arabic v0_52 = 4932 := ⟨rfl, rfl⟩

/-- 24:54 (Pym 102, 5524). -/
def v0_53 : VerseOf .Arabic := [
    [.Qaf, .Lam],
    [.Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Lam, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Fa, .Alif, .Nun],
    [.Ta, .Waw, .Lam, .Waw, .Alif],
    [.Fa, .Alif, .Nun, .Mim, .Alif],
    [.Ain, .Lam, .Ya, .Ha],
    [.Mim, .Alif],
    [.Hha, .Mim, .Lam],
    [.Waw, .Ain, .Lam, .Ya, .Kaf, .Mim],
    [.Mim, .Alif],
    [.Hha, .Mim, .Lam, .Ta, .Mim],
    [.Waw, .Alif, .Nun],
    [.Ta, .Tta, .Ya, .Ain, .Waw, .Ha],
    [.Ta, .Ha, .Ta, .Dal, .Waw, .Alif],
    [.Waw, .Mim, .Alif],
    [.Ain, .Lam, .Ya],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Alif, .Lam, .Alif],
    [.Alif, .Lam, .Ba, .Lam, .Alif, .Ghain],
    [.Alif, .Lam, .Mim, .Ba, .Ya, .Nun]
  ]
theorem v0_53_pair : verseCount .Arabic v0_53 = 102 ∧ verseTotal .Arabic v0_53 = 5524 := ⟨rfl, rfl⟩

/-- 24:55 (Pym 173, 13293). -/
def v0_54 : VerseOf .Arabic := [
    [.Waw, .Ain, .Dal],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Waw, .Ain, .Mim, .Lam, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Alif, .Lam, .Hha, .Alif, .Ta],
    [.Lam, .Ya, .Seen, .Ta, .Kha, .Lam, .Fa, .Nun, .Ha, .Mim],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Kha, .Lam, .Fa],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Mim, .Kaf, .Nun, .Nun],
    [.Lam, .Ha, .Mim],
    [.Dal, .Ya, .Nun, .Ha, .Mim],
    [.Alif, .Lam, .Dhal, .Ya],
    [.Alif, .Ra, .Ta, .Dad, .Ya],
    [.Lam, .Ha, .Mim],
    [.Waw, .Lam, .Ya, .Ba, .Dal, .Lam, .Nun, .Ha, .Mim],
    [.Mim, .Nun],
    [.Ba, .Ain, .Dal],
    [.Kha, .Waw, .Fa, .Ha, .Mim],
    [.Alif, .Mim, .Nun, .Alif],
    [.Ya, .Ain, .Ba, .Dal, .Waw, .Nun, .Nun, .Ya],
    [.Lam, .Alif],
    [.Ya, .Shin, .Ra, .Kaf, .Waw, .Nun],
    [.Ba, .Ya],
    [.Shin, .Ya, .Ya, .Alif],
    [.Waw, .Mim, .Nun],
    [.Kaf, .Fa, .Ra],
    [.Ba, .Ain, .Dal],
    [.Dhal, .Lam, .Kaf],
    [.Fa, .Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Ha, .Mim],
    [.Alif, .Lam, .Fa, .Alif, .Seen, .Qaf, .Waw, .Nun]
  ]
theorem v0_54_pair : verseCount .Arabic v0_54 = 173 ∧ verseTotal .Arabic v0_54 = 13293 := ⟨rfl, rfl⟩

/-- 24:56 (Pym 48, 2123). -/
def v0_55 : VerseOf .Arabic := [
    [.Waw, .Alif, .Qaf, .Ya, .Mim, .Waw, .Alif],
    [.Alif, .Lam, .Sad, .Lam, .Alif, .Ha],
    [.Waw, .Alif, .Ta, .Waw, .Alif],
    [.Alif, .Lam, .Zay, .Kaf, .Alif, .Ha],
    [.Waw, .Alif, .Tta, .Ya, .Ain, .Waw, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Lam, .Ain, .Lam, .Kaf, .Mim],
    [.Ta, .Ra, .Hha, .Mim, .Waw, .Nun]
  ]
theorem v0_55_pair : verseCount .Arabic v0_55 = 48 ∧ verseTotal .Arabic v0_55 = 2123 := ⟨rfl, rfl⟩

/-- 24:57 (Pym 53, 3811). -/
def v0_56 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Hha, .Seen, .Ba, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Kaf, .Fa, .Ra, .Waw, .Alif],
    [.Mim, .Ain, .Jim, .Zay, .Ya, .Nun],
    [.Fa, .Ya],
    [.Alif, .Lam, .Alif, .Ra, .Dad],
    [.Waw, .Mim, .Alif, .Waw, .Alif, .Ha, .Mim],
    [.Alif, .Lam, .Nun, .Alif, .Ra],
    [.Waw, .Lam, .Ba, .Ya, .Seen],
    [.Alif, .Lam, .Mim, .Sad, .Ya, .Ra]
  ]
theorem v0_56_pair : verseCount .Arabic v0_56 = 53 ∧ verseTotal .Arabic v0_56 = 3811 := ⟨rfl, rfl⟩

/-- 24:58 (Pym 219, 18525) — word-decomposed (long verse). -/
def v0_57_w0 : WordOf .Arabic := [.Ya, .Alif]
def v0_57_w1 : WordOf .Arabic := [.Alif, .Ya, .Ha, .Alif]
def v0_57_w2 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_57_w3 : WordOf .Arabic := [.Alif, .Mim, .Nun, .Waw, .Alif]
def v0_57_w4 : WordOf .Arabic := [.Lam, .Ya, .Seen, .Ta, .Alif, .Dhal, .Nun, .Kaf, .Mim]
def v0_57_w5 : WordOf .Arabic := [.Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_57_w6 : WordOf .Arabic := [.Mim, .Lam, .Kaf, .Ta]
def v0_57_w7 : WordOf .Arabic := [.Alif, .Ya, .Mim, .Alif, .Nun, .Kaf, .Mim]
def v0_57_w8 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Dhal, .Ya, .Nun]
def v0_57_w9 : WordOf .Arabic := [.Lam, .Mim]
def v0_57_w10 : WordOf .Arabic := [.Ya, .Ba, .Lam, .Ghain, .Waw, .Alif]
def v0_57_w11 : WordOf .Arabic := [.Alif, .Lam, .Hha, .Lam, .Mim]
def v0_57_w12 : WordOf .Arabic := [.Mim, .Nun, .Kaf, .Mim]
def v0_57_w13 : WordOf .Arabic := [.Tha, .Lam, .Alif, .Tha]
def v0_57_w14 : WordOf .Arabic := [.Mim, .Ra, .Alif, .Ta]
def v0_57_w15 : WordOf .Arabic := [.Mim, .Nun]
def v0_57_w16 : WordOf .Arabic := [.Qaf, .Ba, .Lam]
def v0_57_w17 : WordOf .Arabic := [.Sad, .Lam, .Alif, .Ha]
def v0_57_w18 : WordOf .Arabic := [.Alif, .Lam, .Fa, .Jim, .Ra]
def v0_57_w19 : WordOf .Arabic := [.Waw, .Hha, .Ya, .Nun]
def v0_57_w20 : WordOf .Arabic := [.Ta, .Dad, .Ain, .Waw, .Nun]
def v0_57_w21 : WordOf .Arabic := [.Tha, .Ya, .Alif, .Ba, .Kaf, .Mim]
def v0_57_w22 : WordOf .Arabic := [.Mim, .Nun]
def v0_57_w23 : WordOf .Arabic := [.Alif, .Lam, .Zah, .Ha, .Ya, .Ra, .Ha]
def v0_57_w24 : WordOf .Arabic := [.Waw, .Mim, .Nun]
def v0_57_w25 : WordOf .Arabic := [.Ba, .Ain, .Dal]
def v0_57_w26 : WordOf .Arabic := [.Sad, .Lam, .Alif, .Ha]
def v0_57_w27 : WordOf .Arabic := [.Alif, .Lam, .Ain, .Shin, .Alif, .Alif]
def v0_57_w28 : WordOf .Arabic := [.Tha, .Lam, .Alif, .Tha]
def v0_57_w29 : WordOf .Arabic := [.Ain, .Waw, .Ra, .Alif, .Ta]
def v0_57_w30 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_57_w31 : WordOf .Arabic := [.Lam, .Ya, .Seen]
def v0_57_w32 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_57_w33 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_57_w34 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Ha, .Mim]
def v0_57_w35 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Hha]
def v0_57_w36 : WordOf .Arabic := [.Ba, .Ain, .Dal, .Ha, .Nun]
def v0_57_w37 : WordOf .Arabic := [.Tta, .Waw, .Alif, .Fa, .Waw, .Nun]
def v0_57_w38 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_57_w39 : WordOf .Arabic := [.Ba, .Ain, .Dad, .Kaf, .Mim]
def v0_57_w40 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_57_w41 : WordOf .Arabic := [.Ba, .Ain, .Dad]
def v0_57_w42 : WordOf .Arabic := [.Kaf, .Dhal, .Lam, .Kaf]
def v0_57_w43 : WordOf .Arabic := [.Ya, .Ba, .Ya, .Nun]
def v0_57_w44 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_57_w45 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_57_w46 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta]
def v0_57_w47 : WordOf .Arabic := [.Waw, .Alif, .Lam, .Lam, .Ha]
def v0_57_w48 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Mim]
def v0_57_w49 : WordOf .Arabic := [.Hha, .Kaf, .Ya, .Mim]
def v0_57 : VerseOf .Arabic := [v0_57_w0, v0_57_w1, v0_57_w2, v0_57_w3, v0_57_w4, v0_57_w5, v0_57_w6, v0_57_w7, v0_57_w8, v0_57_w9, v0_57_w10, v0_57_w11, v0_57_w12, v0_57_w13, v0_57_w14, v0_57_w15, v0_57_w16, v0_57_w17, v0_57_w18, v0_57_w19, v0_57_w20, v0_57_w21, v0_57_w22, v0_57_w23, v0_57_w24, v0_57_w25, v0_57_w26, v0_57_w27, v0_57_w28, v0_57_w29, v0_57_w30, v0_57_w31, v0_57_w32, v0_57_w33, v0_57_w34, v0_57_w35, v0_57_w36, v0_57_w37, v0_57_w38, v0_57_w39, v0_57_w40, v0_57_w41, v0_57_w42, v0_57_w43, v0_57_w44, v0_57_w45, v0_57_w46, v0_57_w47, v0_57_w48, v0_57_w49]
theorem v0_57_pair : verseCount .Arabic v0_57 = 219 ∧ verseTotal .Arabic v0_57 = 18525 := ⟨rfl, rfl⟩

/-- 24:59 (Pym 87, 7535). -/
def v0_58 : VerseOf .Arabic := [
    [.Waw, .Alif, .Dhal, .Alif],
    [.Ba, .Lam, .Ghain],
    [.Alif, .Lam, .Alif, .Tta, .Fa, .Alif, .Lam],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Alif, .Lam, .Hha, .Lam, .Mim],
    [.Fa, .Lam, .Ya, .Seen, .Ta, .Alif, .Dhal, .Nun, .Waw, .Alif],
    [.Kaf, .Mim, .Alif],
    [.Alif, .Seen, .Ta, .Alif, .Dhal, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Mim, .Nun],
    [.Qaf, .Ba, .Lam, .Ha, .Mim],
    [.Kaf, .Dhal, .Lam, .Kaf],
    [.Ya, .Ba, .Ya, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Lam, .Kaf, .Mim],
    [.Alif, .Ya, .Alif, .Ta, .Ha],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ain, .Lam, .Ya, .Mim],
    [.Hha, .Kaf, .Ya, .Mim]
  ]
theorem v0_58_pair : verseCount .Arabic v0_58 = 87 ∧ verseTotal .Arabic v0_58 = 7535 := ⟨rfl, rfl⟩

/-- 24:60 (Pym 103, 7693). -/
def v0_59 : VerseOf .Arabic := [
    [.Waw, .Alif, .Lam, .Qaf, .Waw, .Alif, .Ain, .Dal],
    [.Mim, .Nun],
    [.Alif, .Lam, .Nun, .Seen, .Alif, .Alif],
    [.Alif, .Lam, .Lam, .Alif, .Ta, .Ya],
    [.Lam, .Alif],
    [.Ya, .Ra, .Jim, .Waw, .Nun],
    [.Nun, .Kaf, .Alif, .Hha, .Alif],
    [.Fa, .Lam, .Ya, .Seen],
    [.Ain, .Lam, .Ya, .Ha, .Nun],
    [.Jim, .Nun, .Alif, .Hha],
    [.Alif, .Nun],
    [.Ya, .Dad, .Ain, .Nun],
    [.Tha, .Ya, .Alif, .Ba, .Ha, .Nun],
    [.Ghain, .Ya, .Ra],
    [.Mim, .Ta, .Ba, .Ra, .Jim, .Alif, .Ta],
    [.Ba, .Zay, .Ya, .Nun, .Ha],
    [.Waw, .Alif, .Nun],
    [.Ya, .Seen, .Ta, .Ain, .Fa, .Fa, .Nun],
    [.Kha, .Ya, .Ra],
    [.Lam, .Ha, .Nun],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Seen, .Mim, .Ya, .Ain],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_59_pair : verseCount .Arabic v0_59 = 103 ∧ verseTotal .Arabic v0_59 = 7693 := ⟨rfl, rfl⟩

/-- 24:61 (Pym 315, 22085) — word-decomposed (long verse). -/
def v0_60_w0 : WordOf .Arabic := [.Lam, .Ya, .Seen]
def v0_60_w1 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_60_w2 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ain, .Mim, .Ya]
def v0_60_w3 : WordOf .Arabic := [.Hha, .Ra, .Jim]
def v0_60_w4 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_60_w5 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_60_w6 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ain, .Ra, .Jim]
def v0_60_w7 : WordOf .Arabic := [.Hha, .Ra, .Jim]
def v0_60_w8 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_60_w9 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_60_w10 : WordOf .Arabic := [.Alif, .Lam, .Mim, .Ra, .Ya, .Dad]
def v0_60_w11 : WordOf .Arabic := [.Hha, .Ra, .Jim]
def v0_60_w12 : WordOf .Arabic := [.Waw, .Lam, .Alif]
def v0_60_w13 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_60_w14 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim]
def v0_60_w15 : WordOf .Arabic := [.Alif, .Nun]
def v0_60_w16 : WordOf .Arabic := [.Ta, .Alif, .Kaf, .Lam, .Waw, .Alif]
def v0_60_w17 : WordOf .Arabic := [.Mim, .Nun]
def v0_60_w18 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta, .Kaf, .Mim]
def v0_60_w19 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w20 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta]
def v0_60_w21 : WordOf .Arabic := [.Alif, .Ba, .Alif, .Ya, .Kaf, .Mim]
def v0_60_w22 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w23 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta]
def v0_60_w24 : WordOf .Arabic := [.Alif, .Mim, .Ha, .Alif, .Ta, .Kaf, .Mim]
def v0_60_w25 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w26 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta]
def v0_60_w27 : WordOf .Arabic := [.Alif, .Kha, .Waw, .Alif, .Nun, .Kaf, .Mim]
def v0_60_w28 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w29 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta]
def v0_60_w30 : WordOf .Arabic := [.Alif, .Kha, .Waw, .Alif, .Ta, .Kaf, .Mim]
def v0_60_w31 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w32 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta]
def v0_60_w33 : WordOf .Arabic := [.Alif, .Ain, .Mim, .Alif, .Mim, .Kaf, .Mim]
def v0_60_w34 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w35 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta]
def v0_60_w36 : WordOf .Arabic := [.Ain, .Mim, .Alif, .Ta, .Kaf, .Mim]
def v0_60_w37 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w38 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta]
def v0_60_w39 : WordOf .Arabic := [.Alif, .Kha, .Waw, .Alif, .Lam, .Kaf, .Mim]
def v0_60_w40 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w41 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta]
def v0_60_w42 : WordOf .Arabic := [.Kha, .Alif, .Lam, .Alif, .Ta, .Kaf, .Mim]
def v0_60_w43 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w44 : WordOf .Arabic := [.Mim, .Alif]
def v0_60_w45 : WordOf .Arabic := [.Mim, .Lam, .Kaf, .Ta, .Mim]
def v0_60_w46 : WordOf .Arabic := [.Mim, .Fa, .Alif, .Ta, .Hha, .Ha]
def v0_60_w47 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w48 : WordOf .Arabic := [.Sad, .Dal, .Ya, .Qaf, .Kaf, .Mim]
def v0_60_w49 : WordOf .Arabic := [.Lam, .Ya, .Seen]
def v0_60_w50 : WordOf .Arabic := [.Ain, .Lam, .Ya, .Kaf, .Mim]
def v0_60_w51 : WordOf .Arabic := [.Jim, .Nun, .Alif, .Hha]
def v0_60_w52 : WordOf .Arabic := [.Alif, .Nun]
def v0_60_w53 : WordOf .Arabic := [.Ta, .Alif, .Kaf, .Lam, .Waw, .Alif]
def v0_60_w54 : WordOf .Arabic := [.Jim, .Mim, .Ya, .Ain, .Alif]
def v0_60_w55 : WordOf .Arabic := [.Alif, .Waw]
def v0_60_w56 : WordOf .Arabic := [.Alif, .Shin, .Ta, .Alif, .Ta, .Alif]
def v0_60_w57 : WordOf .Arabic := [.Fa, .Alif, .Dhal, .Alif]
def v0_60_w58 : WordOf .Arabic := [.Dal, .Kha, .Lam, .Ta, .Mim]
def v0_60_w59 : WordOf .Arabic := [.Ba, .Ya, .Waw, .Ta, .Alif]
def v0_60_w60 : WordOf .Arabic := [.Fa, .Seen, .Lam, .Mim, .Waw, .Alif]
def v0_60_w61 : WordOf .Arabic := [.Ain, .Lam, .Ya]
def v0_60_w62 : WordOf .Arabic := [.Alif, .Nun, .Fa, .Seen, .Kaf, .Mim]
def v0_60_w63 : WordOf .Arabic := [.Ta, .Hha, .Ya, .Ha]
def v0_60_w64 : WordOf .Arabic := [.Mim, .Nun]
def v0_60_w65 : WordOf .Arabic := [.Ain, .Nun, .Dal]
def v0_60_w66 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_60_w67 : WordOf .Arabic := [.Mim, .Ba, .Alif, .Ra, .Kaf, .Ha]
def v0_60_w68 : WordOf .Arabic := [.Tta, .Ya, .Ba, .Ha]
def v0_60_w69 : WordOf .Arabic := [.Kaf, .Dhal, .Lam, .Kaf]
def v0_60_w70 : WordOf .Arabic := [.Ya, .Ba, .Ya, .Nun]
def v0_60_w71 : WordOf .Arabic := [.Alif, .Lam, .Lam, .Ha]
def v0_60_w72 : WordOf .Arabic := [.Lam, .Kaf, .Mim]
def v0_60_w73 : WordOf .Arabic := [.Alif, .Lam, .Alif, .Ya, .Alif, .Ta]
def v0_60_w74 : WordOf .Arabic := [.Lam, .Ain, .Lam, .Kaf, .Mim]
def v0_60_w75 : WordOf .Arabic := [.Ta, .Ain, .Qaf, .Lam, .Waw, .Nun]
def v0_60 : VerseOf .Arabic := [v0_60_w0, v0_60_w1, v0_60_w2, v0_60_w3, v0_60_w4, v0_60_w5, v0_60_w6, v0_60_w7, v0_60_w8, v0_60_w9, v0_60_w10, v0_60_w11, v0_60_w12, v0_60_w13, v0_60_w14, v0_60_w15, v0_60_w16, v0_60_w17, v0_60_w18, v0_60_w19, v0_60_w20, v0_60_w21, v0_60_w22, v0_60_w23, v0_60_w24, v0_60_w25, v0_60_w26, v0_60_w27, v0_60_w28, v0_60_w29, v0_60_w30, v0_60_w31, v0_60_w32, v0_60_w33, v0_60_w34, v0_60_w35, v0_60_w36, v0_60_w37, v0_60_w38, v0_60_w39, v0_60_w40, v0_60_w41, v0_60_w42, v0_60_w43, v0_60_w44, v0_60_w45, v0_60_w46, v0_60_w47, v0_60_w48, v0_60_w49, v0_60_w50, v0_60_w51, v0_60_w52, v0_60_w53, v0_60_w54, v0_60_w55, v0_60_w56, v0_60_w57, v0_60_w58, v0_60_w59, v0_60_w60, v0_60_w61, v0_60_w62, v0_60_w63, v0_60_w64, v0_60_w65, v0_60_w66, v0_60_w67, v0_60_w68, v0_60_w69, v0_60_w70, v0_60_w71, v0_60_w72, v0_60_w73, v0_60_w74, v0_60_w75]
theorem v0_60_pair : verseCount .Arabic v0_60 = 315 ∧ verseTotal .Arabic v0_60 = 22085 := ⟨rfl, rfl⟩

/-- 24:62 (Pym 180, 17586). -/
def v0_61 : VerseOf .Arabic := [
    [.Alif, .Nun, .Mim, .Alif],
    [.Alif, .Lam, .Mim, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Alif, .Mim, .Nun, .Waw, .Alif],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Waw, .Alif, .Dhal, .Alif],
    [.Kaf, .Alif, .Nun, .Waw, .Alif],
    [.Mim, .Ain, .Ha],
    [.Ain, .Lam, .Ya],
    [.Alif, .Mim, .Ra],
    [.Jim, .Alif, .Mim, .Ain],
    [.Lam, .Mim],
    [.Ya, .Dhal, .Ha, .Ba, .Waw, .Alif],
    [.Hha, .Ta, .Ya],
    [.Ya, .Seen, .Ta, .Alif, .Dhal, .Nun, .Waw, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Seen, .Ta, .Alif, .Dhal, .Nun, .Waw, .Nun, .Kaf],
    [.Alif, .Waw, .Lam, .Ya, .Kaf],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Waw, .Mim, .Nun, .Waw, .Nun],
    [.Ba, .Alif, .Lam, .Lam, .Ha],
    [.Waw, .Ra, .Seen, .Waw, .Lam, .Ha],
    [.Fa, .Alif, .Dhal, .Alif],
    [.Alif, .Seen, .Ta, .Alif, .Dhal, .Nun, .Waw, .Kaf],
    [.Lam, .Ba, .Ain, .Dad],
    [.Shin, .Alif, .Nun, .Ha, .Mim],
    [.Fa, .Alif, .Dhal, .Nun],
    [.Lam, .Mim, .Nun],
    [.Shin, .Ya, .Ta],
    [.Mim, .Nun, .Ha, .Mim],
    [.Waw, .Alif, .Seen, .Ta, .Ghain, .Fa, .Ra],
    [.Lam, .Ha, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Nun],
    [.Alif, .Lam, .Lam, .Ha],
    [.Ghain, .Fa, .Waw, .Ra],
    [.Ra, .Hha, .Ya, .Mim]
  ]
theorem v0_61_pair : verseCount .Arabic v0_61 = 180 ∧ verseTotal .Arabic v0_61 = 17586 := ⟨rfl, rfl⟩

/-- 24:63 (Pym 120, 10665). -/
def v0_62 : VerseOf .Arabic := [
    [.Lam, .Alif],
    [.Ta, .Jim, .Ain, .Lam, .Waw, .Alif],
    [.Dal, .Ain, .Alif, .Alif],
    [.Alif, .Lam, .Ra, .Seen, .Waw, .Lam],
    [.Ba, .Ya, .Nun, .Kaf, .Mim],
    [.Kaf, .Dal, .Ain, .Alif, .Alif],
    [.Ba, .Ain, .Dad, .Kaf, .Mim],
    [.Ba, .Ain, .Dad, .Alif],
    [.Qaf, .Dal],
    [.Ya, .Ain, .Lam, .Mim],
    [.Alif, .Lam, .Lam, .Ha],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Ta, .Seen, .Lam, .Lam, .Waw, .Nun],
    [.Mim, .Nun, .Kaf, .Mim],
    [.Lam, .Waw, .Alif, .Dhal, .Alif],
    [.Fa, .Lam, .Ya, .Hha, .Dhal, .Ra],
    [.Alif, .Lam, .Dhal, .Ya, .Nun],
    [.Ya, .Kha, .Alif, .Lam, .Fa, .Waw, .Nun],
    [.Ain, .Nun],
    [.Alif, .Mim, .Ra, .Ha],
    [.Alif, .Nun],
    [.Ta, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Fa, .Ta, .Nun, .Ha],
    [.Alif, .Waw],
    [.Ya, .Sad, .Ya, .Ba, .Ha, .Mim],
    [.Ain, .Dhal, .Alif, .Ba],
    [.Alif, .Lam, .Ya, .Mim]
  ]
theorem v0_62_pair : verseCount .Arabic v0_62 = 120 ∧ verseTotal .Arabic v0_62 = 10665 := ⟨rfl, rfl⟩

/-- 24:64 (Pym 86, 4176). -/
def v0_63 : VerseOf .Arabic := [
    [.Alif, .Lam, .Alif],
    [.Alif, .Nun],
    [.Lam, .Lam, .Ha],
    [.Mim, .Alif],
    [.Fa, .Ya],
    [.Alif, .Lam, .Seen, .Mim, .Alif, .Waw, .Alif, .Ta],
    [.Waw, .Alif, .Lam, .Alif, .Ra, .Dad],
    [.Qaf, .Dal],
    [.Ya, .Ain, .Lam, .Mim],
    [.Mim, .Alif],
    [.Alif, .Nun, .Ta, .Mim],
    [.Ain, .Lam, .Ya, .Ha],
    [.Waw, .Ya, .Waw, .Mim],
    [.Ya, .Ra, .Jim, .Ain, .Waw, .Nun],
    [.Alif, .Lam, .Ya, .Ha],
    [.Fa, .Ya, .Nun, .Ba, .Ya, .Ha, .Mim],
    [.Ba, .Mim, .Alif],
    [.Ain, .Mim, .Lam, .Waw, .Alif],
    [.Waw, .Alif, .Lam, .Lam, .Ha],
    [.Ba, .Kaf, .Lam],
    [.Shin, .Ya, .Alif],
    [.Ain, .Lam, .Ya, .Mim]
  ]
theorem v0_63_pair : verseCount .Arabic v0_63 = 86 ∧ verseTotal .Arabic v0_63 = 4176 := ⟨rfl, rfl⟩
