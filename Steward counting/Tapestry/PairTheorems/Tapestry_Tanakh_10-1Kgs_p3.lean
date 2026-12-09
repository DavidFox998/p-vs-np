/-!
# The Tapestry — Tanakh 10-1Kgs, part 3 of 3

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


/-- 1 Kings 22:38 (Pym 62, 4798). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Tet, .PeFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Lamed, .Qof, .Vav],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Vav, .He, .Zayin, .Nun, .Vav, .Tav],
    [.Resh, .Het, .Tsadi, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 62 ∧ verseTotal .Hebrew v2_0 = 4798 := ⟨rfl, rfl⟩

/-- 1 Kings 22:39 (Pym 84, 6043). -/
def v2_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.He, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 84 ∧ verseTotal .Hebrew v2_1 = 6043 := ⟨rfl, rfl⟩

/-- 1 Kings 22:40 (Pym 35, 1904). -/
def v2_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Het, .Alef, .Bet],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 35 ∧ verseTotal .Hebrew v2_2 = 1904 := ⟨rfl, rfl⟩

/-- 1 Kings 22:41 (Pym 43, 2448). -/
def v2_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Shin, .Nun, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Lamed, .Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 43 ∧ verseTotal .Hebrew v2_3 = 2448 := ⟨rfl, rfl⟩

/-- 1 Kings 22:42 (Pym 65, 5195). -/
def v2_4 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Ayin, .Zayin, .Vav, .Bet, .He],
    [.Bet, .Tav],
    [.Shin, .Lamed, .Het, .Yod]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 65 ∧ verseTotal .Hebrew v2_4 = 5195 := ⟨rfl, rfl⟩

/-- 1 Kings 22:43 (Pym 43, 2339). -/
def v2_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 43 ∧ verseTotal .Hebrew v2_5 = 2339 := ⟨rfl, rfl⟩

/-- 1 Kings 22:44 (Pym 36, 1928). -/
def v2_6 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Bet, .Bet, .Mem, .Vav, .Tav]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 36 ∧ verseTotal .Hebrew v2_6 = 1928 := ⟨rfl, rfl⟩

/-- 1 Kings 22:45 (Pym 21, 1537). -/
def v2_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 21 ∧ verseTotal .Hebrew v2_7 = 1537 := ⟨rfl, rfl⟩

/-- 1 Kings 22:46 (Pym 70, 4856). -/
def v2_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.He, .Lamed, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 70 ∧ verseTotal .Hebrew v2_8 = 4856 := ⟨rfl, rfl⟩

/-- 1 Kings 22:47 (Pym 35, 2878). -/
def v2_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Resh],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Ayin, .Resh],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 35 ∧ verseTotal .Hebrew v2_9 = 2878 := ⟨rfl, rfl⟩

/-- 1 Kings 22:48 (Pym 18, 442). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Alef, .Dalet, .Vav, .MemFinal],
    [.Nun, .Tsadi, .Bet],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 18 ∧ verseTotal .Hebrew v2_10 = 442 := ⟨rfl, rfl⟩

/-- 1 Kings 22:49 (Pym 60, 5062). -/
def v2_11 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Vav, .Pe, .Yod, .Resh, .He],
    [.Lamed, .Zayin, .He, .Bet],
    [.Vav, .Lamed, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Bet, .Resh, .He],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Bet, .Ayin, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Bet, .Resh]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 60 ∧ verseTotal .Hebrew v2_11 = 5062 := ⟨rfl, rfl⟩

/-- 1 Kings 22:50 (Pym 58, 2083). -/
def v2_12 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Alef, .Mem, .Resh],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Bet, .Alef, .Nun, .Yod, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 58 ∧ verseTotal .Hebrew v2_12 = 2083 := ⟨rfl, rfl⟩

/-- 1 Kings 22:51 (Pym 59, 3688). -/
def v2_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 59 ∧ verseTotal .Hebrew v2_13 = 3688 := ⟨rfl, rfl⟩

/-- 1 Kings 22:52 (Pym 71, 5236). -/
def v2_14 : VerseOf .Hebrew := [
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 71 ∧ verseTotal .Hebrew v2_14 = 5236 := ⟨rfl, rfl⟩

/-- 1 Kings 22:53 (Pym 66, 3562). -/
def v2_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Mem, .Vav],
    [.Vav, .Bet, .Dalet, .Resh, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 66 ∧ verseTotal .Hebrew v2_15 = 3562 := ⟨rfl, rfl⟩

/-- 1 Kings 22:54 (Pym 53, 3516). -/
def v2_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Kaf, .Ayin, .Samekh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 53 ∧ verseTotal .Hebrew v2_16 = 3516 := ⟨rfl, rfl⟩
