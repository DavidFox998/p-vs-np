/-!
# The Tapestry — Tanakh 08-1Sam, part 2 of 3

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


/-- 1 Samuel 16:18 (Pym 87, 4687). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .NunFinal],
    [.Lamed, .Yod, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Lamed, .Het, .Mem, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Nun, .Gimel, .NunFinal],
    [.Vav, .Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Bet, .Vav, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Yod, .Shin],
    [.Tav, .Alef, .Resh],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 87 ∧ verseTotal .Hebrew v1_0 = 4687 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:19 (Pym 47, 2955). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Het, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tsadi, .Alef, .NunFinal]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 47 ∧ verseTotal .Hebrew v1_1 = 2955 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:20 (Pym 52, 1880). -/
def v1_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .Shin, .Yod],
    [.Het, .Mem, .Vav, .Resh],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Nun, .Alef, .Dalet],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Gimel, .Dalet, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Bet, .Yod, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 52 ∧ verseTotal .Hebrew v1_2 = 1880 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:21 (Pym 46, 1305). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .He, .Bet, .He, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 46 ∧ verseTotal .Hebrew v1_3 = 1305 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:22 (Pym 43, 2033). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Nun, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 43 ∧ verseTotal .Hebrew v1_4 = 2033 := ⟨rfl, rfl⟩

/-- 1 Samuel 16:23 (Pym 76, 3655). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Lamed, .Qof, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Vav, .Resh],
    [.Vav, .Nun, .Gimel, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Resh, .Vav, .Het],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .Vav],
    [.Vav, .Samekh, .Resh, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.He, .Resh, .Ayin, .He]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 76 ∧ verseTotal .Hebrew v1_5 = 3655 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:1 (Pym 72, 3739). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Shin, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Vav, .Kaf, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Ayin, .Zayin, .Qof, .He],
    [.Bet, .Alef, .Pe, .Samekh],
    [.Dalet, .Mem, .Yod, .MemFinal]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 72 ∧ verseTotal .Hebrew v1_6 = 3739 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:2 (Pym 54, 3757). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Mem, .Qof],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 54 ∧ verseTotal .Hebrew v1_7 = 3757 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:3 (Pym 50, 2469). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .He, .Resh],
    [.Mem, .Zayin, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .He, .Resh],
    [.Mem, .Zayin, .He],
    [.Vav, .He, .Gimel, .Yod, .Alef],
    [.Bet, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 50 ∧ verseTotal .Hebrew v1_8 = 2469 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:4 (Pym 48, 4837). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Het, .Nun, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Gimel, .Lamed, .Yod, .Tav],
    [.Shin, .Mem, .Vav],
    [.Mem, .Gimel, .Tav],
    [.Gimel, .Bet, .He, .Vav],
    [.Shin, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Zayin, .Resh, .Tav]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 48 ∧ verseTotal .Hebrew v1_9 = 4837 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:5 (Pym 63, 6435). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Vav, .Bet, .Ayin],
    [.Nun, .Het, .Shin, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Shin, .Resh, .Yod, .Vav, .NunFinal],
    [.Qof, .Shin, .Qof, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Bet, .Vav, .Shin],
    [.Vav, .Mem, .Shin, .Qof, .Lamed],
    [.He, .Shin, .Resh, .Yod, .Vav, .NunFinal],
    [.Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 63 ∧ verseTotal .Hebrew v1_10 = 6435 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:6 (Pym 34, 3083). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Het, .Tav],
    [.Nun, .Het, .Shin, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Kaf, .Yod, .Dalet, .Vav, .NunFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.Kaf, .Tav, .Pe, .Yod, .Vav]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 34 ∧ verseTotal .Hebrew v1_11 = 3083 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:7 (Pym 59, 4569). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Het, .TsadiFinal],
    [.Het, .Nun, .Yod, .Tav, .Vav],
    [.Kaf, .Mem, .Nun, .Vav, .Resh],
    [.Alef, .Resh, .Gimel, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .Bet, .Tav],
    [.Het, .Nun, .Yod, .Tav, .Vav],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Nun, .Shin, .Alef],
    [.He, .Tsadi, .Nun, .He],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 59 ∧ verseTotal .Hebrew v1_12 = 4569 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:8 (Pym 90, 5854). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Tav, .Tsadi, .Alef, .Vav],
    [.Lamed, .Ayin, .Resh, .KafFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 90 ∧ verseTotal .Hebrew v1_13 = 5854 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:9 (Pym 78, 3405). -/
def v1_14 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Yod],
    [.Vav, .He, .Yod, .Yod, .Nun, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Vav],
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod, .Vav],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav, .Nun, .Vav]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 78 ∧ verseTotal .Hebrew v1_14 = 3405 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:10 (Pym 56, 4565). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Het, .Resh, .Pe, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Resh, .Kaf, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Tav, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .He],
    [.Yod, .Het, .Dalet]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 56 ∧ verseTotal .Hebrew v1_15 = 4565 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:11 (Pym 46, 3541). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Het, .Tav, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 46 ∧ verseTotal .Hebrew v1_16 = 3541 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:12 (Pym 71, 4146). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Pe, .Resh, .Tav, .Yod],
    [.He, .Zayin, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Shin, .Mem, .Vav],
    [.Yod, .Shin, .Yod],
    [.Vav, .Lamed, .Vav],
    [.Shin, .Mem, .Nun, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Bet, .Yod, .Mem, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Alef],
    [.Bet, .Alef, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 71 ∧ verseTotal .Hebrew v1_17 = 4146 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:13 (Pym 94, 6226). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Yod],
    [.He, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Shin, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Vav, .Mem, .Shin, .Nun, .He, .Vav],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod],
    [.Shin, .Mem, .He]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 94 ∧ verseTotal .Hebrew v1_18 = 6226 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:14 (Pym 34, 1546). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.He, .Vav, .Alef],
    [.He, .Qof, .Tet, .NunFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.He, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 34 ∧ verseTotal .Hebrew v1_19 = 1546 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:15 (Pym 37, 2617). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Shin, .Bet],
    [.Mem, .Ayin, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 37 ∧ verseTotal .Hebrew v1_20 = 2617 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:16 (Pym 34, 2689). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Vav, .He, .Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 34 ∧ verseTotal .Hebrew v1_21 = 2689 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:17 (Pym 61, 2715). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Yod],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Nun, .Vav],
    [.Qof, .Het],
    [.Nun, .Alef],
    [.Lamed, .Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Yod, .Pe, .Tav],
    [.He, .Qof, .Lamed, .Yod, .Alef],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .He],
    [.Lamed, .Het, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Resh, .TsadiFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Lamed, .Alef, .Het, .Yod, .KafFinal]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 61 ∧ verseTotal .Hebrew v1_22 = 2715 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:18 (Pym 57, 5893). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Het, .Resh, .Tsadi, .Yod],
    [.He, .Het, .Lamed, .Bet],
    [.He, .Alef, .Lamed, .He],
    [.Tav, .Bet, .Yod, .Alef],
    [.Lamed, .Shin, .Resh],
    [.He, .Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Tav, .Pe, .Qof, .Dalet],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Bet, .Tav, .MemFinal],
    [.Tav, .Qof, .Het]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 57 ∧ verseTotal .Hebrew v1_23 = 5893 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:19 (Pym 42, 2708). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .He, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Mem, .Qof],
    [.He, .Alef, .Lamed, .He],
    [.Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 42 ∧ verseTotal .Hebrew v1_24 = 2708 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:20 (Pym 84, 4657). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Tet, .Shin],
    [.Alef, .Tav],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Resh],
    [.Vav, .Yod, .Shin, .Alef],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav],
    [.Yod, .Shin, .Yod],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Ayin, .Gimel, .Lamed, .He],
    [.Vav, .He, .Het, .Yod, .Lamed],
    [.He, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .He],
    [.Vav, .He, .Resh, .Ayin, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 84 ∧ verseTotal .Hebrew v1_25 = 4657 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:21 (Pym 32, 3504). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Resh, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .Kaf, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Mem, .Ayin, .Resh, .Kaf, .He]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 32 ∧ verseTotal .Hebrew v1_26 = 3504 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:22 (Pym 61, 3239). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Shin, .Vav, .Mem, .Resh],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 61 ∧ verseTotal .Hebrew v1_27 = 3239 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:23 (Pym 78, 5661). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Vav, .Lamed, .He],
    [.Gimel, .Lamed, .Yod, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Shin, .Mem, .Vav],
    [.Mem, .Gimel, .Tav],
    [.Mem, .Mem, .Ayin, .Resh, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 78 ∧ verseTotal .Hebrew v1_28 = 5661 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:24 (Pym 42, 2870). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Resh, .Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 42 ∧ verseTotal .Hebrew v1_29 = 2870 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:25 (Pym 113, 9351). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Ayin, .Lamed, .He],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Het, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .He],
    [.Vav, .He, .Yod, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .Nun, .Vav],
    [.Yod, .Ayin, .Shin, .Resh, .Nun, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Shin, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .He],
    [.Het, .Pe, .Shin, .Yod],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 113 ∧ verseTotal .Hebrew v1_30 = 9351 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:26 (Pym 110, 7529). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.He, .Lamed, .Zayin],
    [.Vav, .He, .Samekh, .Yod, .Resh],
    [.Het, .Resh, .Pe, .He],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.He, .Ayin, .Resh, .Lamed],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Het, .Resh, .PeFinal],
    [.Mem, .Ayin, .Resh, .Kaf, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 110 ∧ verseTotal .Hebrew v1_31 = 7529 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:27 (Pym 38, 2260). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .Nun, .Vav]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 38 ∧ verseTotal .Hebrew v1_32 = 2260 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:28 (Pym 129, 7347). -/
def v1_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Yod, .Resh, .Dalet, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Yod],
    [.Nun, .Tet, .Shin, .Tav],
    [.Mem, .Ayin, .Tet],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.He, .He, .Nun, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Dalet, .Nun, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Ayin],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Resh, .Alef, .Vav, .Tav],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .Resh, .Dalet, .Tav]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 129 ∧ verseTotal .Hebrew v1_33 = 7347 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:29 (Pym 28, 1841). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Ayin, .Tav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Dalet, .Bet, .Resh],
    [.He, .Vav, .Alef]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 28 ∧ verseTotal .Hebrew v1_34 = 1841 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:30 (Pym 51, 2499). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet],
    [.Mem, .Alef, .Tsadi, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Alef, .Het, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Shin, .Bet, .He, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 51 ∧ verseTotal .Hebrew v1_35 = 2499 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:31 (Pym 40, 2085). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Qof, .Het, .He, .Vav]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 40 ∧ verseTotal .Hebrew v1_36 = 2085 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:32 (Pym 51, 2225). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Pe, .Lamed],
    [.Lamed, .Bet],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Lamed, .KafFinal],
    [.Vav, .Nun, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.He, .Zayin, .He]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 51 ∧ verseTotal .Hebrew v1_37 = 2225 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:33 (Pym 69, 4292). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Mem, .Nun, .Ayin, .Resh, .Yod, .Vav]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 69 ∧ verseTotal .Hebrew v1_38 = 4292 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:34 (Pym 58, 2852). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Resh, .Ayin, .He],
    [.He, .Yod, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Bet, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Alef],
    [.He, .Alef, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Vav, .Bet],
    [.Vav, .Nun, .Shin, .Alef],
    [.Shin, .He],
    [.Mem, .He, .Ayin, .Dalet, .Resh]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 58 ∧ verseTotal .Hebrew v1_39 = 2852 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:35 (Pym 59, 3757). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .He, .Kaf, .Tav, .Yod, .Vav],
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod],
    [.Mem, .Pe, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .He, .Het, .Zayin, .Qof, .Tav, .Yod],
    [.Bet, .Zayin, .Qof, .Nun, .Vav],
    [.Vav, .He, .Kaf, .Tav, .Yod, .Vav],
    [.Vav, .He, .Mem, .Yod, .Tav, .Yod, .Vav]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 59 ∧ verseTotal .Hebrew v1_40 = 3757 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:36 (Pym 64, 3339). -/
def v1_41 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Yod],
    [.Gimel, .MemFinal],
    [.He, .Dalet, .Vav, .Bet],
    [.He, .Kaf, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.He, .Ayin, .Resh, .Lamed],
    [.He, .Zayin, .He],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Resh, .PeFinal],
    [.Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 64 ∧ verseTotal .Hebrew v1_41 = 3339 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:37 (Pym 83, 3313). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Lamed, .Nun, .Yod],
    [.Mem, .Yod, .Dalet],
    [.He, .Alef, .Resh, .Yod],
    [.Vav, .Mem, .Yod, .Dalet],
    [.He, .Dalet, .Bet],
    [.He, .Vav, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Yod, .Dalet],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 83 ∧ verseTotal .Hebrew v1_42 = 3313 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:38 (Pym 49, 4530). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Dalet, .Yod, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Qof, .Vav, .Bet, .Ayin],
    [.Nun, .Het, .Shin, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Alef, .Tav, .Vav],
    [.Shin, .Resh, .Yod, .Vav, .NunFinal]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 49 ∧ verseTotal .Hebrew v1_43 = 4530 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:39 (Pym 87, 4113). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Gimel, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Het, .Resh, .Bet, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Mem, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Lamed],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Yod, .Tav, .Yod],
    [.Vav, .Yod, .Samekh, .Resh, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 87 ∧ verseTotal .Hebrew v1_44 = 4113 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:40 (Pym 87, 4664). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Qof, .Lamed, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Lamed, .Vav],
    [.Het, .Mem, .Shin, .He],
    [.Het, .Lamed, .Qof, .Yod],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Nun, .Het, .Lamed],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Bet, .Yod, .Lamed, .Qof, .Vav, .Tet],
    [.Vav, .Qof, .Lamed, .Ayin, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Lamed],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 87 ∧ verseTotal .Hebrew v1_45 = 4664 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:41 (Pym 39, 2298). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Nun, .Shin, .Alef],
    [.He, .Tsadi, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 39 ∧ verseTotal .Hebrew v1_46 = 2298 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:42 (Pym 49, 2457). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Tet],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Bet, .Zayin, .He, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Nun, .Ayin, .Resh],
    [.Vav, .Alef, .Dalet, .Mem, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Pe, .He],
    [.Mem, .Resh, .Alef, .He]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 49 ∧ verseTotal .Hebrew v1_47 = 2457 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:43 (Pym 62, 3793). -/
def v1_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.He, .Kaf, .Lamed, .Bet],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Mem, .Qof, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Qof, .Lamed, .Lamed],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 62 ∧ verseTotal .Hebrew v1_48 = 3793 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:44 (Pym 52, 3986). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Kaf, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .KafFinal],
    [.Lamed, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .He, .Mem, .Tav],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 52 ∧ verseTotal .Hebrew v1_49 = 3986 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:45 (Pym 86, 5893). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Het, .Nun, .Yod, .Tav],
    [.Vav, .Bet, .Kaf, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Ayin, .Resh, .Kaf, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Het, .Resh, .Pe, .Tav]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 86 ∧ verseTotal .Hebrew v1_50 = 5893 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:46 (Pym 112, 7617). -/
def v1_51 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Yod, .Samekh, .Gimel, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Vav, .He, .Kaf, .Yod, .Tav, .KafFinal],
    [.Vav, .He, .Samekh, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Pe, .Gimel, .Resh],
    [.Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 112 ∧ verseTotal .Hebrew v1_51 = 7617 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:47 (Pym 64, 2732). -/
def v1_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Het, .Nun, .Yod, .Tav],
    [.Yod, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet, .Nun, .Vav]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 64 ∧ verseTotal .Hebrew v1_52 = 2732 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:48 (Pym 60, 4627). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Qof, .MemFinal],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Mem, .He, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 60 ∧ verseTotal .Hebrew v1_53 = 4627 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:49 (Pym 79, 4454). -/
def v1_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.He, .Kaf, .Lamed, .Yod],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .Qof, .Lamed, .Ayin],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Het, .Vav],
    [.Vav, .Tav, .Tet, .Bet, .Ayin],
    [.He, .Alef, .Bet, .NunFinal],
    [.Bet, .Mem, .Tsadi, .Het, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 79 ∧ verseTotal .Hebrew v1_54 = 4454 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:50 (Pym 56, 3369). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Bet, .Qof, .Lamed, .Ayin],
    [.Vav, .Bet, .Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Vav, .Het, .Resh, .Bet],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 56 ∧ verseTotal .Hebrew v1_55 = 3369 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:51 (Pym 87, 7552). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Lamed],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Pe, .He],
    [.Mem, .Tav, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Mem, .Tav, .Tav, .He, .Vav],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Bet, .He],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh, .Vav]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 87 ∧ verseTotal .Hebrew v1_56 = 7552 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:52 (Pym 98, 7072). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Ayin, .Vav],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef, .KafFinal],
    [.Gimel, .Yod, .Alef],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Tav],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 98 ∧ verseTotal .Hebrew v1_57 = 7072 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:53 (Pym 40, 3116). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Dalet, .Lamed, .Qof],
    [.Alef, .Het, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 40 ∧ verseTotal .Hebrew v1_58 = 3116 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:54 (Pym 44, 3338). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Alef, .He, .Lamed, .Vav]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 44 ∧ verseTotal .Hebrew v1_59 = 3338 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:55 (Pym 84, 6465). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Nun, .Resh],
    [.Shin, .Resh],
    [.He, .Tsadi, .Bet, .Alef],
    [.Bet, .NunFinal],
    [.Mem, .Yod],
    [.Zayin, .He],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Nun, .Resh],
    [.Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 84 ∧ verseTotal .Hebrew v1_60 = 6465 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:56 (Pym 25, 1348). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Alef, .Lamed],
    [.Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Mem, .Yod],
    [.Zayin, .He],
    [.He, .Ayin, .Lamed, .MemFinal]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 25 ∧ verseTotal .Hebrew v1_61 = 1348 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:57 (Pym 60, 4720). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Shin, .Vav, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav, .Vav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Resh, .Alef, .Shin],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 60 ∧ verseTotal .Hebrew v1_62 = 4720 := ⟨rfl, rfl⟩

/-- 1 Samuel 17:58 (Pym 49, 2718). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .NunFinal],
    [.Mem, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Lamed, .Het, .Mem, .Yod]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 49 ∧ verseTotal .Hebrew v1_63 = 2718 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:1 (Pym 58, 4176). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Tav, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Nun, .Pe, .Shin],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Nun, .Qof, .Shin, .Resh, .He],
    [.Bet, .Nun, .Pe, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .He, .Bet, .Vav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Kaf, .Nun, .Pe, .Shin, .Vav]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 58 ∧ verseTotal .Hebrew v1_64 = 4176 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:2 (Pym 36, 1859). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .He, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 36 ∧ verseTotal .Hebrew v1_65 = 1859 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:3 (Pym 33, 3068). -/
def v1_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Alef, .He, .Bet, .Tav, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Nun, .Pe, .Shin, .Vav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 33 ∧ verseTotal .Hebrew v1_66 = 3068 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:4 (Pym 62, 4565). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Shin, .Tet],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Ayin, .Yod, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Mem, .Dalet, .Yod, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Shin, .Tav, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Het, .Gimel, .Resh, .Vav]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 62 ∧ verseTotal .Hebrew v1_67 = 4565 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:5 (Pym 81, 4036). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Yod, .Shin, .Kaf, .Yod, .Lamed],
    [.Vav, .Yod, .Shin, .Mem, .He, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 81 ∧ verseTotal .Hebrew v1_68 = 4036 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:6 (Pym 92, 7740). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Vav, .Alef, .MemFinal],
    [.Bet, .Shin, .Vav, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Tav, .Tsadi, .Alef, .Nun, .He],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Shin, .Vav, .Resh],
    [.Vav, .He, .Mem, .Het, .Lamed, .Vav, .Tav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Tav, .Pe, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Vav, .Bet, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 92 ∧ verseTotal .Hebrew v1_69 = 7740 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:7 (Pym 48, 3680). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Nun, .Yod, .Nun, .He],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Mem, .Shin, .Het, .Qof, .Vav, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .NunFinal],
    [.He, .Kaf, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Alef, .Lamed, .Pe, .Vav],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Bet, .Resh, .Bet, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 48 ∧ verseTotal .Hebrew v1_70 = 3680 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:8 (Pym 74, 3682). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Resh, .Bet, .Bet, .Vav, .Tav],
    [.Vav, .Lamed, .Yod],
    [.Nun, .Tav, .Nun, .Vav],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .KafFinal],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 74 ∧ verseTotal .Hebrew v1_71 = 3682 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:9 (Pym 30, 1074). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .He, .Lamed, .Alef, .He]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 30 ∧ verseTotal .Hebrew v1_72 = 1074 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:10 (Pym 78, 4661). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Tav, .Tsadi, .Lamed, .Het],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Mem, .Nun, .Gimel, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Vav, .He, .Het, .Nun, .Yod, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 78 ∧ verseTotal .Hebrew v1_73 = 4661 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:11 (Pym 49, 2401). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Kaf, .He],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Vav, .Bet, .Qof, .Yod, .Resh],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 49 ∧ verseTotal .Hebrew v1_74 = 2401 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:12 (Pym 38, 1723). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Mem, .Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Samekh, .Resh]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 38 ∧ verseTotal .Hebrew v1_75 = 1723 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:13 (Pym 42, 2205). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh, .He, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .He, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 42 ∧ verseTotal .Hebrew v1_76 = 2205 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:14 (Pym 27, 903). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 27 ∧ verseTotal .Hebrew v1_77 = 903 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:15 (Pym 31, 1917). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Gimel, .Resh],
    [.Mem, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 31 ∧ verseTotal .Hebrew v1_78 = 1917 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:16 (Pym 40, 1429). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .He, .Bet],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Vav, .Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 40 ∧ verseTotal .Hebrew v1_79 = 1429 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:17 (Pym 101, 5864). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.He, .Nun, .He],
    [.Bet, .Tav, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Resh, .Bet],
    [.Alef, .Tav, .He],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Shin, .He],
    [.Alef, .KafFinal],
    [.He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .NunFinal],
    [.Het, .Yod, .Lamed],
    [.Vav, .He, .Lamed, .Het, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Bet, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Bet, .Vav],
    [.Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 101 ∧ verseTotal .Hebrew v1_80 = 5864 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:18 (Pym 53, 2867). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Mem, .Yod],
    [.Het, .Yod, .Yod],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Alef, .Bet, .Yod],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Het, .Tav, .NunFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 53 ∧ verseTotal .Hebrew v1_81 = 2867 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:19 (Pym 49, 4430). -/
def v1_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Tav],
    [.Tav, .Tav],
    [.Alef, .Tav],
    [.Mem, .Resh, .Bet],
    [.Bet, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .He, .Yod, .Alef],
    [.Nun, .Tav, .Nun, .He],
    [.Lamed, .Ayin, .Dalet, .Resh, .Yod, .Alef, .Lamed],
    [.He, .Mem, .Het, .Lamed, .Tav, .Yod],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 49 ∧ verseTotal .Hebrew v1_82 = 4430 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:20 (Pym 44, 2939). -/
def v1_83 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .He, .Bet],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Shin, .Resh],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 44 ∧ verseTotal .Hebrew v1_83 = 2939 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:21 (Pym 71, 6094). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav, .Nun, .Nun, .He],
    [.Lamed, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Mem, .Vav, .Qof, .Shin],
    [.Vav, .Tav, .He, .Yod],
    [.Bet, .Vav],
    [.Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Shin, .Tav, .Yod, .MemFinal],
    [.Tav, .Tav, .Het, .Tav, .NunFinal],
    [.Bet, .Yod],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 71 ∧ verseTotal .Hebrew v1_84 = 6094 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:22 (Pym 68, 3474). -/
def v1_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Lamed, .Tet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .He, .Bet, .Vav, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Tav, .Het, .Tav, .NunFinal],
    [.Bet, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 68 ∧ verseTotal .Hebrew v1_85 = 3474 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:23 (Pym 78, 4145). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.He, .Nun, .Qof, .Lamed, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.He, .Tav, .Het, .Tav, .NunFinal],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Resh, .Shin],
    [.Vav, .Nun, .Qof, .Lamed, .He]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 78 ∧ verseTotal .Hebrew v1_86 = 4145 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:24 (Pym 35, 1296). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Dalet, .Bet, .Resh],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 35 ∧ verseTotal .Hebrew v1_87 = 1296 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:25 (Pym 92, 6004). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Bet, .Mem, .He, .Resh],
    [.Kaf, .Yod],
    [.Bet, .Mem, .Alef, .He],
    [.Ayin, .Resh, .Lamed, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .He, .Nun, .Qof, .MemFinal],
    [.Bet, .Alef, .Yod, .Bet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Het, .Shin, .Bet],
    [.Lamed, .He, .Pe, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 92 ∧ verseTotal .Hebrew v1_88 = 6004 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:26 (Pym 64, 2955). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Resh],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .He, .Tav, .Het, .Tav, .NunFinal],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Lamed, .Alef, .Vav],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 64 ∧ verseTotal .Hebrew v1_89 = 2955 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:27 (Pym 98, 6832). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Vav, .Yod, .KafFinal],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Lamed, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Alef, .Vav, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Tav, .Het, .Tav, .NunFinal],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 98 ∧ verseTotal .Hebrew v1_90 = 6832 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:28 (Pym 40, 2088). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .He, .Bet, .Tav, .He, .Vav]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 40 ∧ verseTotal .Hebrew v1_91 = 2088 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:29 (Pym 45, 1950). -/
def v1_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Resh, .Alef],
    [.Mem, .Pe, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Yod, .Bet],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 45 ∧ verseTotal .Hebrew v1_92 = 1950 := ⟨rfl, rfl⟩

/-- 1 Samuel 18:30 (Pym 53, 3693). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Shin, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Tsadi, .Alef, .Tav, .MemFinal],
    [.Shin, .Kaf, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Yod, .Qof, .Resh],
    [.Shin, .Mem, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 53 ∧ verseTotal .Hebrew v1_93 = 3693 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:1 (Pym 62, 3398). -/
def v1_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 62 ∧ verseTotal .Hebrew v1_94 = 3398 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:2 (Pym 64, 5384). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Bet, .Qof, .Shin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Lamed, .He, .Mem, .Yod, .Tav, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Shin, .Mem, .Resh],
    [.Nun, .Alef],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Vav, .Nun, .Het, .Bet, .Alef, .Tav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 64 ∧ verseTotal .Hebrew v1_95 = 5384 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:3 (Pym 62, 3794). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Tsadi, .Alef],
    [.Vav, .Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Lamed, .Yod, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Bet, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Mem, .He],
    [.Vav, .He, .Gimel, .Dalet, .Tav, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 62 ∧ verseTotal .Hebrew v1_96 = 3794 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:4 (Pym 82, 2430). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Tet, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Het, .Tet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Alef],
    [.Het, .Tet, .Alef],
    [.Lamed, .KafFinal],
    [.Vav, .Kaf, .Yod],
    [.Mem, .Ayin, .Shin, .Yod, .Vav],
    [.Tet, .Vav, .Bet],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 82 ∧ verseTotal .Hebrew v1_97 = 2430 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:5 (Pym 87, 7493). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .Kaf, .Pe, .Vav],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Yod, .Tav],
    [.Vav, .Tav, .Shin, .Mem, .Het],
    [.Vav, .Lamed, .Mem, .He],
    [.Tav, .Het, .Tet, .Alef],
    [.Bet, .Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Het, .Nun, .MemFinal]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 87 ∧ verseTotal .Hebrew v1_98 = 7493 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:6 (Pym 40, 2688). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 40 ∧ verseTotal .Hebrew v1_99 = 2688 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:7 (Pym 82, 4918). -/
def v1_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Alef, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 82 ∧ verseTotal .Hebrew v1_100 = 4918 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:8 (Pym 59, 2722). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Vav, .Samekh, .PeFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Bet, .He, .MemFinal],
    [.Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 59 ∧ verseTotal .Hebrew v1_101 = 2722 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:9 (Pym 54, 2741). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Yod, .Vav, .Shin, .Bet],
    [.Vav, .Het, .Nun, .Yod, .Tav, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Mem, .Nun, .Gimel, .NunFinal],
    [.Bet, .Yod, .Dalet]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 54 ∧ verseTotal .Hebrew v1_102 = 2741 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:10 (Pym 74, 4378). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Bet, .Het, .Nun, .Yod, .Tav],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Vav, .Bet, .Qof, .Yod, .Resh],
    [.Vav, .Yod, .Pe, .Tet, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Nun, .Samekh],
    [.Vav, .Yod, .Mem, .Lamed, .Tet],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 74 ∧ verseTotal .Hebrew v1_103 = 4378 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:11 (Pym 90, 6513). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Lamed, .He, .Mem, .Yod, .Tav, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Alef, .Shin, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .Nun, .KafFinal],
    [.Mem, .Mem, .Lamed, .Tet],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Mem, .Het, .Resh],
    [.Alef, .Tav, .He],
    [.Mem, .Vav, .Mem, .Tav]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 90 ∧ verseTotal .Hebrew v1_104 = 6513 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:12 (Pym 35, 1687). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Dalet],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Vav, .Yod, .Mem, .Lamed, .Tet]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 35 ∧ verseTotal .Hebrew v1_105 = 1687 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:13 (Pym 56, 5156). -/
def v1_106 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Tet, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Bet, .Yod, .Resh],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Shin, .Mem, .He],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Yod, .Vav],
    [.Vav, .Tav, .Kaf, .Samekh],
    [.Bet, .Bet, .Gimel, .Dalet]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 56 ∧ verseTotal .Hebrew v1_106 = 5156 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:14 (Pym 35, 2487). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Het, .Lamed, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 35 ∧ verseTotal .Hebrew v1_107 = 2487 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:15 (Pym 51, 3657). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Tet, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .He, .Mem, .Tav, .Vav]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 51 ∧ verseTotal .Hebrew v1_108 = 3657 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:16 (Pym 45, 2389). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Tet, .He],
    [.Vav, .Kaf, .Bet, .Yod, .Resh],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Yod, .Vav]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 45 ∧ verseTotal .Hebrew v1_109 = 2389 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:17 (Pym 81, 5181). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Lamed, .Mem, .He],
    [.Kaf, .Kaf, .He],
    [.Resh, .Mem, .Yod, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .Shin, .Lamed, .Het, .Yod],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod],
    [.Vav, .Yod, .Mem, .Lamed, .Tet],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Vav, .Alef],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Lamed, .Mem, .He],
    [.Alef, .Mem, .Yod, .Tav, .KafFinal]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 81 ∧ verseTotal .Hebrew v1_110 = 5181 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:18 (Pym 73, 4414). -/
def v1_111 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Bet, .Resh, .Het],
    [.Vav, .Yod, .Mem, .Lamed, .Tet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Resh, .Mem, .Tav, .He],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Vav, .Yod, .Tav]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 73 ∧ verseTotal .Hebrew v1_111 = 4414 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:19 (Pym 28, 1450). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Nun, .Vav, .Yod, .Tav],
    [.Bet, .Resh, .Mem, .He]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 28 ∧ verseTotal .Hebrew v1_112 = 1450 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:20 (Pym 98, 5780). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Lamed, .He, .Qof, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Ayin, .Mem, .Dalet],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 98 ∧ verseTotal .Hebrew v1_113 = 5780 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:21 (Pym 74, 3954). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 74 ∧ verseTotal .Hebrew v1_114 = 3954 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:22 (Pym 75, 4078). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Resh, .Mem, .Tav, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Kaf, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Pe, .He],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Bet, .Nun, .Vav, .Yod, .Tav],
    [.Bet, .Resh, .Mem, .He]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 75 ∧ verseTotal .Hebrew v1_115 = 4078 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:23 (Pym 65, 3436). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Vav, .Yod, .Tav],
    [.Bet, .Resh, .Mem, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Vav],
    [.Bet, .Nun, .Vav, .Yod, .Tav],
    [.Bet, .Resh, .Mem, .He]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 65 ∧ verseTotal .Hebrew v1_116 = 3436 := ⟨rfl, rfl⟩

/-- 1 Samuel 19:24 (Pym 82, 3173). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Shin, .Tet],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Resh, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Gimel, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Nun, .Bet, .Yod, .Alef, .MemFinal]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 82 ∧ verseTotal .Hebrew v1_117 = 3173 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:1 (Pym 77, 4967). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Nun, .Vav, .Vav, .Tav],
    [.Bet, .Resh, .Mem, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Mem, .He],
    [.Ayin, .Vav, .Nun, .Yod],
    [.Vav, .Mem, .He],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 77 ∧ verseTotal .Hebrew v1_118 = 4967 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:2 (Pym 89, 4969). -/
def v1_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav],
    [.He, .Nun, .He],
    [.Lamed, .Vav],
    [.Ayin, .Shin, .He],
    [.Alef, .Bet, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Qof, .Tet, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Lamed, .He],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .Yod],
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.Yod, .Samekh, .Tav, .Yod, .Resh],
    [.Alef, .Bet, .Yod],
    [.Mem, .Mem, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .Alef, .Tav]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 89 ∧ verseTotal .Hebrew v1_119 = 4969 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:3 (Pym 102, 5026). -/
def v1_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Ayin, .Vav, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Dalet, .Ayin],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Ayin],
    [.Zayin, .Alef, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Pe, .NunFinal],
    [.Yod, .Ayin, .Tsadi, .Bet],
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Pe, .Shin, .Ayin],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Vav, .Tav]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 102 ∧ verseTotal .Hebrew v1_120 = 5026 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:4 (Pym 33, 2391). -/
def v1_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 33 ∧ verseTotal .Hebrew v1_121 = 2391 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:5 (Pym 77, 6074). -/
def v1_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .He],
    [.Het, .Dalet, .Shin],
    [.Mem, .Het, .Resh],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Shin, .Bet],
    [.Alef, .Shin, .Bet],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Nun, .Yod],
    [.Vav, .Nun, .Samekh, .Tav, .Resh, .Tav, .Yod],
    [.Bet, .Shin, .Dalet, .He],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.He, .Shin, .Lamed, .Shin, .Yod, .Tav]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 77 ∧ verseTotal .Hebrew v1_122 = 6074 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:6 (Pym 70, 4187). -/
def v1_123 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Pe, .Qof, .Dalet],
    [.Yod, .Pe, .Qof, .Dalet, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Nun, .Shin, .Alef, .Lamed],
    [.Nun, .Shin, .Alef, .Lamed],
    [.Mem, .Mem, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Resh, .Vav, .TsadiFinal],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Kaf, .Yod],
    [.Zayin, .Bet, .Het],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Het, .He]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 70 ∧ verseTotal .Hebrew v1_123 = 4187 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:7 (Pym 48, 2350). -/
def v1_124 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Tet, .Vav, .Bet],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Het, .Resh, .He],
    [.Yod, .Het, .Resh, .He],
    [.Lamed, .Vav],
    [.Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Tav, .He],
    [.He, .Resh, .Ayin, .He],
    [.Mem, .Ayin, .Mem, .Vav]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 48 ∧ verseTotal .Hebrew v1_124 = 2350 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:8 (Pym 75, 4848). -/
def v1_125 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Het, .Samekh, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Bet, .Alef, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Shin],
    [.Bet, .Yod],
    [.Ayin, .Vav, .NunFinal],
    [.He, .Mem, .Yod, .Tav, .Nun, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Tav, .Bet, .Yod, .Alef, .Nun, .Yod]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 75 ∧ verseTotal .Hebrew v1_125 = 4848 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:9 (Pym 64, 2749). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Tav, .He],
    [.He, .Resh, .Ayin, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tav, .He],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 64 ∧ verseTotal .Hebrew v1_126 = 2749 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:10 (Pym 39, 1580). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .Yod],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .Yod],
    [.Alef, .Vav],
    [.Mem, .He],
    [.Yod, .Ayin, .Nun, .KafFinal],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Qof, .Shin, .He]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 39 ∧ verseTotal .Hebrew v1_127 = 1580 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:11 (Pym 41, 2171). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Kaf, .He],
    [.Vav, .Nun, .Tsadi, .Alef],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 41 ∧ verseTotal .Hebrew v1_128 = 2171 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:12 (Pym 89, 5483). -/
def v1_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Het, .Qof, .Resh],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Ayin, .Tav],
    [.Mem, .Het, .Resh],
    [.He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Tet, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Zayin],
    [.Alef, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .KafFinal]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 89 ∧ verseTotal .Hebrew v1_129 = 5483 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:13 (Pym 97, 5524). -/
def v1_130 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Kaf, .He],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Kaf, .Yod],
    [.Yod, .Yod, .Tet, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Yod]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 97 ∧ verseTotal .Hebrew v1_130 = 5524 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:14 (Pym 37, 1754). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .MemFinal],
    [.Ayin, .Vav, .Dalet, .Nun, .Yod],
    [.Het, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 37 ∧ verseTotal .Hebrew v1_131 = 1754 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:15 (Pym 61, 4116). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .He, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 61 ∧ verseTotal .Hebrew v1_132 = 4116 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:16 (Pym 37, 2218). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Bet, .Qof, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 37 ∧ verseTotal .Hebrew v1_133 = 2218 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:17 (Pym 45, 3226). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .He, .Shin, .Bet, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Alef, .He, .Bet, .Tav, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Alef, .He, .Bet, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Alef, .He, .Bet, .Vav]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 45 ∧ verseTotal .Hebrew v1_134 = 3226 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:18 (Pym 36, 2606). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .Het, .Resh],
    [.Het, .Dalet, .Shin],
    [.Vav, .Nun, .Pe, .Qof, .Dalet, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Mem, .Vav, .Shin, .Bet, .KafFinal]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 36 ∧ verseTotal .Hebrew v1_135 = 2606 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:19 (Pym 57, 5685). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Tav, .Resh, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Samekh, .Tav, .Resh, .Tav],
    [.Shin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Alef, .Bet, .NunFinal],
    [.He, .Alef, .Zayin, .Lamed]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 57 ∧ verseTotal .Hebrew v1_136 = 5685 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:20 (Pym 31, 2253). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Het, .Tsadi, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .He],
    [.Alef, .Vav, .Resh, .He],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Lamed, .Yod],
    [.Lamed, .Mem, .Tet, .Resh, .He]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 31 ∧ verseTotal .Hebrew v1_137 = 2253 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:21 (Pym 82, 4069). -/
def v1_138 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Lamed, .KafFinal],
    [.Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.He, .Nun, .He],
    [.He, .Het, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .He, .Nun, .He],
    [.Qof, .Het, .Nun, .Vav],
    [.Vav, .Bet, .Alef, .He],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 82 ∧ verseTotal .Hebrew v1_138 = 4069 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:22 (Pym 40, 1307). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.He, .Nun, .He],
    [.He, .Het, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .He, .Lamed, .Alef, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 40 ∧ verseTotal .Hebrew v1_139 = 1307 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:23 (Pym 42, 1919). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Nun, .Vav],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 42 ∧ verseTotal .Hebrew v1_140 = 1919 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:24 (Pym 39, 2032). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Tav, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Het, .Dalet, .Shin],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 39 ∧ verseTotal .Hebrew v1_141 = 2032 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:25 (Pym 70, 4082). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Vav],
    [.Kaf, .Pe, .Ayin, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Shin, .Bet],
    [.He, .Qof, .Yod, .Resh],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Bet, .Nun, .Resh],
    [.Mem, .Tsadi, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 70 ∧ verseTotal .Hebrew v1_142 = 4082 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:26 (Pym 54, 2330). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Mem, .Qof, .Resh, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Tet, .He, .Vav, .Resh],
    [.He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 54 ∧ verseTotal .Hebrew v1_143 = 2330 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:27 (Pym 80, 4268). -/
def v1_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Gimel, .MemFinal],
    [.Tav, .Mem, .Vav, .Lamed],
    [.Gimel, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Lamed, .Het, .MemFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 80 ∧ verseTotal .Hebrew v1_144 = 4268 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:28 (Pym 40, 2899). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Shin, .Alef, .Lamed],
    [.Nun, .Shin, .Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Ayin, .Mem, .Dalet, .Yod],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 40 ∧ verseTotal .Hebrew v1_145 = 2899 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:29 (Pym 95, 4502). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Nun, .Alef],
    [.Kaf, .Yod],
    [.Zayin, .Bet, .Het],
    [.Mem, .Shin, .Pe, .Het, .He],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Vav, .Alef],
    [.Tsadi, .Vav, .He],
    [.Lamed, .Yod],
    [.Alef, .Het, .Yod],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .MemFinal],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Mem, .Lamed, .Tet, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 95 ∧ verseTotal .Hebrew v1_146 = 4502 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:30 (Pym 76, 6502). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Bet, .NunFinal],
    [.Nun, .Ayin, .Vav, .Tav],
    [.He, .Mem, .Resh, .Dalet, .Vav, .Tav],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Het, .Resh],
    [.Alef, .Tav, .He],
    [.Lamed, .Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Lamed, .Bet, .Shin, .Tav, .KafFinal],
    [.Vav, .Lamed, .Bet, .Shin, .Tav],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Mem, .KafFinal]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 76 ∧ verseTotal .Hebrew v1_147 = 6502 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:31 (Pym 68, 4587). -/
def v1_148 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Het, .Yod],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Vav, .NunFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Lamed, .Het],
    [.Vav, .Qof, .Het],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Vav, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 68 ∧ verseTotal .Hebrew v1_148 = 4587 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:32 (Pym 41, 2669). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Mem, .He],
    [.Yod, .Vav, .Mem, .Tav],
    [.Mem, .He],
    [.Ayin, .Shin, .He]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 41 ∧ verseTotal .Hebrew v1_149 = 2669 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:33 (Pym 59, 3624). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .He, .Kaf, .Tav, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .He],
    [.He, .Yod, .Alef],
    [.Mem, .Ayin, .MemFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 59 ∧ verseTotal .Hebrew v1_150 = 3624 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:34 (Pym 67, 2864). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .Ayin, .MemFinal],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Bet, .Het, .Resh, .Yod],
    [.Alef, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Tsadi, .Bet],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.He, .Kaf, .Lamed, .Mem, .Vav],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 67 ∧ verseTotal .Hebrew v1_151 = 2864 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:35 (Pym 40, 2042). -/
def v1_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Nun, .Ayin, .Resh],
    [.Qof, .Tet, .NunFinal],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 40 ∧ verseTotal .Hebrew v1_152 = 2042 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:36 (Pym 58, 3746). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Ayin, .Resh, .Vav],
    [.Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Alef],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Vav, .Resh, .He],
    [.He, .Nun, .Ayin, .Resh],
    [.Resh, .TsadiFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Resh, .He],
    [.He, .Het, .Tsadi, .Yod],
    [.Lamed, .He, .Ayin, .Bet, .Resh, .Vav]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 58 ∧ verseTotal .Hebrew v1_153 = 3746 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:37 (Pym 70, 3895). -/
def v1_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Nun, .Ayin, .Resh],
    [.Ayin, .Dalet],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Het, .Tsadi, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .He],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Het, .Tsadi, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .He, .Lamed, .Alef, .He]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 70 ∧ verseTotal .Hebrew v1_154 = 3895 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:38 (Pym 64, 4127). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Mem, .He, .Resh, .He],
    [.Het, .Vav, .Shin, .He],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Vav, .Yod, .Lamed, .Qof, .Tet],
    [.Nun, .Ayin, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Yod],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 64 ∧ verseTotal .Hebrew v1_155 = 4127 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:39 (Pym 37, 1802). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Alef, .KafFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 37 ∧ verseTotal .Hebrew v1_156 = 1802 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:40 (Pym 44, 2993). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.He, .Bet, .Yod, .Alef],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 44 ∧ verseTotal .Hebrew v1_157 = 2993 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:41 (Pym 85, 5450). -/
def v1_158 : VerseOf .Hebrew := [
    [.He, .Nun, .Ayin, .Resh],
    [.Bet, .Alef],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Qof, .MemFinal],
    [.Mem, .Alef, .Tsadi, .Lamed],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Lamed, .Alef, .Pe, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Qof, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Ayin, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.He, .Gimel, .Dalet, .Yod, .Lamed]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 85 ∧ verseTotal .Hebrew v1_158 = 5450 := ⟨rfl, rfl⟩

/-- 1 Samuel 20:42 (Pym 91, 4583). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .KafFinal],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Nun, .Vav],
    [.Shin, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Zayin, .Resh, .Ayin, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 91 ∧ verseTotal .Hebrew v1_159 = 4583 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:1 (Pym 21, 1037). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Alef],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 21 ∧ verseTotal .Hebrew v1_160 = 1037 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:2 (Pym 69, 3066). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Nun, .Bet, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Het, .Resh, .Dalet],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Tav, .He],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 69 ∧ verseTotal .Hebrew v1_161 = 3066 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:3 (Pym 108, 6154). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Nun, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Het, .KafFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Pe, .Lamed, .Nun, .Yod],
    [.Alef, .Lamed, .Mem, .Vav, .Nun, .Yod]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 108 ∧ verseTotal .Hebrew v1_162 = 6154 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:4 (Pym 35, 2783). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .He],
    [.Yod, .Shin],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Het, .Mem, .Shin, .He],
    [.Lamed, .Het, .MemFinal],
    [.Tav, .Nun, .He],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Alef, .Vav],
    [.He, .Nun, .Mem, .Tsadi, .Alef]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 35 ∧ verseTotal .Hebrew v1_163 = 2783 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:5 (Pym 65, 4170). -/
def v1_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Het, .MemFinal],
    [.Het, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Yod, .Shin],
    [.Alef, .MemFinal],
    [.Nun, .Shin, .Mem, .Resh, .Vav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .KafFinal],
    [.Mem, .Alef, .Shin, .He]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 65 ∧ verseTotal .Hebrew v1_164 = 4170 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:6 (Pym 91, 5231). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Shin, .He],
    [.Ayin, .Tsadi, .Resh, .He],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .MemFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .Yod],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Vav, .He, .Vav, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Het, .Lamed],
    [.Vav, .Alef, .PeFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Qof, .Dalet, .Shin],
    [.Bet, .Kaf, .Lamed, .Yod]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 91 ∧ verseTotal .Hebrew v1_165 = 5231 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:7 (Pym 71, 3125). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Qof, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.He, .Pe, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .Vav, .Samekh, .Resh, .Yod, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Het, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Lamed, .Qof, .Het, .Vav]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 71 ∧ verseTotal .Hebrew v1_166 = 3125 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:8 (Pym 64, 3627). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Ayin, .Tsadi, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Mem, .Vav],
    [.Dalet, .Alef, .Gimel],
    [.He, .Alef, .Dalet, .Mem, .Yod],
    [.Alef, .Bet, .Yod, .Resh],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 64 ∧ verseTotal .Hebrew v1_167 = 3627 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:9 (Pym 79, 3911). -/
def v1_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .Shin],
    [.Pe, .He],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Het, .Nun, .Yod, .Tav],
    [.Alef, .Vav],
    [.Het, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Het, .Resh, .Bet, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .Het, .Vav, .TsadiFinal]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 79 ∧ verseTotal .Hebrew v1_168 = 3911 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:10 (Pym 111, 7045). -/
def v1_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Het, .Resh, .Bet],
    [.Gimel, .Lamed, .Yod, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Tav],
    [.Bet, .Ayin, .Mem, .Qof],
    [.He, .Alef, .Lamed, .He],
    [.He, .Nun, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Vav, .Tet, .He],
    [.Bet, .Shin, .Mem, .Lamed, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Alef, .Pe, .Vav, .Dalet],
    [.Alef, .MemFinal],
    [.Alef, .Tav, .He],
    [.Tav, .Qof, .Het],
    [.Lamed, .KafFinal],
    [.Qof, .Het],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Het, .Resh, .Tav],
    [.Zayin, .Vav, .Lamed, .Tav, .He],
    [.Bet, .Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Vav, .He],
    [.Tav, .Nun, .Nun, .He],
    [.Lamed, .Yod]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 111 ∧ verseTotal .Hebrew v1_169 = 7045 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:11 (Pym 43, 1862). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Tav]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 43 ∧ verseTotal .Hebrew v1_170 = 1862 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:12 (Pym 77, 3276). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Zayin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Lamed, .Zayin, .He],
    [.Yod, .Ayin, .Nun, .Vav],
    [.Bet, .Mem, .Het, .Lamed, .Vav, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Kaf, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Alef, .Lamed, .Pe, .Vav],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Bet, .Resh, .Bet, .Bet, .Tav, .Vav]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 77 ∧ verseTotal .Hebrew v1_171 = 3276 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:13 (Pym 44, 2381). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Tav]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 44 ∧ verseTotal .Hebrew v1_172 = 2381 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:14 (Pym 58, 4395). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Tet, .Ayin, .Mem, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .He, .Lamed, .Lamed],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Vav, .Resh, .Dalet],
    [.Resh, .Yod, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Zayin, .Qof, .Nun, .Vav]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 58 ∧ verseTotal .Hebrew v1_173 = 4395 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:15 (Pym 45, 3444). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Tav, .Resh, .Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Shin, .Tav, .Gimel, .Ayin],
    [.Lamed, .Mem, .He],
    [.Tav, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 45 ∧ verseTotal .Hebrew v1_174 = 3444 := ⟨rfl, rfl⟩

/-- 1 Samuel 21:16 (Pym 45, 3090). -/
def v1_175 : VerseOf .Hebrew := [
    [.Het, .Samekh, .Resh],
    [.Mem, .Shin, .Gimel, .Ayin, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Kaf, .Yod],
    [.He, .Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Lamed, .He, .Shin, .Tav, .Gimel, .Ayin],
    [.Ayin, .Lamed, .Yod],
    [.He, .Zayin, .He],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Yod]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 45 ∧ verseTotal .Hebrew v1_175 = 3090 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:1 (Pym 57, 3002). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Tet],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Resh, .Tav],
    [.Ayin, .Dalet, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Shin, .Mem, .He]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 57 ∧ verseTotal .Hebrew v1_176 = 3002 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:2 (Pym 77, 5470). -/
def v1_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tsadi, .Vav, .Qof],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Nun, .Shin, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Mem, .Resh],
    [.Nun, .Pe, .Shin],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Resh],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 77 ∧ verseTotal .Hebrew v1_177 = 5470 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:3 (Pym 69, 3040). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Shin, .MemFinal],
    [.Mem, .Tsadi, .Pe, .He],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Yod, .Tsadi, .Alef],
    [.Nun, .Alef],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Mem, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Ayin],
    [.Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 69 ∧ verseTotal .Hebrew v1_178 = 3040 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:4 (Pym 43, 1926). -/
def v1_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Yod, .Vav, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Mem, .Tsadi, .Vav, .Dalet, .He]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 43 ∧ verseTotal .Hebrew v1_179 = 1926 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:5 (Pym 61, 3074). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Dalet],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet],
    [.Bet, .Mem, .Tsadi, .Vav, .Dalet, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Bet, .Alef, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Ayin, .Resh],
    [.Het, .Resh, .Tav]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 61 ∧ verseTotal .Hebrew v1_180 = 3074 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:6 (Pym 82, 5344). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Shin, .Lamed],
    [.Bet, .Resh, .Mem, .He],
    [.Vav, .Het, .Nun, .Yod, .Tav, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 82 ∧ verseTotal .Hebrew v1_181 = 5344 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:7 (Pym 89, 5853). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Bet, .Nun, .Yod],
    [.Yod, .Mem, .Yod, .Nun, .Yod],
    [.Gimel, .MemFinal],
    [.Lamed, .Kaf, .Lamed, .Kaf, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Shin, .Dalet, .Vav, .Tav],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed, .Kaf, .MemFinal],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 89 ∧ verseTotal .Hebrew v1_182 = 5853 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:8 (Pym 93, 5033). -/
def v1_183 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Shin, .Resh, .Tav, .MemFinal],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Gimel, .Lamed, .He],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .Yod],
    [.Bet, .Kaf, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Het, .Lamed, .He],
    [.Mem, .Kaf, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Gimel, .Lamed, .He],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Yod],
    [.He, .Qof, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Alef, .Resh, .Bet],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 93 ∧ verseTotal .Hebrew v1_183 = 5033 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:9 (Pym 66, 2816). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Dalet, .Alef, .Gimel],
    [.He, .Alef, .Dalet, .Mem, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Bet, .Alef],
    [.Nun, .Bet, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Tet, .Vav, .Bet]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 66 ∧ verseTotal .Hebrew v1_184 = 2816 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:10 (Pym 43, 3483). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Lamed, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Tsadi, .Yod, .Dalet, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Resh, .Bet],
    [.Gimel, .Lamed, .Yod, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 43 ∧ verseTotal .Hebrew v1_185 = 3483 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:11 (Pym 71, 3272). -/
def v1_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Bet],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 71 ∧ verseTotal .Hebrew v1_186 = 3272 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:12 (Pym 35, 1580). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 35 ∧ verseTotal .Hebrew v1_187 = 1580 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:13 (Pym 76, 4802). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Mem, .He],
    [.Qof, .Shin, .Resh, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Bet, .Tav, .Tav, .KafFinal],
    [.Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Het, .Resh, .Bet],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Qof, .Vav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Resh, .Bet],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 76 ∧ verseTotal .Hebrew v1_188 = 4802 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:14 (Pym 69, 3629). -/
def v1_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Vav, .Mem, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Dalet, .Vav, .Dalet],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Vav, .Het, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Samekh, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Shin, .Mem, .Ayin, .Tav, .KafFinal],
    [.Vav, .Nun, .Kaf, .Bet, .Dalet],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 69 ∧ verseTotal .Hebrew v1_189 = 3629 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:15 (Pym 84, 3487). -/
def v1_190 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Lamed, .Tav, .Yod],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Shin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Bet, .Dalet, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Qof, .Tet, .NunFinal],
    [.Alef, .Vav],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 84 ∧ verseTotal .Hebrew v1_190 = 3487 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:16 (Pym 35, 2660). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 35 ∧ verseTotal .Hebrew v1_191 = 2660 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:17 (Pym 116, 4197). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Resh, .Tsadi, .Yod, .MemFinal],
    [.He, .Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Samekh, .Bet, .Vav],
    [.Vav, .He, .Mem, .Yod, .Tav, .Vav],
    [.Kaf, .He, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Yod, .Dalet, .MemFinal],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Het],
    [.He, .Vav, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Gimel, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Yod, .Dalet, .MemFinal],
    [.Lamed, .Pe, .Gimel, .Ayin],
    [.Bet, .Kaf, .He, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 116 ∧ verseTotal .Hebrew v1_192 = 4197 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:18 (Pym 90, 3717). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Dalet, .Vav, .Yod, .Gimel],
    [.Samekh, .Bet],
    [.Alef, .Tav, .He],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Bet, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Dalet, .Vav, .Yod, .Gimel],
    [.He, .Alef, .Dalet, .Mem, .Yod],
    [.Vav, .Yod, .Pe, .Gimel, .Ayin],
    [.He, .Vav, .Alef],
    [.Bet, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.Nun, .Shin, .Alef],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Bet, .Dalet]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 90 ∧ verseTotal .Hebrew v1_193 = 3717 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:19 (Pym 63, 3801). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Nun, .Bet],
    [.Ayin, .Yod, .Resh],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Kaf, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Mem, .Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .He],
    [.Mem, .Ayin, .Vav, .Lamed, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .Vav, .Nun, .Qof],
    [.Vav, .Shin, .Vav, .Resh],
    [.Vav, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Shin, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 63 ∧ verseTotal .Hebrew v1_194 = 3801 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:20 (Pym 45, 1801). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Tet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Tet, .Vav, .Bet],
    [.Vav, .Shin, .Mem, .Vav],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 45 ∧ verseTotal .Hebrew v1_195 = 1801 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:21 (Pym 32, 1767). -/
def v1_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.He, .Resh, .Gimel],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .He, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 32 ∧ verseTotal .Hebrew v1_196 = 1767 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:22 (Pym 75, 3852). -/
def v1_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Gimel],
    [.He, .Alef, .Dalet, .Mem, .Yod],
    [.Kaf, .Yod],
    [.He, .Gimel, .Dalet],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Samekh, .Bet, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 75 ∧ verseTotal .Hebrew v1_197 = 3852 := ⟨rfl, rfl⟩

/-- 1 Samuel 22:23 (Pym 51, 5947). -/
def v1_198 : VerseOf .Hebrew := [
    [.Shin, .Bet, .He],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Yod, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav, .He],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 51 ∧ verseTotal .Hebrew v1_198 = 5947 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:1 (Pym 50, 3190). -/
def v1_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Ayin, .Yod, .Lamed, .He],
    [.Vav, .He, .Mem, .He],
    [.Shin, .Samekh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Resh, .Nun, .Vav, .Tav]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 50 ∧ verseTotal .Hebrew v1_199 = 3190 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:2 (Pym 79, 5154). -/
def v1_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Lamed, .KafFinal],
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Kaf, .Yod, .Tav],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Shin, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Qof, .Ayin, .Yod, .Lamed, .He]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 79 ∧ verseTotal .Hebrew v1_200 = 5154 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:3 (Pym 64, 3287). -/
def v1_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Pe, .He],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Resh, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Nun, .Lamed, .KafFinal],
    [.Qof, .Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Resh, .Kaf, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 64 ∧ verseTotal .Hebrew v1_201 = 3287 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:4 (Pym 65, 3528). -/
def v1_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Shin, .Alef, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Nun, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Vav, .MemFinal],
    [.Resh, .Dalet],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 65 ∧ verseTotal .Hebrew v1_202 = 3528 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:5 (Pym 74, 3868). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Vav],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .He, .Gimel],
    [.Alef, .Tav],
    [.Mem, .Qof, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Bet, .He, .MemFinal],
    [.Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Qof, .Ayin, .Yod, .Lamed, .He]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 74 ∧ verseTotal .Hebrew v1_203 = 3868 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:6 (Pym 42, 1604). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Resh, .Het],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Yod, .Resh, .Dalet],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 42 ∧ verseTotal .Hebrew v1_204 = 1604 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:7 (Pym 69, 3409). -/
def v1_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Kaf, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Samekh, .Gimel, .Resh],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Yod, .Het]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 69 ∧ verseTotal .Hebrew v1_205 = 3409 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:8 (Pym 48, 3106). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.Lamed, .Tsadi, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .Vav]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 48 ∧ verseTotal .Hebrew v1_206 = 3106 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:9 (Pym 52, 2825). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Het, .Resh, .Yod, .Shin],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Yod, .Shin, .He],
    [.He, .Alef, .Pe, .Vav, .Dalet]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 52 ∧ verseTotal .Hebrew v1_207 = 2825 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:10 (Pym 66, 4232). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin],
    [.Shin, .Mem, .Ayin],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Bet, .Qof, .Shin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.Lamed, .Shin, .Het, .Tav],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Bet, .Ayin, .Bet, .Vav, .Resh, .Yod]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 66 ∧ verseTotal .Hebrew v1_208 = 4232 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:11 (Pym 74, 3569). -/
def v1_209 : VerseOf .Hebrew := [
    [.He, .Yod, .Samekh, .Gimel, .Resh, .Nun, .Yod],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.He, .Yod, .Resh, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Gimel, .Dalet],
    [.Nun, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Resh, .Dalet]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 74 ∧ verseTotal .Hebrew v1_209 = 3569 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:12 (Pym 55, 2986). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.He, .Yod, .Samekh, .Gimel, .Resh, .Vav],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Gimel, .Yod, .Resh, .Vav]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 55 ∧ verseTotal .Hebrew v1_210 = 2986 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:13 (Pym 83, 5122). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Kaf, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Qof, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Bet, .Alef, .Shin, .Resh],
    [.Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Vav, .Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.He, .Gimel, .Dalet],
    [.Kaf, .Yod],
    [.Nun, .Mem, .Lamed, .Tet],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Qof, .Ayin, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Het, .Dalet, .Lamed],
    [.Lamed, .Tsadi, .Alef, .Tav]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 83 ∧ verseTotal .Hebrew v1_211 = 5122 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:14 (Pym 67, 3564). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Mem, .Tsadi, .Dalet, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .He, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Zayin, .Yod, .PeFinal],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .He, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 67 ∧ verseTotal .Hebrew v1_212 = 3564 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:15 (Pym 43, 2848). -/
def v1_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Zayin, .Yod, .PeFinal],
    [.Bet, .Het, .Resh, .Shin, .He]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 43 ∧ verseTotal .Hebrew v1_213 = 2848 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:16 (Pym 45, 2330). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Het, .Resh, .Shin, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 45 ∧ verseTotal .Hebrew v1_214 = 2330 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:17 (Pym 79, 4601). -/
def v1_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef, .KafFinal],
    [.Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Shin, .Nun, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .NunFinal]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 79 ∧ verseTotal .Hebrew v1_215 = 4601 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:18 (Pym 50, 3732). -/
def v1_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Het, .Resh, .Shin, .He],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 50 ∧ verseTotal .Hebrew v1_216 = 3732 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:19 (Pym 78, 5389). -/
def v1_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Zayin, .Pe, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Tav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Samekh, .Tav, .Tav, .Resh],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Bet, .Mem, .Tsadi, .Dalet, .Vav, .Tav],
    [.Bet, .Het, .Resh, .Shin, .He],
    [.Bet, .Gimel, .Bet, .Ayin, .Tav],
    [.He, .Het, .Kaf, .Yod, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.He, .Yod, .Shin, .Yod, .Mem, .Vav, .NunFinal]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 78 ∧ verseTotal .Hebrew v1_217 = 5389 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:20 (Pym 41, 2838). -/
def v1_218 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Resh, .Dalet],
    [.Vav, .Lamed, .Nun, .Vav],
    [.He, .Samekh, .Gimel, .Yod, .Resh, .Vav],
    [.Bet, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 41 ∧ verseTotal .Hebrew v1_218 = 2838 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:21 (Pym 33, 2027). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Resh, .Vav, .Kaf, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Het, .Mem, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 33 ∧ verseTotal .Hebrew v1_219 = 2027 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:22 (Pym 66, 3892). -/
def v1_220 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Nun, .Alef],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Dalet, .Ayin, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Mem, .Qof, .Vav, .Mem, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tav, .He, .Yod, .He],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.Mem, .Yod],
    [.Resh, .Alef, .He, .Vav],
    [.Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Yod, .Ayin, .Resh, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 66 ∧ verseTotal .Hebrew v1_220 = 3892 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:23 (Pym 87, 5775). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Vav],
    [.Vav, .Dalet, .Ayin, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Mem, .Het, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .Het, .Bet, .Alef],
    [.Shin, .MemFinal],
    [.Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Nun, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Het, .Pe, .Shin, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 87 ∧ verseTotal .Hebrew v1_221 = 5775 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:24 (Pym 60, 2497). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Zayin, .Yod, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Bet, .Ayin, .Resh, .Bet, .He],
    [.Alef, .Lamed],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.He, .Yod, .Shin, .Yod, .Mem, .Vav, .NunFinal]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 60 ∧ verseTotal .Hebrew v1_222 = 2497 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:25 (Pym 77, 4106). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 77 ∧ verseTotal .Hebrew v1_223 = 4106 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:26 (Pym 93, 5119). -/
def v1_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Tsadi, .Dalet],
    [.He, .He, .Resh],
    [.Mem, .Zayin, .He],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Mem, .Tsadi, .Dalet],
    [.He, .He, .Resh],
    [.Mem, .Zayin, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Nun, .Het, .Pe, .Zayin],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Ayin, .Tet, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .Vav],
    [.Lamed, .Tav, .Pe, .Shin, .MemFinal]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 93 ∧ verseTotal .Hebrew v1_224 = 5119 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:27 (Pym 43, 2731). -/
def v1_225 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He, .Resh, .He],
    [.Vav, .Lamed, .Kaf, .He],
    [.Kaf, .Yod],
    [.Pe, .Shin, .Tet, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 43 ∧ verseTotal .Hebrew v1_225 = 2731 := ⟨rfl, rfl⟩

/-- 1 Samuel 23:28 (Pym 61, 4328). -/
def v1_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Samekh, .Lamed, .Ayin],
    [.He, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 61 ∧ verseTotal .Hebrew v1_226 = 4328 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:1 (Pym 26, 1517). -/
def v1_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Mem, .Tsadi, .Dalet, .Vav, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.Gimel, .Dalet, .Yod]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 26 ∧ verseTotal .Hebrew v1_227 = 1517 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:2 (Pym 53, 3115). -/
def v1_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Bet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Yod, .NunFinal],
    [.Gimel, .Dalet, .Yod]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 53 ∧ verseTotal .Hebrew v1_228 = 3115 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:3 (Pym 66, 4807). -/
def v1_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Vav, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.He, .Yod, .Ayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 66 ∧ verseTotal .Hebrew v1_229 = 4807 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:4 (Pym 73, 4637). -/
def v1_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Resh, .Vav, .Tav],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Shin, .MemFinal],
    [.Mem, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .He, .Samekh, .KafFinal],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Bet, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 73 ∧ verseTotal .Hebrew v1_230 = 4637 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:5 (Pym 112, 6703). -/
def v1_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Nun, .PeFinal],
    [.He, .Mem, .Ayin, .Yod, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Lamed, .Tet]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 112 ∧ verseTotal .Hebrew v1_231 = 6703 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:6 (Pym 42, 3449). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .KafFinal],
    [.Lamed, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Nun, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 42 ∧ verseTotal .Hebrew v1_232 = 3449 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:7 (Pym 74, 3224). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Yod],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 74 ∧ verseTotal .Hebrew v1_233 = 3224 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:8 (Pym 59, 3742). -/
def v1_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Samekh, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod, .Vav],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .MemFinal],
    [.Lamed, .Qof, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Qof, .MemFinal],
    [.Mem, .He, .Mem, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 59 ∧ verseTotal .Hebrew v1_234 = 3742 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:9 (Pym 83, 4160). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Bet, .Tet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 83 ∧ verseTotal .Hebrew v1_235 = 4160 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:10 (Pym 47, 3662). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Mem, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Bet, .Qof, .Shin],
    [.Resh, .Ayin, .Tav, .KafFinal]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 47 ∧ verseTotal .Hebrew v1_236 = 3662 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:11 (Pym 92, 4600). -/
def v1_237 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Bet, .Mem, .Ayin, .Resh, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .Resh, .Gimel, .KafFinal],
    [.Vav, .Tav, .Het, .Samekh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Yod],
    [.Bet, .Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 92 ∧ verseTotal .Hebrew v1_237 = 4600 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:12 (Pym 102, 6823). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod],
    [.Resh, .Alef, .He],
    [.Gimel, .MemFinal],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Kaf, .Nun, .PeFinal],
    [.Mem, .Ayin, .Yod, .Lamed, .KafFinal],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Nun, .PeFinal],
    [.Mem, .Ayin, .Yod, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Resh, .Gimel, .Tav, .Yod, .KafFinal],
    [.Dalet, .Ayin],
    [.Vav, .Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Resh, .Ayin, .He],
    [.Vav, .Pe, .Shin, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Tsadi, .Dalet, .He],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .He]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 102 ∧ verseTotal .Hebrew v1_238 = 6823 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:13 (Pym 42, 1470). -/
def v1_239 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Pe, .Tet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Nun, .Qof, .Mem, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Yod, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Bet, .KafFinal]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 42 ∧ verseTotal .Hebrew v1_239 = 1470 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:14 (Pym 41, 3185). -/
def v1_240 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .Lamed],
    [.He, .Qof, .Dalet, .Mem, .Nun, .Yod],
    [.Mem, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Yod, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Bet, .KafFinal]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 41 ∧ verseTotal .Hebrew v1_240 = 3185 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:15 (Pym 49, 3553). -/
def v1_241 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Yod],
    [.Alef, .Tav, .He],
    [.Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.Mem, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Pe, .Resh, .Ayin, .Shin],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 49 ∧ verseTotal .Hebrew v1_241 = 3553 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:16 (Pym 50, 2298). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Yod, .NunFinal],
    [.Vav, .Shin, .Pe, .Tet],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .Yod, .Resh, .Bet],
    [.Alef, .Tav],
    [.Resh, .Yod, .Bet, .Yod],
    [.Vav, .Yod, .Shin, .Pe, .Tet, .Nun, .Yod],
    [.Mem, .Yod, .Dalet, .KafFinal]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 50 ∧ verseTotal .Hebrew v1_242 = 2298 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:17 (Pym 70, 3493). -/
def v1_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Qof, .Lamed, .KafFinal],
    [.Zayin, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Qof, .Lamed, .Vav],
    [.Vav, .Yod, .Bet, .KafFinal]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 70 ∧ verseTotal .Hebrew v1_243 = 3493 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:18 (Pym 51, 2898). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Tav, .He],
    [.Mem, .Mem, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Gimel, .Mem, .Lamed, .Tav, .Nun, .Yod],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Gimel, .Mem, .Lamed, .Tav, .Yod, .KafFinal],
    [.He, .Resh, .Ayin, .He]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 51 ∧ verseTotal .Hebrew v1_244 = 2898 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:19 (Pym 55, 4992). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Dalet, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .He],
    [.Alef, .Tav, .Yod],
    [.Tet, .Vav, .Bet, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Gimel, .Resh, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Resh, .Gimel, .Tav, .Nun, .Yod]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 55 ∧ verseTotal .Hebrew v1_245 = 4992 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:20 (Pym 63, 4172). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Vav],
    [.Vav, .Shin, .Lamed, .Het, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Tet, .Vav, .Bet, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Lamed, .Mem, .KafFinal],
    [.Tet, .Vav, .Bet, .He],
    [.Tav, .Het, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .He],
    [.Lamed, .Yod]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 63 ∧ verseTotal .Hebrew v1_246 = 4172 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:21 (Pym 40, 2909). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Tav, .Mem, .Lamed, .Vav, .KafFinal],
    [.Vav, .Qof, .Mem, .He],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 40 ∧ verseTotal .Hebrew v1_247 = 2909 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:22 (Pym 53, 4926). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Shin, .Bet, .Ayin, .He],
    [.Lamed, .Yod],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Tav, .Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 53 ∧ verseTotal .Hebrew v1_248 = 4926 := ⟨rfl, rfl⟩

/-- 1 Samuel 24:23 (Pym 48, 2370). -/
def v1_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .Dalet, .He]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 48 ∧ verseTotal .Hebrew v1_249 = 2370 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:1 (Pym 67, 3834). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Bet, .Resh, .Mem, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Pe, .Alef, .Resh, .NunFinal]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 67 ∧ verseTotal .Hebrew v1_250 = 3834 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:2 (Pym 74, 4122). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Bet, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Mem, .Ayin, .Shin, .He, .Vav],
    [.Bet, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Lamed, .Vav],
    [.Tsadi, .Alef, .NunFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Gimel, .Zayin, .Zayin],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Vav],
    [.Bet, .Kaf, .Resh, .Mem, .Lamed]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 74 ∧ verseTotal .Hebrew v1_251 = 4122 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:3 (Pym 66, 5323). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Nun, .Bet, .Lamed],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Bet, .Gimel, .Yod, .Lamed],
    [.Vav, .He, .Alef, .Shin, .He],
    [.Tet, .Vav, .Bet, .Tav],
    [.Shin, .Kaf, .Lamed],
    [.Vav, .Yod, .Pe, .Tav],
    [.Tav, .Alef, .Resh],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Qof, .Shin, .He],
    [.Vav, .Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .Lamed, .Bet, .Vav]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 66 ∧ verseTotal .Hebrew v1_252 = 5323 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:4 (Pym 27, 1365). -/
def v1_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Gimel, .Zayin, .Zayin],
    [.Nun, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Vav]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 27 ∧ verseTotal .Hebrew v1_253 = 1365 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:5 (Pym 66, 4518). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Shin, .Resh, .He],
    [.Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Kaf, .Resh, .Mem, .Lamed, .He],
    [.Vav, .Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Lamed],
    [.Vav, .Shin, .Alef, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Vav],
    [.Bet, .Shin, .Mem, .Yod],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 66 ∧ verseTotal .Hebrew v1_254 = 4518 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:6 (Pym 40, 3345). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Kaf, .He],
    [.Lamed, .Het, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 40 ∧ verseTotal .Hebrew v1_255 = 3345 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:7 (Pym 77, 4509). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Gimel, .Zayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Ayin, .Tav, .He],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal],
    [.He, .Yod, .Vav],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Lamed, .Alef],
    [.He, .Kaf, .Lamed, .Mem, .Nun, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Pe, .Qof, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Kaf, .Resh, .Mem, .Lamed]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 77 ∧ verseTotal .Hebrew v1_256 = 4509 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:8 (Pym 83, 4441). -/
def v1_257 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Yod, .KafFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Bet, .Nun, .Vav],
    [.Tav, .Nun, .He],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .KafFinal],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 83 ∧ verseTotal .Hebrew v1_257 = 4441 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:9 (Pym 48, 1524). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Shin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Nun, .Vav, .Het, .Vav]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 48 ∧ verseTotal .Hebrew v1_258 = 1524 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:10 (Pym 66, 3290). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Nun, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Mem, .Yod],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Resh, .Bet, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.He, .Mem, .Tav, .Pe, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 66 ∧ verseTotal .Hebrew v1_259 = 3290 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:11 (Pym 69, 5809). -/
def v1_260 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Het, .Mem, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Mem, .Yod],
    [.Vav, .Alef, .Tav],
    [.Tet, .Bet, .Het, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tet, .Bet, .Het, .Tav, .Yod],
    [.Lamed, .Gimel, .Zayin, .Zayin, .Yod],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Yod],
    [.Mem, .Zayin, .He],
    [.He, .Mem, .He]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 69 ∧ verseTotal .Hebrew v1_260 = 5809 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:12 (Pym 48, 1551). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Pe, .Kaf, .Vav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Dalet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 48 ∧ verseTotal .Hebrew v1_261 = 1551 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:13 (Pym 99, 6301). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Het, .Gimel, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Het, .Gimel, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Het, .Gimel, .Resh],
    [.Gimel, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 99 ∧ verseTotal .Hebrew v1_262 = 6301 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:14 (Pym 75, 3676). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Nun, .Bet, .Lamed],
    [.He, .Gimel, .Yod, .Dalet],
    [.Nun, .Ayin, .Resh],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Mem, .He, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Ayin, .Tet],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 75 ∧ verseTotal .Hebrew v1_263 = 3676 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:15 (Pym 65, 3018). -/
def v1_264 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Tet, .Bet, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.He, .Kaf, .Lamed, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Qof, .Dalet, .Nun, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Tav, .He, .Lamed, .Kaf, .Nun, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .He, .Yod, .Vav, .Tav, .Nun, .Vav],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 65 ∧ verseTotal .Hebrew v1_264 = 3018 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:16 (Pym 46, 1706). -/
def v1_265 : VerseOf .Hebrew := [
    [.Het, .Vav, .Mem, .He],
    [.He, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Gimel, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Yod, .Vav, .Tav, .Nun, .Vav],
    [.Ayin, .Mem, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.He, .Tsadi, .Alef, .NunFinal]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 46 ∧ verseTotal .Hebrew v1_265 = 1706 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:17 (Pym 63, 3603). -/
def v1_266 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Dalet, .Ayin, .Yod],
    [.Vav, .Resh, .Alef, .Yod],
    [.Mem, .He],
    [.Tav, .Ayin, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Tav, .He],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 63 ∧ verseTotal .Hebrew v1_266 = 3603 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:18 (Pym 90, 6300). -/
def v1_267 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .He, .Resh],
    [.Alef, .Bet, .Vav, .Gimel, .Yod, .Lamed],
    [.Vav, .Tav, .Qof, .Het],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Nun, .Bet, .Lamed, .Yod],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Tsadi, .Alef, .NunFinal],
    [.Ayin, .Shin, .Vav, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin],
    [.Samekh, .Alef, .Yod, .MemFinal],
    [.Qof, .Lamed, .Yod],
    [.Vav, .Mem, .Alef, .He],
    [.Tsadi, .Mem, .Qof, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Dalet, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 90 ∧ verseTotal .Hebrew v1_267 = 6300 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:19 (Pym 48, 2354). -/
def v1_268 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Ayin, .Resh, .Yod, .He],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Kaf, .MemFinal],
    [.Bet, .Alef, .He],
    [.Vav, .Lamed, .Alef, .Yod, .Shin, .He],
    [.Nun, .Bet, .Lamed],
    [.Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet, .He]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 48 ∧ verseTotal .Hebrew v1_268 = 2354 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:20 (Pym 62, 5198). -/
def v1_269 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Yod, .Alef],
    [.Resh, .Kaf, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Yod, .Resh, .Dalet, .Tav],
    [.Bet, .Samekh, .Tav, .Resh],
    [.He, .He, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Yod, .Resh, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .He],
    [.Vav, .Tav, .Pe, .Gimel, .Shin],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 62 ∧ verseTotal .Hebrew v1_269 = 5198 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:21 (Pym 69, 5557). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Alef, .Mem, .Resh],
    [.Alef, .KafFinal],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Shin, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Zayin, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Pe, .Qof, .Dalet],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Yod],
    [.Resh, .Ayin, .He],
    [.Tav, .Het, .Tav],
    [.Tet, .Vav, .Bet, .He]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 69 ∧ verseTotal .Hebrew v1_270 = 5557 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:22 (Pym 56, 3427). -/
def v1_271 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .Bet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Kaf, .He],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Alef, .MemFinal],
    [.Alef, .Shin, .Alef, .Yod, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Mem, .Shin, .Tav, .Yod, .NunFinal],
    [.Bet, .Qof, .Yod, .Resh]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 56 ∧ verseTotal .Hebrew v1_271 = 3427 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:23 (Pym 58, 5045). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Tav, .Mem, .He, .Resh],
    [.Vav, .Tav, .Resh, .Dalet],
    [.Mem, .Ayin, .Lamed],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Lamed, .Alef, .Pe, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He],
    [.Vav, .Tav, .Shin, .Tav, .Het, .Vav],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 58 ∧ verseTotal .Hebrew v1_272 = 5045 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:24 (Pym 60, 4489). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Bet, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Ayin, .Vav, .NunFinal],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Nun, .Alef],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 60 ∧ verseTotal .Hebrew v1_273 = 4489 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:25 (Pym 93, 5964). -/
def v1_274 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Nun, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.Kaf, .Shin, .Mem, .Vav],
    [.Kaf, .NunFinal],
    [.He, .Vav, .Alef],
    [.Nun, .Bet, .Lamed],
    [.Shin, .Mem, .Vav],
    [.Vav, .Nun, .Bet, .Lamed, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 93 ∧ verseTotal .Hebrew v1_274 = 5964 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:26 (Pym 85, 3918). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Nun, .Ayin, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Vav, .Alef],
    [.Bet, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Shin, .Ayin],
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Nun, .Bet, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .He, .Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Resh, .Ayin, .He]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 85 ∧ verseTotal .Hebrew v1_275 = 3918 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:27 (Pym 58, 4319). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.Lamed, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Tav, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 58 ∧ verseTotal .Hebrew v1_276 = 4319 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:28 (Pym 74, 4515). -/
def v1_277 : VerseOf .Hebrew := [
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Lamed, .Pe, .Shin, .Ayin],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Vav, .Resh, .Ayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Bet, .KafFinal],
    [.Mem, .Yod, .Mem, .Yod, .KafFinal]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 74 ∧ verseTotal .Hebrew v1_277 = 4515 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:29 (Pym 88, 6188). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Resh, .Dalet, .Pe, .KafFinal],
    [.Vav, .Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Nun, .Pe, .Shin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Tsadi, .Resh, .Vav, .Resh, .He],
    [.Bet, .Tsadi, .Resh, .Vav, .Resh],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Pe, .Shin],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Yod, .Qof, .Lamed, .Ayin, .Nun, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Kaf, .PeFinal],
    [.He, .Qof, .Lamed, .Ayin]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 88 ∧ verseTotal .Hebrew v1_278 = 6188 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:30 (Pym 55, 2757). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Tsadi, .Vav, .KafFinal],
    [.Lamed, .Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 55 ∧ verseTotal .Hebrew v1_279 = 2757 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:31 (Pym 79, 4449). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .KafFinal],
    [.Lamed, .Pe, .Vav, .Qof, .He],
    [.Vav, .Lamed, .Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Lamed, .Bet],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Lamed, .Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal],
    [.Het, .Nun, .MemFinal],
    [.Vav, .Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Vav],
    [.Vav, .He, .Yod, .Tet, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Zayin, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 79 ∧ verseTotal .Hebrew v1_280 = 4449 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:32 (Pym 51, 2866). -/
def v1_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Bet, .Yod, .Gimel, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Yod]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 51 ∧ verseTotal .Hebrew v1_281 = 2866 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:33 (Pym 50, 2692). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Vav, .KafFinal],
    [.Tet, .Ayin, .Mem, .KafFinal],
    [.Vav, .Bet, .Resh, .Vav, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Lamed, .Tav, .Nun, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Mem, .Bet, .Vav, .Alef],
    [.Bet, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Ayin],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Yod]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 50 ∧ verseTotal .Hebrew v1_282 = 2692 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:34 (Pym 87, 7021). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Nun, .Ayin, .Nun, .Yod],
    [.Mem, .He, .Resh, .Ayin],
    [.Alef, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Mem, .He, .Resh, .Tav],
    [.Vav, .Tav, .Bet, .Alef, .Tav, .Yod],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Nun, .Vav, .Tav, .Resh],
    [.Lamed, .Nun, .Bet, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Vav, .Resh],
    [.He, .Bet, .Qof, .Resh],
    [.Mem, .Shin, .Tav, .Yod, .NunFinal],
    [.Bet, .Qof, .Yod, .Resh]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 87 ∧ verseTotal .Hebrew v1_283 = 7021 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:35 (Pym 63, 4075). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Yod, .Dalet, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef, .He],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .He],
    [.Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav, .KafFinal],
    [.Resh, .Alef, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Qof, .Vav, .Lamed, .KafFinal],
    [.Vav, .Alef, .Shin, .Alef],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 63 ∧ verseTotal .Hebrew v1_284 = 4075 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:36 (Pym 94, 4717). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Lamed],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Vav],
    [.Mem, .Shin, .Tav, .He],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Kaf, .Mem, .Shin, .Tav, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet],
    [.Nun, .Bet, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Kaf, .Resh],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Qof, .Tet, .NunFinal],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Vav, .Resh],
    [.He, .Bet, .Qof, .Resh]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 94 ∧ verseTotal .Hebrew v1_285 = 4717 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:37 (Pym 65, 3809). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Tsadi, .Alef, .Tav],
    [.He, .Yod, .Yod, .NunFinal],
    [.Mem, .Nun, .Bet, .Lamed],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Mem, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Alef, .Bet, .NunFinal]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 65 ∧ verseTotal .Hebrew v1_286 = 3809 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:38 (Pym 31, 2190). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Ayin, .Shin, .Resh, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 31 ∧ verseTotal .Hebrew v1_287 = 2190 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:39 (Pym 116, 8359). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Nun, .Bet, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Bet],
    [.Alef, .Tav],
    [.Resh, .Yod, .Bet],
    [.Het, .Resh, .Pe, .Tav, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Nun, .Bet, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Het, .Shin, .KafFinal],
    [.Mem, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Tav],
    [.Resh, .Ayin, .Tav],
    [.Nun, .Bet, .Lamed],
    [.He, .Shin, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Lamed, .Qof, .Het, .Tav, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 116 ∧ verseTotal .Hebrew v1_288 = 8359 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:40 (Pym 63, 2456). -/
def v1_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.He, .Kaf, .Resh, .Mem, .Lamed, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Shin, .Lamed, .Het, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Qof, .Het, .Tav, .KafFinal],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 63 ∧ verseTotal .Hebrew v1_289 = 2456 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:41 (Pym 51, 4406). -/
def v1_290 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Vav, .Tav, .Shin, .Tav, .Het, .Vav],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Lamed, .Shin, .Pe, .Het, .He],
    [.Lamed, .Resh, .Het, .TsadiFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 51 ∧ verseTotal .Hebrew v1_290 = 4406 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:42 (Pym 74, 5646). -/
def v1_291 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .He, .Resh],
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Vav, .Tav, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Het, .Mem, .Shin],
    [.Nun, .Ayin, .Resh, .Tav, .Yod, .He],
    [.He, .He, .Lamed, .Kaf, .Vav, .Tav],
    [.Lamed, .Resh, .Gimel, .Lamed, .He],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 74 ∧ verseTotal .Hebrew v1_291 = 5646 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:43 (Pym 42, 2851). -/
def v1_292 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Nun, .Ayin, .MemFinal],
    [.Lamed, .Qof, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Vav, .Tav, .He, .Yod, .Yod, .NunFinal],
    [.Gimel, .MemFinal],
    [.Shin, .Tav, .Yod, .He, .NunFinal],
    [.Lamed, .Vav],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 42 ∧ verseTotal .Hebrew v1_292 = 2851 := ⟨rfl, rfl⟩

/-- 1 Samuel 25:44 (Pym 41, 3642). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav, .Vav],
    [.Alef, .Shin, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Pe, .Lamed, .Tet, .Yod],
    [.Bet, .NunFinal],
    [.Lamed, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Mem, .Gimel, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 41 ∧ verseTotal .Hebrew v1_293 = 3642 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:1 (Pym 60, 3657). -/
def v1_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Zayin, .Pe, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Tav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Samekh, .Tav, .Tav, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .Tav],
    [.He, .Het, .Kaf, .Yod, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Yod, .Shin, .Yod, .Mem, .NunFinal]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 60 ∧ verseTotal .Hebrew v1_294 = 3657 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:2 (Pym 64, 4961). -/
def v1_295 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Zayin, .Yod, .PeFinal],
    [.Vav, .Alef, .Tav, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Vav, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Zayin, .Yod, .PeFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 64 ∧ verseTotal .Hebrew v1_295 = 4961 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:3 (Pym 74, 4099). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Gimel, .Bet, .Ayin, .Tav],
    [.He, .Het, .Kaf, .Yod, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Yod, .Shin, .Yod, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Yod, .Shin, .Bet],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 74 ∧ verseTotal .Hebrew v1_296 = 4099 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:4 (Pym 32, 1308). -/
def v1_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Nun, .Kaf, .Vav, .NunFinal]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 32 ∧ verseTotal .Hebrew v1_297 = 1308 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:5 (Pym 98, 6654). -/
def v1_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Nun, .He],
    [.Shin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Resh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Bet],
    [.Shin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Kaf, .Bet],
    [.Bet, .Mem, .Ayin, .Gimel, .Lamed],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Het, .Nun, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Vav]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 98 ∧ verseTotal .Hebrew v1_298 = 6654 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:6 (Pym 90, 4160). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Resh, .Dalet],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 90 ∧ verseTotal .Hebrew v1_299 = 4160 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:7 (Pym 82, 4906). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Yod],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Kaf, .Bet],
    [.Yod, .Shin, .NunFinal],
    [.Bet, .Mem, .Ayin, .Gimel, .Lamed],
    [.Vav, .Het, .Nun, .Yod, .Tav, .Vav],
    [.Mem, .Ayin, .Vav, .Kaf, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Bet, .Nun, .Resh],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Shin, .Kaf, .Bet, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Vav]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 82 ∧ verseTotal .Hebrew v1_300 = 4906 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:8 (Pym 73, 3917). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Samekh, .Gimel, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Vav, .Yod, .Bet, .KafFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Kaf, .Nun, .Vav],
    [.Nun, .Alef],
    [.Bet, .Het, .Nun, .Yod, .Tav],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Ayin, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Nun, .He],
    [.Lamed, .Vav]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 73 ∧ verseTotal .Hebrew v1_301 = 3917 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:9 (Pym 47, 2770). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Het, .Yod, .Tav, .He, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Qof, .He]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 47 ∧ verseTotal .Hebrew v1_302 = 2770 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:10 (Pym 56, 1642). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Gimel, .Pe, .Nun, .Vav],
    [.Alef, .Vav],
    [.Yod, .Vav, .Mem, .Vav],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Mem, .Tav],
    [.Alef, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .Resh, .Dalet],
    [.Vav, .Nun, .Samekh, .Pe, .He]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 56 ∧ verseTotal .Hebrew v1_303 = 1642 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:11 (Pym 71, 5216). -/
def v1_304 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Yod],
    [.Bet, .Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Het],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Pe, .Het, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Lamed, .Kaf, .He],
    [.Lamed, .Nun, .Vav]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 71 ∧ verseTotal .Hebrew v1_304 = 5216 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:12 (Pym 96, 6214). -/
def v1_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Pe, .Het, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Resh, .Alef, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Yod, .TsadiFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Resh, .Dalet, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Pe, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 96 ∧ verseTotal .Hebrew v1_305 = 6214 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:13 (Pym 42, 2378). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.He, .Ayin, .Bet, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Mem, .Resh, .Het, .Qof],
    [.Resh, .Bet],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Bet, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 42 ∧ verseTotal .Hebrew v1_306 = 2378 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:14 (Pym 68, 4089). -/
def v1_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Ayin, .Nun, .He],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Tav, .He],
    [.Qof, .Resh, .Alef, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 68 ∧ verseTotal .Hebrew v1_307 = 4089 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:15 (Pym 85, 4757). -/
def v1_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Nun, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav, .He],
    [.Vav, .Mem, .Yod],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Alef, .Het, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 85 ∧ verseTotal .Hebrew v1_308 = 4757 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:16 (Pym 101, 8590). -/
def v1_309 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Yod],
    [.Mem, .Vav, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Alef, .Yod],
    [.Het, .Nun, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Pe, .Het, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Vav]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 101 ∧ verseTotal .Hebrew v1_309 = 8590 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:17 (Pym 54, 2207). -/
def v1_310 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Qof, .Vav, .Lamed, .KafFinal],
    [.Zayin, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 54 ∧ verseTotal .Hebrew v1_310 = 2207 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:18 (Pym 44, 2211). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Mem, .He],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Resh, .Ayin, .He]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 44 ∧ verseTotal .Hebrew v1_311 = 2211 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:19 (Pym 120, 6074). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Samekh, .Yod, .Tav, .KafFinal],
    [.Bet, .Yod],
    [.Yod, .Resh, .Het],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .Nun, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .He, .Samekh, .Tav, .Pe, .Het],
    [.Bet, .Nun, .Het, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 120 ∧ verseTotal .Hebrew v1_312 = 6074 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:20 (Pym 70, 4881). -/
def v1_313 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Yod, .Pe, .Lamed],
    [.Dalet, .Mem, .Yod],
    [.Alef, .Resh, .Tsadi, .He],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .Shin],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet, .PeFinal],
    [.He, .Qof, .Resh, .Alef],
    [.Bet, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 70 ∧ verseTotal .Hebrew v1_313 = 4881 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:21 (Pym 83, 5329). -/
def v1_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Shin, .Vav, .Bet],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Ayin],
    [.Lamed, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Nun, .He],
    [.He, .Samekh, .Kaf, .Lamed, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Gimel, .He],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 83 ∧ verseTotal .Hebrew v1_314 = 5329 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:22 (Pym 44, 1880). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .He]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 44 ∧ verseTotal .Hebrew v1_315 = 1880 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:23 (Pym 70, 4962). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .Nun, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Yod, .Tav, .Yod],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Yod],
    [.Bet, .Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 70 ∧ verseTotal .Hebrew v1_316 = 4962 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:24 (Pym 59, 2995). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .NunFinal],
    [.Tav, .Gimel, .Dalet, .Lamed],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tsadi, .Lamed, .Nun, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Tsadi, .Resh, .He]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 59 ∧ verseTotal .Hebrew v1_317 = 2995 := ⟨rfl, rfl⟩

/-- 1 Samuel 26:25 (Pym 71, 4314). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Gimel, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Kaf, .Lamed],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Bet],
    [.Lamed, .Mem, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 71 ∧ verseTotal .Hebrew v1_318 = 4314 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:1 (Pym 107, 5528). -/
def v1_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Ayin, .Tav, .He],
    [.Alef, .Samekh, .Pe, .He],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.He, .Mem, .Lamed, .Tet],
    [.Alef, .Mem, .Lamed, .Tet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Nun, .Vav, .Alef, .Shin],
    [.Mem, .Mem, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Bet, .Qof, .Shin, .Nun, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Mem, .Lamed, .Tet, .Tav, .Yod],
    [.Mem, .Yod, .Dalet, .Vav]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 107 ∧ verseTotal .Hebrew v1_319 = 5528 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:2 (Pym 48, 3494). -/
def v1_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Vav, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Tav]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 48 ∧ verseTotal .Hebrew v1_320 = 3494 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:3 (Pym 79, 5856). -/
def v1_321 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .MemFinal],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Bet, .Gimel, .Tav],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Bet, .Yod, .Tav, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Shin, .Tav, .Yod],
    [.Nun, .Shin, .Yod, .Vav],
    [.Alef, .Het, .Yod, .Nun, .Ayin, .MemFinal],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Nun, .Bet, .Lamed],
    [.He, .Kaf, .Resh, .Mem, .Lamed, .Yod, .Tav]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 79 ∧ verseTotal .Hebrew v1_321 = 5856 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:4 (Pym 34, 1758). -/
def v1_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Gimel, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Bet, .Qof, .Shin, .Vav]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 34 ∧ verseTotal .Hebrew v1_322 = 1758 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:5 (Pym 83, 4878). -/
def v1_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Alef, .MemFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Bet, .Alef, .Het, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Alef, .Shin, .Bet, .He],
    [.Shin, .MemFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 83 ∧ verseTotal .Hebrew v1_323 = 4878 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:6 (Pym 54, 2587). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Tsadi, .Qof, .Lamed, .Gimel],
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Yod, .Tav, .He],
    [.Tsadi, .Qof, .Lamed, .Gimel],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 54 ∧ verseTotal .Hebrew v1_324 = 2587 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:7 (Pym 47, 3260). -/
def v1_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Shin, .Dalet, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 47 ∧ verseTotal .Hebrew v1_325 = 3260 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:8 (Pym 81, 5043). -/
def v1_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Shin, .Tet, .Vav],
    [.Alef, .Lamed],
    [.He, .Gimel, .Shin, .Vav, .Resh, .Yod],
    [.Vav, .He, .Gimel, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Yod, .Shin, .Bet, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Vav, .Alef, .KafFinal],
    [.Shin, .Vav, .Resh, .He],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 81 ∧ verseTotal .Hebrew v1_326 = 5043 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:9 (Pym 70, 3230). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .He],
    [.Vav, .Lamed, .Qof, .Het],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Kaf, .Yod, .Shin]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 70 ∧ verseTotal .Hebrew v1_327 = 3230 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:10 (Pym 63, 2697). -/
def v1_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Pe, .Shin, .Tet, .Tav, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Nun, .Gimel, .Bet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .Gimel, .Bet],
    [.He, .Yod, .Resh, .Het, .Mem, .Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Nun, .Gimel, .Bet],
    [.He, .Qof, .Yod, .Nun, .Yod]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 63 ∧ verseTotal .Hebrew v1_328 = 2697 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:11 (Pym 82, 5038). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .He],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Gimel, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Pe, .NunFinal],
    [.Yod, .Gimel, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Ayin, .Shin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Kaf, .He],
    [.Mem, .Shin, .Pe, .Tet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet],
    [.Bet, .Shin, .Dalet, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 82 ∧ verseTotal .Hebrew v1_329 = 5038 := ⟨rfl, rfl⟩

/-- 1 Samuel 27:12 (Pym 50, 2330). -/
def v1_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .NunFinal],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Bet, .Alef, .Shin],
    [.He, .Bet, .Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Mem, .Vav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 50 ∧ verseTotal .Hebrew v1_330 = 2330 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:1 (Pym 89, 5611). -/
def v1_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .Dalet, .Ayin],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Yod],
    [.Tav, .Tsadi, .Alef],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .KafFinal]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 89 ∧ verseTotal .Hebrew v1_331 = 5611 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:2 (Pym 73, 5336). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Tav, .He],
    [.Tav, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Resh],
    [.Lamed, .Resh, .Alef, .Shin, .Yod],
    [.Alef, .Shin, .Yod, .Mem, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 73 ∧ verseTotal .Hebrew v1_332 = 5336 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:3 (Pym 69, 4450). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Mem, .Tav],
    [.Vav, .Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Resh, .Mem, .He],
    [.Vav, .Bet, .Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.He, .Samekh, .Yod, .Resh],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Dalet, .Ayin, .Nun, .Yod, .MemFinal],
    [.Mem, .He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 69 ∧ verseTotal .Hebrew v1_333 = 4450 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:4 (Pym 55, 3301). -/
def v1_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Shin, .Vav, .Nun, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Gimel, .Lamed, .Bet, .Ayin]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 55 ∧ verseTotal .Hebrew v1_334 = 3301 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:5 (Pym 35, 2446). -/
def v1_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .Yod, .Het, .Resh, .Dalet],
    [.Lamed, .Bet, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 35 ∧ verseTotal .Hebrew v1_335 = 2446 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:6 (Pym 49, 1885). -/
def v1_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Bet, .Het, .Lamed, .Mem, .Vav, .Tav],
    [.Gimel, .MemFinal],
    [.Bet, .Alef, .Vav, .Resh, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Bet, .Yod, .Alef, .MemFinal]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 49 ∧ verseTotal .Hebrew v1_336 = 1885 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:7 (Pym 83, 5023). -/
def v1_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Bet, .Qof, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Shin, .Tav],
    [.Bet, .Ayin, .Lamed, .Tav],
    [.Alef, .Vav, .Bet],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Dalet, .Resh, .Shin, .He],
    [.Bet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Alef, .Shin, .Tav],
    [.Bet, .Ayin, .Lamed, .Tav],
    [.Alef, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .NunFinal],
    [.Dalet, .Vav, .Resh]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 83 ∧ verseTotal .Hebrew v1_337 = 5023 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:8 (Pym 96, 5150). -/
def v1_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Het, .Pe, .Shin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Samekh, .Vav, .Mem, .Yod],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Bet, .Alef, .Vav, .Bet],
    [.Vav, .He, .Ayin, .Lamed, .Yod],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 96 ∧ verseTotal .Hebrew v1_338 = 5150 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:9 (Pym 89, 8826). -/
def v1_339 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Dalet, .Ayin, .Nun, .Yod],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Alef, .Tav, .He],
    [.Mem, .Tav, .Nun, .Qof, .Shin],
    [.Bet, .Nun, .Pe, .Shin, .Yod],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 89 ∧ verseTotal .Hebrew v1_339 = 8826 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:10 (Pym 42, 1825). -/
def v1_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .Qof, .Resh, .KafFinal],
    [.Ayin, .Vav, .NunFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 42 ∧ verseTotal .Hebrew v1_340 = 1825 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:11 (Pym 37, 2755). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Alef, .Ayin, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Ayin, .Lamed, .Yod],
    [.Lamed, .Yod]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 37 ∧ verseTotal .Hebrew v1_341 = 2755 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:12 (Pym 64, 5591). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Tav, .Zayin, .Ayin, .Qof],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Resh, .Mem, .Yod, .Tav, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 64 ∧ verseTotal .Hebrew v1_342 = 5591 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:13 (Pym 61, 4294). -/
def v1_343 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Resh, .Alef, .Yod, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 61 ∧ verseTotal .Hebrew v1_343 = 4294 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:14 (Pym 74, 4539). -/
def v1_344 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Mem, .He],
    [.Tav, .Alef, .Resh, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Zayin, .Qof, .NunFinal],
    [.Ayin, .Lamed, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Tet, .He],
    [.Mem, .Ayin, .Yod, .Lamed],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Qof, .Dalet],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 74 ∧ verseTotal .Hebrew v1_344 = 4539 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:15 (Pym 129, 7193). -/
def v1_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Mem, .He],
    [.He, .Resh, .Gimel, .Zayin, .Tav, .Nun, .Yod],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod],
    [.Vav, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Gimel, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.He, .Nun, .Bet, .Yod, .Alef, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Het, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Qof, .Resh, .Alef, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 129 ∧ verseTotal .Hebrew v1_345 = 7193 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:16 (Pym 39, 2289). -/
def v1_346 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Lamed, .Mem, .He],
    [.Tav, .Shin, .Alef, .Lamed, .Nun, .Yod],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh, .KafFinal]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 39 ∧ verseTotal .Hebrew v1_346 = 2289 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:17 (Pym 55, 3063). -/
def v1_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Lamed, .Resh, .Ayin, .KafFinal],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 55 ∧ verseTotal .Hebrew v1_347 = 3063 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:18 (Pym 64, 3863). -/
def v1_348 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.Bet, .Ayin, .Mem, .Lamed, .Qof],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 64 ∧ verseTotal .Hebrew v1_348 = 3863 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:19 (Pym 73, 5801). -/
def v1_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .Het, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 73 ∧ verseTotal .Hebrew v1_349 = 5801 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:20 (Pym 77, 3105). -/
def v1_350 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .He, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Mem, .Lamed, .Alef],
    [.Qof, .Vav, .Mem, .Tav, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Gimel, .MemFinal],
    [.Kaf, .Het],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 77 ∧ verseTotal .Hebrew v1_350 = 3105 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:21 (Pym 89, 7109). -/
def v1_351 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Tav, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Nun, .Bet, .He, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Shin, .Mem, .Ayin, .He],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Bet, .Qof, .Vav, .Lamed, .KafFinal],
    [.Vav, .Alef, .Shin, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Kaf, .Pe, .Yod],
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 89 ∧ verseTotal .Hebrew v1_351 = 7109 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:22 (Pym 60, 4287). -/
def v1_352 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Vav, .Alef, .Shin, .Mem, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Pe, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .KafFinal],
    [.Kaf, .Het],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 60 ∧ verseTotal .Hebrew v1_352 = 4287 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:23 (Pym 63, 2824). -/
def v1_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Pe, .Resh, .Tsadi, .Vav],
    [.Bet, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Lamed, .Qof, .Lamed, .MemFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Tet, .He]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 63 ∧ verseTotal .Hebrew v1_353 = 2824 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:24 (Pym 48, 4717). -/
def v1_354 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Shin, .He],
    [.Ayin, .Gimel, .Lamed],
    [.Mem, .Resh, .Bet, .Qof],
    [.Bet, .Bet, .Yod, .Tav],
    [.Vav, .Tav, .Mem, .He, .Resh],
    [.Vav, .Tav, .Zayin, .Bet, .Het, .He, .Vav],
    [.Vav, .Tav, .Qof, .Het],
    [.Qof, .Mem, .Het],
    [.Vav, .Tav, .Lamed, .Shin],
    [.Vav, .Tav, .Pe, .He, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 48 ∧ verseTotal .Hebrew v1_354 = 4717 := ⟨rfl, rfl⟩

/-- 1 Samuel 28:25 (Pym 47, 1885). -/
def v1_355 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Shin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 47 ∧ verseTotal .Hebrew v1_355 = 1885 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:1 (Pym 50, 3472). -/
def v1_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Pe, .Qof, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Nun, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 50 ∧ verseTotal .Hebrew v1_356 = 3472 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:2 (Pym 55, 3604). -/
def v1_357 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Het, .Resh, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Kaf, .Yod, .Shin]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 55 ∧ verseTotal .Hebrew v1_357 = 3604 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:3 (Pym 126, 7702). -/
def v1_358 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .He],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Zayin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Tav, .Yod],
    [.Zayin, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Zayin, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Bet, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 126 ∧ verseTotal .Hebrew v1_358 = 7702 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:4 (Pym 139, 9540). -/
def v1_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tsadi, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Shin, .Bet],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Qof, .Dalet, .Tav, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Dalet],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Shin, .Tet, .NunFinal],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Bet, .Mem, .He],
    [.Yod, .Tav, .Resh, .Tsadi, .He],
    [.Zayin, .He],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .He, .MemFinal]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 139 ∧ verseTotal .Hebrew v1_359 = 9540 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:5 (Pym 51, 2626). -/
def v1_360 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Zayin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Mem, .Het, .Lamed, .Vav, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Kaf, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Alef, .Lamed, .Pe, .Yod, .Vav],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Bet, .Resh, .Bet, .Bet, .Tav, .Vav]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 51 ∧ verseTotal .Hebrew v1_360 = 2626 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:6 (Pym 115, 5386). -/
def v1_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Tsadi, .Alef, .Tav, .KafFinal],
    [.Vav, .Bet, .Alef, .KafFinal],
    [.Alef, .Tav, .Yod],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Resh, .Ayin, .He],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Bet, .Alef, .KafFinal],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Samekh, .Resh, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Alef, .Tav, .He]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 115 ∧ verseTotal .Hebrew v1_361 = 5386 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:7 (Pym 39, 3627). -/
def v1_362 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Vav, .Bet],
    [.Vav, .Lamed, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 39 ∧ verseTotal .Hebrew v1_362 = 3627 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:8 (Pym 89, 4352). -/
def v1_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Mem, .He],
    [.Mem, .Tsadi, .Alef, .Tav],
    [.Bet, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Vav, .Alef],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Tav, .Yod],
    [.Bet, .Alef, .Yod, .Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 89 ∧ verseTotal .Hebrew v1_363 = 4352 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:9 (Pym 77, 4130). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Alef, .Tav, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Mem, .Lamed, .Alef, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .KafFinal],
    [.Shin, .Resh, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 77 ∧ verseTotal .Hebrew v1_364 = 4130 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:10 (Pym 53, 3738). -/
def v1_365 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .He, .Shin, .Kaf, .Mem, .Tav, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Alef, .Vav, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Vav]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 53 ∧ verseTotal .Hebrew v1_365 = 3738 := ⟨rfl, rfl⟩

/-- 1 Samuel 29:11 (Pym 56, 4369). -/
def v1_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 56 ∧ verseTotal .Hebrew v1_366 = 4369 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:1 (Pym 74, 4333). -/
def v1_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Tsadi, .Qof, .Lamed, .Gimel],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Pe, .Shin, .Tet, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Gimel, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Tsadi, .Qof, .Lamed, .Gimel],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Qof, .Lamed, .Gimel],
    [.Vav, .Yod, .Shin, .Resh, .Pe, .Vav],
    [.Alef, .Tav, .He],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 74 ∧ verseTotal .Hebrew v1_367 = 4333 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:2 (Pym 54, 3209). -/
def v1_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Mem, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.He, .Mem, .Yod, .Tav, .Vav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Nun, .He, .Gimel, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Dalet, .Resh, .Kaf, .MemFinal]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 54 ∧ verseTotal .Hebrew v1_368 = 3209 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:3 (Pym 54, 3077). -/
def v1_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Resh, .Vav, .Pe, .He],
    [.Bet, .Alef, .Shin],
    [.Vav, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Nun, .Shin, .Bet, .Vav]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 54 ∧ verseTotal .Hebrew v1_369 = 3077 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:4 (Pym 46, 3150). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He, .MemFinal],
    [.Kaf, .Het],
    [.Lamed, .Bet, .Kaf, .Vav, .Tav]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 46 ∧ verseTotal .Hebrew v1_370 = 3150 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:5 (Pym 47, 3509). -/
def v1_371 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.Nun, .Shin, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Nun, .Shin, .Bet, .Vav],
    [.Alef, .Het, .Yod, .Nun, .Ayin, .MemFinal],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Nun, .Bet, .Lamed],
    [.He, .Kaf, .Resh, .Mem, .Lamed, .Yod]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 47 ∧ verseTotal .Hebrew v1_371 = 3509 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:6 (Pym 73, 3941). -/
def v1_372 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Samekh, .Qof, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Resh, .He],
    [.Nun, .Pe, .Shin],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 73 ∧ verseTotal .Hebrew v1_372 = 3941 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:7 (Pym 60, 3128). -/
def v1_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .Yod, .Shin, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.He, .Alef, .Pe, .Dalet],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 60 ∧ verseTotal .Hebrew v1_373 = 3128 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:8 (Pym 66, 3857). -/
def v1_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Dalet],
    [.He, .Zayin, .He],
    [.He, .Alef, .Shin, .Gimel, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Resh, .Dalet, .PeFinal],
    [.Kaf, .Yod],
    [.He, .Shin, .Gimel],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Vav, .He, .Tsadi, .Lamed],
    [.Tav, .Tsadi, .Yod, .Lamed]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 66 ∧ verseTotal .Hebrew v1_374 = 3857 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:9 (Pym 53, 3901). -/
def v1_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.He, .Bet, .Shin, .Vav, .Resh],
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Vav]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 53 ∧ verseTotal .Hebrew v1_375 = 3901 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:10 (Pym 58, 4405). -/
def v1_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Dalet, .Vav, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Pe, .Gimel, .Resh, .Vav],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed],
    [.He, .Bet, .Shin, .Vav, .Resh]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 58 ∧ verseTotal .Hebrew v1_376 = 4405 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:11 (Pym 54, 2867). -/
def v1_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Shin, .Qof, .He, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 54 ∧ verseTotal .Hebrew v1_377 = 2867 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:12 (Pym 77, 5229). -/
def v1_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Pe, .Lamed, .Het],
    [.Dalet, .Bet, .Lamed, .He],
    [.Vav, .Shin, .Nun, .Yod],
    [.Tsadi, .Mem, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Tav, .Shin, .Bet],
    [.Resh, .Vav, .Het, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Tav, .He],
    [.Mem, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Lamed, .Yod, .Lamed, .Vav, .Tav]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 77 ∧ verseTotal .Hebrew v1_378 = 5229 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:13 (Pym 79, 4337). -/
def v1_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Mem, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Yod],
    [.Mem, .Zayin, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Resh],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Het, .Lamed, .Yod, .Tav, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 79 ∧ verseTotal .Hebrew v1_379 = 4337 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:14 (Pym 54, 3699). -/
def v1_380 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Pe, .Shin, .Tet, .Nun, .Vav],
    [.Nun, .Gimel, .Bet],
    [.He, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .Gimel, .Bet],
    [.Kaf, .Lamed, .Bet],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Qof, .Lamed, .Gimel],
    [.Shin, .Resh, .Pe, .Nun, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 54 ∧ verseTotal .Hebrew v1_380 = 3699 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:15 (Pym 87, 3939). -/
def v1_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.He, .Tav, .Vav, .Resh, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Dalet],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Bet, .Ayin, .He],
    [.Lamed, .Yod],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Tav, .Mem, .Yod, .Tav, .Nun, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Samekh, .Gimel, .Resh, .Nun, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Alef, .Vav, .Resh, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Dalet],
    [.He, .Zayin, .He]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 87 ∧ verseTotal .Hebrew v1_381 = 3939 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:16 (Pym 81, 4887). -/
def v1_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .He, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Tet, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Gimel, .Gimel, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Shin, .Lamed, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 81 ∧ verseTotal .Hebrew v1_382 = 4887 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:17 (Pym 76, 4713). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He, .Nun, .Shin, .PeFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Lamed, .Mem, .Het, .Resh, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Lamed, .Tet],
    [.Mem, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Nun, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh, .Vav]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 76 ∧ verseTotal .Hebrew v1_383 = 4713 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:18 (Pym 39, 3118). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het, .Vav],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Nun, .Shin, .Yod, .Vav],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 39 ∧ verseTotal .Hebrew v1_384 = 3118 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:19 (Pym 66, 3106). -/
def v1_385 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Ayin, .Dalet, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Vav, .Mem, .Shin, .Lamed, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het, .Vav],
    [.Lamed, .He, .MemFinal],
    [.He, .Kaf, .Lamed],
    [.He, .Shin, .Yod, .Bet],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 66 ∧ verseTotal .Hebrew v1_385 = 3106 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:20 (Pym 51, 2148). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Bet, .Qof, .Resh],
    [.Nun, .He, .Gimel, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Qof, .Nun, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Zayin, .He],
    [.Shin, .Lamed, .Lamed],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 51 ∧ verseTotal .Hebrew v1_386 = 2148 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:21 (Pym 106, 7740). -/
def v1_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Gimel, .Resh, .Vav],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed],
    [.He, .Bet, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 106 ∧ verseTotal .Hebrew v1_387 = 7740 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:22 (Pym 109, 6963). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Resh, .Ayin],
    [.Vav, .Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Mem, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Vav],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .He, .Shin, .Lamed, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Nun, .He, .Gimel, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 109 ∧ verseTotal .Hebrew v1_388 = 6963 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:23 (Pym 67, 4829). -/
def v1_389 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Resh],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Dalet, .Vav, .Dalet],
    [.He, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .Nun, .Vav]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 67 ∧ verseTotal .Hebrew v1_389 = 4829 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:24 (Pym 58, 2219). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Kaf, .Het, .Lamed, .Qof],
    [.He, .Yod, .Resh, .Dalet],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Kaf, .Het, .Lamed, .Qof],
    [.He, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Yod, .Het, .Lamed, .Qof, .Vav]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 58 ∧ verseTotal .Hebrew v1_390 = 2219 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:25 (Pym 47, 1987). -/
def v1_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Mem, .He],
    [.Lamed, .Het, .Qof],
    [.Vav, .Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 47 ∧ verseTotal .Hebrew v1_391 = 1987 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:26 (Pym 64, 2681). -/
def v1_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Tsadi, .Qof, .Lamed, .Gimel],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .He, .Shin, .Lamed, .Lamed],
    [.Lamed, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Resh, .Kaf, .He],
    [.Mem, .Shin, .Lamed, .Lamed],
    [.Alef, .Yod, .Bet, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 64 ∧ verseTotal .Hebrew v1_392 = 2681 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:27 (Pym 32, 3365). -/
def v1_393 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Resh, .Mem, .Vav, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav, .Resh]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 32 ∧ verseTotal .Hebrew v1_393 = 3365 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:28 (Pym 32, 3794). -/
def v1_394 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Resh, .Ayin, .Resh],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Shin, .Pe, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Alef, .Shin, .Tav, .Mem, .Ayin]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 32 ∧ verseTotal .Hebrew v1_394 = 3794 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:29 (Pym 40, 2906). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Resh, .Kaf, .Lamed],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Yod, .Resh, .Het, .Mem, .Alef, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Qof, .Yod, .Nun, .Yod]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 40 ∧ verseTotal .Hebrew v1_395 = 2906 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:30 (Pym 31, 2988). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Mem, .He],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Bet, .Vav, .Resh],
    [.Ayin, .Shin, .NunFinal],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Tav, .KafFinal]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 31 ∧ verseTotal .Hebrew v1_396 = 2988 := ⟨rfl, rfl⟩

/-- 1 Samuel 30:31 (Pym 43, 3182). -/
def v1_397 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .He, .Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 43 ∧ verseTotal .Hebrew v1_397 = 3182 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:1 (Pym 61, 4228). -/
def v1_398 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Pe, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.He, .Gimel, .Lamed, .Bet, .Ayin]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 61 ∧ verseTotal .Hebrew v1_398 = 4228 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:2 (Pym 69, 5783). -/
def v1_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Qof, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Shin, .Vav, .Ayin],
    [.Bet, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 69 ∧ verseTotal .Hebrew v1_399 = 5783 := ⟨rfl, rfl⟩
