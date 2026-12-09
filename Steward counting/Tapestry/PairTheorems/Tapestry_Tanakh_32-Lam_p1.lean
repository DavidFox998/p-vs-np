/-!
# The Tapestry — Tanakh 32-Lam, part 1 of 1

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


/-- Lamentations 1:1 (Pym 58, 4581). -/
def v0_0 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Kaf, .He],
    [.Yod, .Shin, .Bet, .He],
    [.Bet, .Dalet, .Dalet],
    [.He, .Ayin, .Yod, .Resh],
    [.Resh, .Bet, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.He, .Yod, .Tav, .He],
    [.Kaf, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Resh, .Bet, .Tav, .Yod],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Shin, .Resh, .Tav, .Yod],
    [.Bet, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Mem, .Samekh]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 58 ∧ verseTotal .Hebrew v0_0 = 4581 := ⟨rfl, rfl⟩

/-- Lamentations 1:2 (Pym 64, 2063). -/
def v0_1 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Vav],
    [.Tav, .Bet, .Kaf, .He],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Dalet, .Mem, .Ayin, .Tav, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Het, .Yod, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .He, .Bet, .Yod, .He],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Yod, .He],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .He],
    [.He, .Yod, .Vav],
    [.Lamed, .He],
    [.Lamed, .Alef, .Yod, .Bet, .Yod, .MemFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 64 ∧ verseTotal .Hebrew v0_1 = 2063 := ⟨rfl, rfl⟩

/-- Lamentations 1:3 (Pym 65, 2757). -/
def v0_2 : VerseOf .Hebrew := [
    [.Gimel, .Lamed, .Tav, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Ayin, .Nun, .Yod],
    [.Vav, .Mem, .Resh, .Bet],
    [.Ayin, .Bet, .Dalet, .He],
    [.He, .Yod, .Alef],
    [.Yod, .Shin, .Bet, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .He],
    [.Mem, .Nun, .Vav, .Het],
    [.Kaf, .Lamed],
    [.Resh, .Dalet, .Pe, .Yod, .He],
    [.He, .Shin, .Yod, .Gimel, .Vav, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 65 ∧ verseTotal .Hebrew v0_2 = 2757 := ⟨rfl, rfl⟩

/-- Lamentations 1:4 (Pym 68, 3989). -/
def v0_3 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Bet, .Lamed, .Vav, .Tav],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Bet, .Alef, .Yod],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .He],
    [.Shin, .Vav, .Mem, .Mem, .Yod, .NunFinal],
    [.Kaf, .He, .Nun, .Yod, .He],
    [.Nun, .Alef, .Nun, .Het, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Tav, .Yod, .He],
    [.Nun, .Vav, .Gimel, .Vav, .Tav],
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Resh],
    [.Lamed, .He]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 68 ∧ verseTotal .Hebrew v0_3 = 3989 := ⟨rfl, rfl⟩

/-- Lamentations 1:5 (Pym 57, 3047). -/
def v0_4 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav],
    [.Tsadi, .Resh, .Yod, .He],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Alef, .Yod, .Bet, .Yod, .He],
    [.Shin, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Gimel, .He],
    [.Ayin, .Lamed],
    [.Resh, .Bet],
    [.Pe, .Shin, .Ayin, .Yod, .He],
    [.Ayin, .Vav, .Lamed, .Lamed, .Yod, .He],
    [.He, .Lamed, .Kaf, .Vav],
    [.Shin, .Bet, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Tsadi, .Resh]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 57 ∧ verseTotal .Hebrew v0_4 = 3047 := ⟨rfl, rfl⟩

/-- Lamentations 1:6 (Pym 59, 2742). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Resh, .He],
    [.He, .Yod, .Vav],
    [.Shin, .Resh, .Yod, .He],
    [.Kaf, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Mem, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Lamed, .Alef],
    [.Kaf, .Het],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Resh, .Vav, .Dalet, .PeFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 59 ∧ verseTotal .Hebrew v0_5 = 2742 := ⟨rfl, rfl⟩

/-- Lamentations 1:7 (Pym 86, 4988). -/
def v0_6 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Mem, .Yod],
    [.Ayin, .Nun, .Yod, .He],
    [.Vav, .Mem, .Resh, .Vav, .Dalet, .Yod, .He],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Mem, .Dalet, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Mem, .Yod, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Bet, .Nun, .Pe, .Lamed],
    [.Ayin, .Mem, .He],
    [.Bet, .Yod, .Dalet],
    [.Tsadi, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Zayin, .Resh],
    [.Lamed, .He],
    [.Resh, .Alef, .Vav, .He],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Het, .Qof, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Bet, .Tav, .He]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 86 ∧ verseTotal .Hebrew v0_6 = 4988 := ⟨rfl, rfl⟩

/-- Lamentations 1:8 (Pym 68, 3524). -/
def v0_7 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef],
    [.Het, .Tet, .Alef, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Nun, .Yod, .Dalet, .He],
    [.He, .Yod, .Tav, .He],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .Bet, .Dalet, .Yod, .He],
    [.He, .Zayin, .Yod, .Lamed, .Vav, .He],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Resh, .Vav, .Tav, .He],
    [.Gimel, .MemFinal],
    [.He, .Yod, .Alef],
    [.Nun, .Alef, .Nun, .Het, .He],
    [.Vav, .Tav, .Shin, .Bet],
    [.Alef, .Het, .Vav, .Resh]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 68 ∧ verseTotal .Hebrew v0_7 = 3524 := ⟨rfl, rfl⟩

/-- Lamentations 1:9 (Pym 65, 3574). -/
def v0_8 : VerseOf .Hebrew := [
    [.Tet, .Mem, .Alef, .Tav, .He],
    [.Bet, .Shin, .Vav, .Lamed, .Yod, .He],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .He],
    [.Alef, .Het, .Resh, .Yod, .Tav, .He],
    [.Vav, .Tav, .Resh, .Dalet],
    [.Pe, .Lamed, .Alef, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Lamed, .He],
    [.Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Kaf, .Yod],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 65 ∧ verseTotal .Hebrew v0_8 = 3574 := ⟨rfl, rfl⟩

/-- Lamentations 1:10 (Pym 56, 3549). -/
def v0_9 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Vav],
    [.Pe, .Resh, .Shin],
    [.Tsadi, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Mem, .Dalet, .Yod, .He],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Tav, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Mem, .Qof, .Dalet, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Qof, .He, .Lamed],
    [.Lamed, .KafFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 56 ∧ verseTotal .Hebrew v0_9 = 3549 := ⟨rfl, rfl⟩

/-- Lamentations 1:11 (Pym 69, 3195). -/
def v0_10 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .He],
    [.Nun, .Alef, .Nun, .Het, .Yod, .MemFinal],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Mem, .Het, .Mem, .Vav, .Dalet, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Kaf, .Lamed],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Nun, .Pe, .Shin],
    [.Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Bet, .Yod, .Tet, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Zayin, .Vav, .Lamed, .Lamed, .He]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 69 ∧ verseTotal .Hebrew v0_10 = 3195 := ⟨rfl, rfl⟩

/-- Lamentations 1:12 (Pym 72, 3084). -/
def v0_11 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Bet, .Yod, .Tet, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Mem, .Kaf, .Alef, .Vav, .Bet],
    [.Kaf, .Mem, .Kaf, .Alef, .Bet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Vav, .Lamed, .Lamed],
    [.Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Gimel, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 72 ∧ verseTotal .Hebrew v0_11 = 3084 := ⟨rfl, rfl⟩

/-- Lamentations 1:13 (Pym 61, 5268). -/
def v0_12 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Resh, .Vav, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Shin],
    [.Bet, .Ayin, .Tsadi, .Mem, .Tav, .Yod],
    [.Vav, .Yod, .Resh, .Dalet, .Nun, .He],
    [.Pe, .Resh, .Shin],
    [.Resh, .Shin, .Tav],
    [.Lamed, .Resh, .Gimel, .Lamed, .Yod],
    [.He, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Alef, .Het, .Vav, .Resh],
    [.Nun, .Tav, .Nun, .Nun, .Yod],
    [.Shin, .Mem, .Mem, .He],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Dalet, .Vav, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 61 ∧ verseTotal .Hebrew v0_12 = 5268 := ⟨rfl, rfl⟩

/-- Lamentations 1:14 (Pym 60, 3756). -/
def v0_13 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Yod, .Shin, .Tav, .Resh, .Gimel, .Vav],
    [.Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod],
    [.He, .Kaf, .Shin, .Yod, .Lamed],
    [.Kaf, .Het, .Yod],
    [.Nun, .Tav, .Nun, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Qof, .Vav, .MemFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 60 ∧ verseTotal .Hebrew v0_13 = 3756 := ⟨rfl, rfl⟩

/-- Lamentations 1:15 (Pym 60, 4028). -/
def v0_14 : VerseOf .Hebrew := [
    [.Samekh, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Alef, .Bet, .Yod, .Resh, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Qof, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Shin, .Bet, .Resh],
    [.Bet, .Het, .Vav, .Resh, .Yod],
    [.Gimel, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Bet, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 60 ∧ verseTotal .Hebrew v0_14 = 4028 := ⟨rfl, rfl⟩

/-- Lamentations 1:16 (Pym 70, 3010). -/
def v0_15 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Alef, .Nun, .Yod],
    [.Bet, .Vav, .Kaf, .Yod, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Yod, .Resh, .Dalet, .He],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Het, .Qof],
    [.Mem, .Mem, .Nun, .Yod],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Mem, .Shin, .Yod, .Bet],
    [.Nun, .Pe, .Shin, .Yod],
    [.He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Vav, .Mem, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 70 ∧ verseTotal .Hebrew v0_15 = 3010 := ⟨rfl, rfl⟩

/-- Lamentations 1:17 (Pym 64, 2953). -/
def v0_16 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Shin, .He],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Yod, .He],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Lamed, .He],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Samekh, .Bet, .Yod, .Bet, .Yod, .Vav],
    [.Tsadi, .Resh, .Yod, .Vav],
    [.He, .Yod, .Tav, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Nun, .Dalet, .He],
    [.Bet, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 64 ∧ verseTotal .Hebrew v0_16 = 2953 := ⟨rfl, rfl⟩

/-- Lamentations 1:18 (Pym 63, 3451). -/
def v0_17 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Pe, .Yod, .He, .Vav],
    [.Mem, .Resh, .Yod, .Tav, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .Vav],
    [.Mem, .Kaf, .Alef, .Bet, .Yod],
    [.Bet, .Tav, .Vav, .Lamed, .Tav, .Yod],
    [.Vav, .Bet, .Het, .Vav, .Resh, .Yod],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Shin, .Bet, .Yod]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 63 ∧ verseTotal .Hebrew v0_17 = 3451 := ⟨rfl, rfl⟩

/-- Lamentations 1:19 (Pym 60, 3550). -/
def v0_18 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Lamed, .Mem, .Alef, .He, .Bet, .Yod],
    [.He, .Mem, .He],
    [.Resh, .Mem, .Vav, .Nun, .Yod],
    [.Kaf, .He, .Nun, .Yod],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Gimel, .Vav, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Qof, .Shin, .Vav],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Mem, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .MemFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 60 ∧ verseTotal .Hebrew v0_18 = 3550 := ⟨rfl, rfl⟩

/-- Lamentations 1:20 (Pym 63, 4242). -/
def v0_19 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Ayin, .Yod],
    [.Het, .Mem, .Resh, .Mem, .Resh, .Vav],
    [.Nun, .He, .Pe, .KafFinal],
    [.Lamed, .Bet, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Vav],
    [.Mem, .Resh, .Yod, .Tav, .Yod],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Shin, .Kaf, .Lamed, .He],
    [.Het, .Resh, .Bet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Kaf, .Mem, .Vav, .Tav]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 63 ∧ verseTotal .Hebrew v0_19 = 4242 := ⟨rfl, rfl⟩

/-- Lamentations 1:21 (Pym 70, 5179). -/
def v0_20 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Alef, .Nun, .Het, .He],
    [.Alef, .Nun, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Resh, .Ayin, .Tav, .Yod],
    [.Shin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.He, .Bet, .Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .Alef, .Tav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Mem, .Vav, .Nun, .Yod]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 70 ∧ verseTotal .Hebrew v0_20 = 5179 := ⟨rfl, rfl⟩

/-- Lamentations 1:22 (Pym 59, 4453). -/
def v0_21 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Alef],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Ayin, .Vav, .Lamed, .Lamed],
    [.Lamed, .Mem, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Vav, .Lamed, .Lamed, .Tav],
    [.Lamed, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Vav, .Tav],
    [.Alef, .Nun, .Het, .Tav, .Yod],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Dalet, .Vav, .Yod]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 59 ∧ verseTotal .Hebrew v0_21 = 4453 := ⟨rfl, rfl⟩

/-- Lamentations 2:1 (Pym 68, 4656). -/
def v0_22 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Kaf, .He],
    [.Yod, .Ayin, .Yod, .Bet],
    [.Bet, .Alef, .Pe, .Vav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Shin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Kaf, .Resh],
    [.He, .Dalet, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Pe, .Vav]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 68 ∧ verseTotal .Hebrew v0_22 = 4656 := ⟨rfl, rfl⟩

/-- Lamentations 2:2 (Pym 66, 4218). -/
def v0_23 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Het, .Mem, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Alef, .Vav, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.He, .Resh, .Samekh],
    [.Bet, .Ayin, .Bet, .Resh, .Tav, .Vav],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod],
    [.Bet, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Gimel, .Yod, .Ayin],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Het, .Lamed, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Shin, .Resh, .Yod, .He]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 66 ∧ verseTotal .Hebrew v0_23 = 4218 := ⟨rfl, rfl⟩

/-- Lamentations 2:3 (Pym 65, 3131). -/
def v0_24 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Ayin],
    [.Bet, .Het, .Resh, .Yod],
    [.Alef, .PeFinal],
    [.Kaf, .Lamed],
    [.Qof, .Resh, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Shin, .Yod, .Bet],
    [.Alef, .Het, .Vav, .Resh],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet],
    [.Vav, .Yod, .Bet, .Ayin, .Resh],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Alef, .Shin],
    [.Lamed, .He, .Bet, .He],
    [.Alef, .Kaf, .Lamed, .He],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 65 ∧ verseTotal .Hebrew v0_24 = 3131 := ⟨rfl, rfl⟩

/-- Lamentations 2:4 (Pym 58, 3914). -/
def v0_25 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Qof, .Shin, .Tav, .Vav],
    [.Kaf, .Alef, .Vav, .Yod, .Bet],
    [.Nun, .Tsadi, .Bet],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .Tsadi, .Resh],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Mem, .Dalet, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Shin, .Pe, .KafFinal],
    [.Kaf, .Alef, .Shin],
    [.Het, .Mem, .Tav, .Vav]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 58 ∧ verseTotal .Hebrew v0_25 = 3914 := ⟨rfl, rfl⟩

/-- Lamentations 2:5 (Pym 64, 3877). -/
def v0_26 : VerseOf .Hebrew := [
    [.He, .Yod, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Alef, .Vav, .Yod, .Bet],
    [.Bet, .Lamed, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Lamed, .Ayin],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .He],
    [.Shin, .Het, .Tav],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Bet],
    [.Bet, .Bet, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Tav, .Alef, .Nun, .Yod, .He],
    [.Vav, .Alef, .Nun, .Yod, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 64 ∧ verseTotal .Hebrew v0_26 = 3877 := ⟨rfl, rfl⟩

/-- Lamentations 2:6 (Pym 58, 3231). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Mem, .Samekh],
    [.Kaf, .Gimel, .NunFinal],
    [.Shin, .Kaf, .Vav],
    [.Shin, .Het, .Tav],
    [.Mem, .Vav, .Ayin, .Dalet, .Vav],
    [.Shin, .Kaf, .Het],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Shin, .Bet, .Tav],
    [.Vav, .Yod, .Nun, .Alef, .TsadiFinal],
    [.Bet, .Zayin, .Ayin, .MemFinal],
    [.Alef, .Pe, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .He, .NunFinal]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 58 ∧ verseTotal .Hebrew v0_27 = 3231 := ⟨rfl, rfl⟩

/-- Lamentations 2:7 (Pym 67, 3651). -/
def v0_28 : VerseOf .Hebrew := [
    [.Zayin, .Nun, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het, .Vav],
    [.Nun, .Alef, .Resh],
    [.Mem, .Qof, .Dalet, .Shin, .Vav],
    [.He, .Samekh, .Gimel, .Yod, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Vav, .Yod, .Bet],
    [.Het, .Vav, .Mem, .Tav],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .He],
    [.Qof, .Vav, .Lamed],
    [.Nun, .Tav, .Nun, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 67 ∧ verseTotal .Hebrew v0_28 = 3651 := ⟨rfl, rfl⟩

/-- Lamentations 2:8 (Pym 62, 3068). -/
def v0_29 : VerseOf .Hebrew := [
    [.Het, .Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Nun, .Tet, .He],
    [.Qof, .Vav],
    [.Lamed, .Alef],
    [.He, .Shin, .Yod, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Mem, .Bet, .Lamed, .Ayin],
    [.Vav, .Yod, .Alef, .Bet, .Lamed],
    [.Het, .Lamed],
    [.Vav, .Het, .Vav, .Mem, .He],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Mem, .Lamed, .Lamed, .Vav]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 62 ∧ verseTotal .Hebrew v0_29 = 3068 := ⟨rfl, rfl⟩

/-- Lamentations 2:9 (Pym 70, 3490). -/
def v0_30 : VerseOf .Hebrew := [
    [.Tet, .Bet, .Ayin, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Ayin, .Resh, .Yod, .He],
    [.Alef, .Bet, .Dalet],
    [.Vav, .Shin, .Bet, .Resh],
    [.Bet, .Resh, .Yod, .Het, .Yod, .He],
    [.Mem, .Lamed, .Kaf, .He],
    [.Vav, .Shin, .Resh, .Yod, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Tav, .Vav, .Resh, .He],
    [.Gimel, .MemFinal],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .He],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Mem, .Yod, .He, .Vav, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 70 ∧ verseTotal .Hebrew v0_30 = 3490 := ⟨rfl, rfl⟩

/-- Lamentations 2:10 (Pym 68, 5720). -/
def v0_31 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Dalet, .Mem, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Ayin, .Lamed, .Vav],
    [.Ayin, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Het, .Gimel, .Resh, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.He, .Vav, .Resh, .Yod, .Dalet, .Vav],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Alef, .Shin, .NunFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 68 ∧ verseTotal .Hebrew v0_31 = 5720 := ⟨rfl, rfl⟩

/-- Lamentations 2:11 (Pym 67, 4665). -/
def v0_32 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .Vav],
    [.Bet, .Dalet, .Mem, .Ayin, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Het, .Mem, .Resh, .Mem, .Resh, .Vav],
    [.Mem, .Ayin, .Yod],
    [.Nun, .Shin, .Pe, .KafFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Bet, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Resh],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Ayin, .Tet, .PeFinal],
    [.Ayin, .Vav, .Lamed, .Lamed],
    [.Vav, .Yod, .Vav, .Nun, .Qof],
    [.Bet, .Resh, .Het, .Bet, .Vav, .Tav],
    [.Qof, .Resh, .Yod, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 67 ∧ verseTotal .Hebrew v0_32 = 4665 := ⟨rfl, rfl⟩

/-- Lamentations 2:12 (Pym 59, 4416). -/
def v0_33 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Tav, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .He],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Bet, .He, .Tav, .Ayin, .Tet, .Pe, .MemFinal],
    [.Kaf, .Het, .Lamed, .Lamed],
    [.Bet, .Resh, .Het, .Bet, .Vav, .Tav],
    [.Ayin, .Yod, .Resh],
    [.Bet, .He, .Shin, .Tav, .Pe, .KafFinal],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Alef, .Lamed],
    [.Het, .Yod, .Qof],
    [.Alef, .Mem, .Tav, .MemFinal]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 59 ∧ verseTotal .Hebrew v0_33 = 4416 := ⟨rfl, rfl⟩

/-- Lamentations 2:13 (Pym 70, 4272). -/
def v0_34 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .Ayin, .Yod, .Dalet, .KafFinal],
    [.Mem, .He],
    [.Alef, .Dalet, .Mem, .He],
    [.Lamed, .KafFinal],
    [.He, .Bet, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .He],
    [.Alef, .Shin, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Nun, .Het, .Mem, .KafFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Yod, .MemFinal],
    [.Shin, .Bet, .Resh, .KafFinal],
    [.Mem, .Yod],
    [.Yod, .Resh, .Pe, .Alef],
    [.Lamed, .KafFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 70 ∧ verseTotal .Hebrew v0_34 = 4272 := ⟨rfl, rfl⟩

/-- Lamentations 2:14 (Pym 62, 3643). -/
def v0_35 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Yod, .Alef, .Yod, .KafFinal],
    [.Het, .Zayin, .Vav],
    [.Lamed, .KafFinal],
    [.Shin, .Vav, .Alef],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Gimel, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Shin, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Yod, .Het, .Zayin, .Vav],
    [.Lamed, .KafFinal],
    [.Mem, .Shin, .Alef, .Vav, .Tav],
    [.Shin, .Vav, .Alef],
    [.Vav, .Mem, .Dalet, .Vav, .Het, .Yod, .MemFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 62 ∧ verseTotal .Hebrew v0_35 = 3643 := ⟨rfl, rfl⟩

/-- Lamentations 2:15 (Pym 77, 6326). -/
def v0_36 : VerseOf .Hebrew := [
    [.Samekh, .Pe, .Qof, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Pe, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Resh, .Qof, .Vav],
    [.Vav, .Yod, .Nun, .Ayin, .Vav],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Shin, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed, .Yod, .Lamed, .Tav],
    [.Yod, .Pe, .Yod],
    [.Mem, .Shin, .Vav, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 77 ∧ verseTotal .Hebrew v0_36 = 6326 := ⟨rfl, rfl⟩

/-- Lamentations 2:16 (Pym 65, 3256). -/
def v0_37 : VerseOf .Hebrew := [
    [.Pe, .Tsadi, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Pe, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .KafFinal],
    [.Shin, .Resh, .Qof, .Vav],
    [.Vav, .Yod, .Het, .Resh, .Qof, .Vav],
    [.Shin, .NunFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.Bet, .Lamed, .Ayin, .Nun, .Vav],
    [.Alef, .KafFinal],
    [.Zayin, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Shin, .Qof, .Vav, .Yod, .Nun, .He, .Vav],
    [.Mem, .Tsadi, .Alef, .Nun, .Vav],
    [.Resh, .Alef, .Yod, .Nun, .Vav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 65 ∧ verseTotal .Hebrew v0_37 = 3256 := ⟨rfl, rfl⟩

/-- Lamentations 2:17 (Pym 67, 4462). -/
def v0_38 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Mem, .MemFinal],
    [.Bet, .Tsadi, .Ayin],
    [.Alef, .Mem, .Resh, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Yod, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.He, .Resh, .Samekh],
    [.Vav, .Lamed, .Alef],
    [.Het, .Mem, .Lamed],
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Vav, .Yod, .Bet],
    [.He, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .NunFinal],
    [.Tsadi, .Resh, .Yod, .KafFinal]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 67 ∧ verseTotal .Hebrew v0_38 = 4462 := ⟨rfl, rfl⟩

/-- Lamentations 2:18 (Pym 68, 4536). -/
def v0_39 : VerseOf .Hebrew := [
    [.Tsadi, .Ayin, .Qof],
    [.Lamed, .Bet, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Het, .Vav, .Mem, .Tav],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Vav, .Resh, .Yod, .Dalet, .Yod],
    [.Kaf, .Nun, .Het, .Lamed],
    [.Dalet, .Mem, .Ayin, .He],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Nun, .Yod],
    [.Pe, .Vav, .Gimel, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Dalet, .MemFinal],
    [.Bet, .Tav],
    [.Ayin, .Yod, .Nun, .KafFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 68 ∧ verseTotal .Hebrew v0_39 = 4536 := ⟨rfl, rfl⟩

/-- Lamentations 2:19 (Pym 86, 5562). -/
def v0_40 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .Yod],
    [.Resh, .Nun, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Alef, .Shin, .Mem, .Resh, .Vav, .Tav],
    [.Shin, .Pe, .Kaf, .Yod],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Nun, .Kaf, .Het],
    [.Pe, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Alef, .Yod],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Pe, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Ayin, .Vav, .Lamed, .Lamed, .Yod, .KafFinal],
    [.He, .Ayin, .Tet, .Vav, .Pe, .Yod, .MemFinal],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Bet, .Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Tsadi, .Vav, .Tav]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 86 ∧ verseTotal .Hebrew v0_40 = 5562 := ⟨rfl, rfl⟩

/-- Lamentations 2:20 (Pym 71, 3388). -/
def v0_41 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Bet, .Yod, .Tet, .He],
    [.Lamed, .Mem, .Yod],
    [.Ayin, .Vav, .Lamed, .Lamed, .Tav],
    [.Kaf, .He],
    [.Alef, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Lamed, .Yod],
    [.Tet, .Pe, .Het, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .He, .Resh, .Gimel],
    [.Bet, .Mem, .Qof, .Dalet, .Shin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .He, .NunFinal],
    [.Vav, .Nun, .Bet, .Yod, .Alef]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 71 ∧ verseTotal .Hebrew v0_41 = 3388 := ⟨rfl, rfl⟩

/-- Lamentations 2:21 (Pym 61, 4795). -/
def v0_42 : VerseOf .Hebrew := [
    [.Shin, .Kaf, .Bet, .Vav],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Nun, .Ayin, .Resh],
    [.Vav, .Zayin, .Qof, .NunFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Tav, .Yod],
    [.Vav, .Bet, .Het, .Vav, .Resh, .Yod],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.He, .Resh, .Gimel, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Pe, .KafFinal],
    [.Tet, .Bet, .Het, .Tav],
    [.Lamed, .Alef],
    [.Het, .Mem, .Lamed, .Tav]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 61 ∧ verseTotal .Hebrew v0_42 = 4795 := ⟨rfl, rfl⟩

/-- Lamentations 2:22 (Pym 68, 3890). -/
def v0_43 : VerseOf .Hebrew := [
    [.Tav, .Qof, .Resh, .Alef],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Mem, .Gimel, .Vav, .Resh, .Yod],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Lamed, .Yod, .Tet],
    [.Vav, .Shin, .Resh, .Yod, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Tet, .Pe, .Het, .Tav, .Yod],
    [.Vav, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Yod, .Bet, .Yod],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 68 ∧ verseTotal .Hebrew v0_43 = 3890 := ⟨rfl, rfl⟩

/-- Lamentations 3:1 (Pym 22, 1598). -/
def v0_44 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.He, .Gimel, .Bet, .Resh],
    [.Resh, .Alef, .He],
    [.Ayin, .Nun, .Yod],
    [.Bet, .Shin, .Bet, .Tet],
    [.Ayin, .Bet, .Resh, .Tav, .Vav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 22 ∧ verseTotal .Hebrew v0_44 = 1598 := ⟨rfl, rfl⟩

/-- Lamentations 3:2 (Pym 20, 1113). -/
def v0_45 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Tav, .Yod],
    [.Nun, .He, .Gimel],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Resh]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 20 ∧ verseTotal .Hebrew v0_45 = 1113 := ⟨rfl, rfl⟩

/-- Lamentations 3:3 (Pym 20, 591). -/
def v0_46 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Yod],
    [.Yod, .Shin, .Bet],
    [.Yod, .He, .Pe, .KafFinal],
    [.Yod, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 20 ∧ verseTotal .Hebrew v0_46 = 591 := ⟨rfl, rfl⟩

/-- Lamentations 3:4 (Pym 21, 1959). -/
def v0_47 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .He],
    [.Bet, .Shin, .Resh, .Yod],
    [.Vav, .Ayin, .Vav, .Resh, .Yod],
    [.Shin, .Bet, .Resh],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 21 ∧ verseTotal .Hebrew v0_47 = 1959 := ⟨rfl, rfl⟩

/-- Lamentations 3:5 (Pym 18, 1306). -/
def v0_48 : VerseOf .Hebrew := [
    [.Bet, .Nun, .He],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Yod, .Qof, .PeFinal],
    [.Resh, .Alef, .Shin],
    [.Vav, .Tav, .Lamed, .Alef, .He]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 18 ∧ verseTotal .Hebrew v0_48 = 1306 := ⟨rfl, rfl⟩

/-- Lamentations 3:6 (Pym 22, 1419). -/
def v0_49 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Het, .Shin, .Kaf, .Yod, .MemFinal],
    [.He, .Vav, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Kaf, .Mem, .Tav, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 22 ∧ verseTotal .Hebrew v0_49 = 1419 := ⟨rfl, rfl⟩

/-- Lamentations 3:7 (Pym 23, 1231). -/
def v0_50 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Resh],
    [.Bet, .Ayin, .Dalet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tsadi, .Alef],
    [.He, .Kaf, .Bet, .Yod, .Dalet],
    [.Nun, .Het, .Shin, .Tav, .Yod]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 23 ∧ verseTotal .Hebrew v0_50 = 1231 := ⟨rfl, rfl⟩

/-- Lamentations 3:8 (Pym 21, 2294). -/
def v0_51 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Zayin, .Ayin, .Qof],
    [.Vav, .Alef, .Shin, .Vav, .Ayin],
    [.Shin, .Tav, .MemFinal],
    [.Tav, .Pe, .Lamed, .Tav, .Yod]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 21 ∧ verseTotal .Hebrew v0_51 = 2294 := ⟨rfl, rfl⟩

/-- Lamentations 3:9 (Pym 21, 1816). -/
def v0_52 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Resh],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Bet, .Gimel, .Zayin, .Yod, .Tav],
    [.Nun, .Tav, .Yod, .Bet, .Tav, .Yod],
    [.Ayin, .Vav, .He]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 21 ∧ verseTotal .Hebrew v0_52 = 1816 := ⟨rfl, rfl⟩

/-- Lamentations 3:10 (Pym 21, 1229). -/
def v0_53 : VerseOf .Hebrew := [
    [.Dalet, .Bet],
    [.Alef, .Resh, .Bet],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod],
    [.Alef, .Resh, .Yod, .He],
    [.Bet, .Mem, .Samekh, .Tav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 21 ∧ verseTotal .Hebrew v0_53 = 1229 := ⟨rfl, rfl⟩

/-- Lamentations 3:11 (Pym 22, 1944). -/
def v0_54 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Samekh, .Vav, .Resh, .Resh],
    [.Vav, .Yod, .Pe, .Shin, .Het, .Nun, .Yod],
    [.Shin, .Mem, .Nun, .Yod],
    [.Shin, .Mem, .MemFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 22 ∧ verseTotal .Hebrew v0_54 = 1944 := ⟨rfl, rfl⟩

/-- Lamentations 3:12 (Pym 22, 1606). -/
def v0_55 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Qof, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Tsadi, .Yod, .Bet, .Nun, .Yod],
    [.Kaf, .Mem, .Tet, .Resh, .Alef],
    [.Lamed, .Het, .TsadiFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 22 ∧ verseTotal .Hebrew v0_55 = 1606 := ⟨rfl, rfl⟩

/-- Lamentations 3:13 (Pym 19, 1345). -/
def v0_56 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Alef],
    [.Bet, .Kaf, .Lamed, .Yod, .Vav, .Tav, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Pe, .Tav, .Vav]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 19 ∧ verseTotal .Hebrew v0_56 = 1345 := ⟨rfl, rfl⟩

/-- Lamentations 3:14 (Pym 26, 1707). -/
def v0_57 : VerseOf .Hebrew := [
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Shin, .Het, .Qof],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Nun, .Gimel, .Yod, .Nun, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 26 ∧ verseTotal .Hebrew v0_57 = 1707 := ⟨rfl, rfl⟩

/-- Lamentations 3:15 (Pym 23, 1371). -/
def v0_58 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet, .Yod, .Ayin, .Nun, .Yod],
    [.Bet, .Mem, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Vav, .Nun, .Yod],
    [.Lamed, .Ayin, .Nun, .He]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 23 ∧ verseTotal .Hebrew v0_58 = 1371 := ⟨rfl, rfl⟩

/-- Lamentations 3:16 (Pym 23, 1587). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Resh, .Samekh],
    [.Bet, .Het, .Tsadi, .TsadiFinal],
    [.Shin, .Nun, .Yod],
    [.He, .Kaf, .Pe, .Yod, .Shin, .Nun, .Yod],
    [.Bet, .Alef, .Pe, .Resh]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 23 ∧ verseTotal .Hebrew v0_59 = 1587 := ⟨rfl, rfl⟩

/-- Lamentations 3:17 (Pym 23, 2119). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Zayin, .Nun, .Het],
    [.Mem, .Shin, .Lamed, .Vav, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Nun, .Shin, .Yod, .Tav, .Yod],
    [.Tet, .Vav, .Bet, .He]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 23 ∧ verseTotal .Hebrew v0_60 = 2119 := ⟨rfl, rfl⟩

/-- Lamentations 3:18 (Pym 23, 1338). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Dalet],
    [.Nun, .Tsadi, .Het, .Yod],
    [.Vav, .Tav, .Vav, .Het, .Lamed, .Tav, .Yod],
    [.Mem, .Yod, .He, .Vav, .He]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 23 ∧ verseTotal .Hebrew v0_61 = 1338 := ⟨rfl, rfl⟩

/-- Lamentations 3:19 (Pym 21, 1295). -/
def v0_62 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Vav, .Mem, .Resh, .Vav, .Dalet, .Yod],
    [.Lamed, .Ayin, .Nun, .He],
    [.Vav, .Resh, .Alef, .Shin]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 21 ∧ verseTotal .Hebrew v0_62 = 1295 := ⟨rfl, rfl⟩

/-- Lamentations 3:20 (Pym 21, 2140). -/
def v0_63 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Tav, .Zayin, .Kaf, .Vav, .Resh],
    [.Vav, .Tav, .Shin, .Yod, .Het],
    [.Ayin, .Lamed, .Yod],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 21 ∧ verseTotal .Hebrew v0_63 = 2140 := ⟨rfl, rfl⟩

/-- Lamentations 3:21 (Pym 21, 1019). -/
def v0_64 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Yod, .Bet],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Vav, .Het, .Yod, .Lamed]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 21 ∧ verseTotal .Hebrew v0_64 = 1019 := ⟨rfl, rfl⟩

/-- Lamentations 3:22 (Pym 28, 1046). -/
def v0_65 : VerseOf .Hebrew := [
    [.Het, .Samekh, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .Lamed, .Vav],
    [.Resh, .Het, .Mem, .Yod, .Vav]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 28 ∧ verseTotal .Hebrew v0_65 = 1046 := ⟨rfl, rfl⟩

/-- Lamentations 3:23 (Pym 20, 1468). -/
def v0_66 : VerseOf .Hebrew := [
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Resh, .Yod, .MemFinal],
    [.Resh, .Bet, .He],
    [.Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 20 ∧ verseTotal .Hebrew v0_66 = 1468 := ⟨rfl, rfl⟩

/-- Lamentations 3:24 (Pym 27, 1121). -/
def v0_67 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Qof, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Vav, .Het, .Yod, .Lamed],
    [.Lamed, .Vav]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 27 ∧ verseTotal .Hebrew v0_67 = 1121 := ⟨rfl, rfl⟩

/-- Lamentations 3:25 (Pym 21, 1605). -/
def v0_68 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Qof, .Vav, .Vav],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Tav, .Dalet, .Resh, .Shin, .Nun, .Vav]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 21 ∧ verseTotal .Hebrew v0_68 = 1605 := ⟨rfl, rfl⟩

/-- Lamentations 3:26 (Pym 23, 1409). -/
def v0_69 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Vav, .Yod, .Het, .Yod, .Lamed],
    [.Vav, .Dalet, .Vav, .Mem, .MemFinal],
    [.Lamed, .Tav, .Shin, .Vav, .Ayin, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 23 ∧ verseTotal .Hebrew v0_69 = 1409 := ⟨rfl, rfl⟩

/-- Lamentations 3:27 (Pym 21, 1037). -/
def v0_70 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Lamed, .Gimel, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Alef],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Ayin, .Vav, .Resh, .Yod, .Vav]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 21 ∧ verseTotal .Hebrew v0_70 = 1037 := ⟨rfl, rfl⟩

/-- Lamentations 3:28 (Pym 19, 617). -/
def v0_71 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet],
    [.Bet, .Dalet, .Dalet],
    [.Vav, .Yod, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Tet, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 19 ∧ verseTotal .Hebrew v0_71 = 617 := ⟨rfl, rfl⟩

/-- Lamentations 3:29 (Pym 21, 1781). -/
def v0_72 : VerseOf .Hebrew := [
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Ayin, .Pe, .Resh],
    [.Pe, .Yod, .He, .Vav],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Shin],
    [.Tav, .Qof, .Vav, .He]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 21 ∧ verseTotal .Hebrew v0_72 = 1781 := ⟨rfl, rfl⟩

/-- Lamentations 3:30 (Pym 20, 1286). -/
def v0_73 : VerseOf .Hebrew := [
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Mem, .Kaf, .He, .Vav],
    [.Lamed, .Het, .Yod],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Bet, .Het, .Resh, .Pe, .He]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 20 ∧ verseTotal .Hebrew v0_73 = 1286 := ⟨rfl, rfl⟩

/-- Lamentations 3:31 (Pym 17, 377). -/
def v0_74 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Zayin, .Nun, .Het],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 17 ∧ verseTotal .Hebrew v0_74 = 377 := ⟨rfl, rfl⟩

/-- Lamentations 3:32 (Pym 19, 644). -/
def v0_75 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Vav, .Gimel, .He],
    [.Vav, .Resh, .Het, .MemFinal],
    [.Kaf, .Resh, .Bet],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 19 ∧ verseTotal .Hebrew v0_75 = 644 := ⟨rfl, rfl⟩

/-- Lamentations 3:33 (Pym 21, 661). -/
def v0_76 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Bet, .Vav],
    [.Vav, .Yod, .Gimel, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 21 ∧ verseTotal .Hebrew v0_76 = 661 := ⟨rfl, rfl⟩

/-- Lamentations 3:34 (Pym 22, 1734). -/
def v0_77 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Kaf, .Alef],
    [.Tav, .Het, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Samekh, .Yod, .Resh, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 22 ∧ verseTotal .Hebrew v0_77 = 1734 := ⟨rfl, rfl⟩

/-- Lamentations 3:35 (Pym 23, 1447). -/
def v0_78 : VerseOf .Hebrew := [
    [.Lamed, .He, .Tet, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Gimel, .Bet, .Resh],
    [.Nun, .Gimel, .Dalet],
    [.Pe, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 23 ∧ verseTotal .Hebrew v0_78 = 1447 := ⟨rfl, rfl⟩

/-- Lamentations 3:36 (Pym 21, 1073). -/
def v0_79 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Resh, .Alef, .He]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 21 ∧ verseTotal .Hebrew v0_79 = 1073 := ⟨rfl, rfl⟩

/-- Lamentations 3:37 (Pym 20, 921). -/
def v0_80 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .He],
    [.Alef, .Mem, .Resh],
    [.Vav, .Tav, .He, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Tsadi, .Vav, .He]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 20 ∧ verseTotal .Hebrew v0_80 = 921 := ⟨rfl, rfl⟩

/-- Lamentations 3:38 (Pym 23, 1527). -/
def v0_81 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.He, .Resh, .Ayin, .Vav, .Tav],
    [.Vav, .He, .Tet, .Vav, .Bet]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 23 ∧ verseTotal .Hebrew v0_81 = 1527 := ⟨rfl, rfl⟩

/-- Lamentations 3:39 (Pym 22, 954). -/
def v0_82 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Tav, .Alef, .Vav, .Nun, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Vav]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 22 ∧ verseTotal .Hebrew v0_82 = 954 := ⟨rfl, rfl⟩

/-- Lamentations 3:40 (Pym 29, 1571). -/
def v0_83 : VerseOf .Hebrew := [
    [.Nun, .Het, .Pe, .Shin, .He],
    [.Dalet, .Resh, .Kaf, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Het, .Qof, .Resh, .He],
    [.Vav, .Nun, .Shin, .Vav, .Bet, .He],
    [.Ayin, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 29 ∧ verseTotal .Hebrew v0_83 = 1571 := ⟨rfl, rfl⟩

/-- Lamentations 3:41 (Pym 23, 1076). -/
def v0_84 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Alef],
    [.Lamed, .Bet, .Bet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Pe, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 23 ∧ verseTotal .Hebrew v0_84 = 1076 := ⟨rfl, rfl⟩

/-- Lamentations 3:42 (Pym 24, 1867). -/
def v0_85 : VerseOf .Hebrew := [
    [.Nun, .Het, .Nun, .Vav],
    [.Pe, .Shin, .Ayin, .Nun, .Vav],
    [.Vav, .Mem, .Resh, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Samekh, .Lamed, .Het, .Tav]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 24 ∧ verseTotal .Hebrew v0_85 = 1867 := ⟨rfl, rfl⟩

/-- Lamentations 3:43 (Pym 24, 2431). -/
def v0_86 : VerseOf .Hebrew := [
    [.Samekh, .Kaf, .Tav, .He],
    [.Bet, .Alef, .PeFinal],
    [.Vav, .Tav, .Resh, .Dalet, .Pe, .Nun, .Vav],
    [.He, .Resh, .Gimel, .Tav],
    [.Lamed, .Alef],
    [.Het, .Mem, .Lamed, .Tav]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 24 ∧ verseTotal .Hebrew v0_86 = 2431 := ⟨rfl, rfl⟩

/-- Lamentations 3:44 (Pym 20, 1546). -/
def v0_87 : VerseOf .Hebrew := [
    [.Samekh, .Kaf, .Vav, .Tav, .He],
    [.Bet, .Ayin, .Nun, .NunFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Ayin, .Bet, .Vav, .Resh],
    [.Tav, .Pe, .Lamed, .He]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 20 ∧ verseTotal .Hebrew v0_87 = 1546 := ⟨rfl, rfl⟩

/-- Lamentations 3:45 (Pym 23, 1466). -/
def v0_88 : VerseOf .Hebrew := [
    [.Samekh, .Het, .Yod],
    [.Vav, .Mem, .Alef, .Vav, .Samekh],
    [.Tav, .Shin, .Yod, .Mem, .Nun, .Vav],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 23 ∧ verseTotal .Hebrew v0_88 = 1466 := ⟨rfl, rfl⟩

/-- Lamentations 3:46 (Pym 20, 606). -/
def v0_89 : VerseOf .Hebrew := [
    [.Pe, .Tsadi, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Pe, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Nun, .Vav]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 20 ∧ verseTotal .Hebrew v0_89 = 606 := ⟨rfl, rfl⟩

/-- Lamentations 3:47 (Pym 22, 1911). -/
def v0_90 : VerseOf .Hebrew := [
    [.Pe, .Het, .Dalet],
    [.Vav, .Pe, .Het, .Tav],
    [.He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.He, .Shin, .Alef, .Tav],
    [.Vav, .He, .Shin, .Bet, .Resh]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 22 ∧ verseTotal .Hebrew v0_90 = 1911 := ⟨rfl, rfl⟩

/-- Lamentations 3:48 (Pym 24, 2081). -/
def v0_91 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Gimel, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Resh, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Resh],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 24 ∧ verseTotal .Hebrew v0_91 = 2081 := ⟨rfl, rfl⟩

/-- Lamentations 3:49 (Pym 24, 1479). -/
def v0_92 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Nun, .Gimel, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Dalet, .Mem, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.He, .Pe, .Gimel, .Vav, .Tav]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 24 ∧ verseTotal .Hebrew v0_92 = 1479 := ⟨rfl, rfl⟩

/-- Lamentations 3:50 (Pym 20, 1247). -/
def v0_93 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Yod, .Shin, .Qof, .Yod, .PeFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 20 ∧ verseTotal .Hebrew v0_93 = 1247 := ⟨rfl, rfl⟩

/-- Lamentations 3:51 (Pym 25, 1589). -/
def v0_94 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Vav, .Lamed, .Lamed, .He],
    [.Lamed, .Nun, .Pe, .Shin, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Nun, .Vav, .Tav],
    [.Ayin, .Yod, .Resh, .Yod]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 25 ∧ verseTotal .Hebrew v0_94 = 1589 := ⟨rfl, rfl⟩

/-- Lamentations 3:52 (Pym 20, 777). -/
def v0_95 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .Dalet],
    [.Tsadi, .Dalet, .Vav, .Nun, .Yod],
    [.Kaf, .Tsadi, .Pe, .Vav, .Resh],
    [.Alef, .Yod, .Bet, .Yod],
    [.Het, .Nun, .MemFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 20 ∧ verseTotal .Hebrew v0_95 = 777 := ⟨rfl, rfl⟩

/-- Lamentations 3:53 (Pym 20, 865). -/
def v0_96 : VerseOf .Hebrew := [
    [.Tsadi, .Mem, .Tav, .Vav],
    [.Bet, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Yod],
    [.Vav, .Yod, .Dalet, .Vav],
    [.Alef, .Bet, .NunFinal],
    [.Bet, .Yod]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 20 ∧ verseTotal .Hebrew v0_96 = 865 := ⟨rfl, rfl⟩

/-- Lamentations 3:54 (Pym 23, 2198). -/
def v0_97 : VerseOf .Hebrew := [
    [.Tsadi, .Pe, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Nun, .Gimel, .Zayin, .Resh, .Tav, .Yod]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 23 ∧ verseTotal .Hebrew v0_97 = 2198 := ⟨rfl, rfl⟩

/-- Lamentations 3:55 (Pym 22, 2569). -/
def v0_98 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Shin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Vav, .Resh],
    [.Tav, .Het, .Tav, .Yod, .Vav, .Tav]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 22 ∧ verseTotal .Hebrew v0_98 = 2569 := ⟨rfl, rfl⟩

/-- Lamentations 3:56 (Pym 30, 3075). -/
def v0_99 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed, .Yod],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Lamed, .MemFinal],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Lamed, .Resh, .Vav, .Het, .Tav, .Yod],
    [.Lamed, .Shin, .Vav, .Ayin, .Tav, .Yod]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 30 ∧ verseTotal .Hebrew v0_99 = 3075 := ⟨rfl, rfl⟩

/-- Lamentations 3:57 (Pym 23, 2365). -/
def v0_100 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Qof, .Resh, .Alef, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 23 ∧ verseTotal .Hebrew v0_100 = 2365 := ⟨rfl, rfl⟩

/-- Lamentations 3:58 (Pym 22, 1791). -/
def v0_101 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Resh, .Yod, .Bet, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Gimel, .Alef, .Lamed, .Tav],
    [.Het, .Yod, .Yod]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 22 ∧ verseTotal .Hebrew v0_101 = 1791 := ⟨rfl, rfl⟩

/-- Lamentations 3:59 (Pym 23, 2361). -/
def v0_102 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Tav, .Tav, .Yod],
    [.Shin, .Pe, .Tet, .He],
    [.Mem, .Shin, .Pe, .Tet, .Yod]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 23 ∧ verseTotal .Hebrew v0_102 = 2361 := ⟨rfl, rfl⟩

/-- Lamentations 3:60 (Pym 22, 2176). -/
def v0_103 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .He],
    [.Kaf, .Lamed],
    [.Nun, .Qof, .Mem, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Shin, .Bet, .Tav, .MemFinal],
    [.Lamed, .Yod]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 22 ∧ verseTotal .Hebrew v0_103 = 2176 := ⟨rfl, rfl⟩

/-- Lamentations 3:61 (Pym 24, 2514). -/
def v0_104 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Tav],
    [.Het, .Resh, .Pe, .Tav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Shin, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 24 ∧ verseTotal .Hebrew v0_104 = 2514 := ⟨rfl, rfl⟩

/-- Lamentations 3:62 (Pym 23, 1281). -/
def v0_105 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tav, .Yod],
    [.Qof, .Mem, .Yod],
    [.Vav, .He, .Gimel, .Yod, .Vav, .Nun, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 23 ∧ verseTotal .Hebrew v0_105 = 1281 := ⟨rfl, rfl⟩

/-- Lamentations 3:63 (Pym 25, 2023). -/
def v0_106 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Tav, .MemFinal],
    [.Vav, .Qof, .Yod, .Mem, .Tav, .MemFinal],
    [.He, .Bet, .Yod, .Tet, .He],
    [.Alef, .Nun, .Yod],
    [.Mem, .Nun, .Gimel, .Yod, .Nun, .Tav, .MemFinal]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 25 ∧ verseTotal .Hebrew v0_106 = 2023 := ⟨rfl, rfl⟩

/-- Lamentations 3:64 (Pym 25, 1396). -/
def v0_107 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Yod, .Bet],
    [.Lamed, .He, .MemFinal],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .He, .MemFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 25 ∧ verseTotal .Hebrew v0_107 = 1396 := ⟨rfl, rfl⟩

/-- Lamentations 3:65 (Pym 20, 2376). -/
def v0_108 : VerseOf .Hebrew := [
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Gimel, .Nun, .Tav],
    [.Lamed, .Bet],
    [.Tav, .Alef, .Lamed, .Tav, .KafFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 20 ∧ verseTotal .Hebrew v0_108 = 2376 := ⟨rfl, rfl⟩

/-- Lamentations 3:66 (Pym 25, 2791). -/
def v0_109 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Dalet, .PeFinal],
    [.Bet, .Alef, .PeFinal],
    [.Vav, .Tav, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Shin, .Mem, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 25 ∧ verseTotal .Hebrew v0_109 = 2791 := ⟨rfl, rfl⟩

/-- Lamentations 4:1 (Pym 48, 3809). -/
def v0_110 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Kaf, .He],
    [.Yod, .Vav, .Ayin, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Yod, .Shin, .Nun, .Alef],
    [.He, .Kaf, .Tav, .MemFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Tav, .Shin, .Tav, .Pe, .Kaf, .Nun, .He],
    [.Alef, .Bet, .Nun, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Tsadi, .Vav, .Tav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 48 ∧ verseTotal .Hebrew v0_110 = 3809 := ⟨rfl, rfl⟩

/-- Lamentations 4:2 (Pym 51, 2635). -/
def v0_111 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Yod, .Qof, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Samekh, .Lamed, .Alef, .Yod, .MemFinal],
    [.Bet, .Pe, .Zayin],
    [.Alef, .Yod, .Kaf, .He],
    [.Nun, .Het, .Shin, .Bet, .Vav],
    [.Lamed, .Nun, .Bet, .Lamed, .Yod],
    [.Het, .Resh, .Shin],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Yod, .Vav, .Tsadi, .Resh]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 51 ∧ verseTotal .Hebrew v0_111 = 2635 := ⟨rfl, rfl⟩

/-- Lamentations 4:3 (Pym 45, 2674). -/
def v0_112 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Tav, .Nun, .Yod, .NunFinal],
    [.Het, .Lamed, .Tsadi, .Vav],
    [.Shin, .Dalet],
    [.He, .Yod, .Nun, .Yod, .Qof, .Vav],
    [.Gimel, .Vav, .Resh, .Yod, .He, .NunFinal],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Alef, .Kaf, .Zayin, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .Nun, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 45 ∧ verseTotal .Hebrew v0_112 = 2674 := ⟨rfl, rfl⟩

/-- Lamentations 4:4 (Pym 42, 2173). -/
def v0_113 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Qof],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Yod, .Vav, .Nun, .Qof],
    [.Alef, .Lamed],
    [.Het, .Kaf, .Vav],
    [.Bet, .Tsadi, .Mem, .Alef],
    [.Ayin, .Vav, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Shin, .Alef, .Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Pe, .Resh, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 42 ∧ verseTotal .Hebrew v0_113 = 2173 := ⟨rfl, rfl⟩

/-- Lamentations 4:5 (Pym 46, 3323). -/
def v0_114 : VerseOf .Hebrew := [
    [.He, .Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .Dalet, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Mem, .Vav],
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav],
    [.He, .Alef, .Mem, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Tav, .Vav, .Lamed, .Ayin],
    [.Het, .Bet, .Qof, .Vav],
    [.Alef, .Shin, .Pe, .Tav, .Vav, .Tav]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 46 ∧ verseTotal .Hebrew v0_114 = 3323 := ⟨rfl, rfl⟩

/-- Lamentations 4:6 (Pym 45, 1875). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Vav, .NunFinal],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Het, .Tet, .Alef, .Tav],
    [.Samekh, .Dalet, .MemFinal],
    [.He, .He, .Pe, .Vav, .Kaf, .He],
    [.Kaf, .Mem, .Vav],
    [.Resh, .Gimel, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Het, .Lamed, .Vav],
    [.Bet, .He],
    [.Yod, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 45 ∧ verseTotal .Hebrew v0_115 = 1875 := ⟨rfl, rfl⟩

/-- Lamentations 4:7 (Pym 43, 2403). -/
def v0_116 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Vav],
    [.Nun, .Zayin, .Yod, .Resh, .Yod, .He],
    [.Mem, .Shin, .Lamed, .Gimel],
    [.Tsadi, .Het, .Vav],
    [.Mem, .Het, .Lamed, .Bet],
    [.Alef, .Dalet, .Mem, .Vav],
    [.Ayin, .Tsadi, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .Nun, .Yod, .MemFinal],
    [.Samekh, .Pe, .Yod, .Resh],
    [.Gimel, .Zayin, .Resh, .Tav, .MemFinal]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 43 ∧ verseTotal .Hebrew v0_116 = 2403 := ⟨rfl, rfl⟩

/-- Lamentations 4:8 (Pym 46, 3684). -/
def v0_117 : VerseOf .Hebrew := [
    [.Het, .Shin, .KafFinal],
    [.Mem, .Shin, .Het, .Vav, .Resh],
    [.Tav, .Alef, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Resh, .Vav],
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Tsadi, .Pe, .Dalet],
    [.Ayin, .Vav, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Tsadi, .Mem, .MemFinal],
    [.Yod, .Bet, .Shin],
    [.He, .Yod, .He],
    [.Kaf, .Ayin, .TsadiFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 46 ∧ verseTotal .Hebrew v0_117 = 3684 := ⟨rfl, rfl⟩

/-- Lamentations 4:9 (Pym 46, 2748). -/
def v0_118 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Mem, .Het, .Lamed, .Lamed, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Shin, .He, .MemFinal],
    [.Yod, .Zayin, .Vav, .Bet, .Vav],
    [.Mem, .Dalet, .Qof, .Resh, .Yod, .MemFinal],
    [.Mem, .Tav, .Nun, .Vav, .Bet, .Tav],
    [.Shin, .Dalet, .Yod]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 46 ∧ verseTotal .Hebrew v0_118 = 2748 := ⟨rfl, rfl⟩

/-- Lamentations 4:10 (Pym 44, 3346). -/
def v0_119 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Het, .Mem, .Nun, .Yod, .Vav, .Tav],
    [.Bet, .Shin, .Lamed, .Vav],
    [.Yod, .Lamed, .Dalet, .Yod, .He, .NunFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Bet, .Resh, .Vav, .Tav],
    [.Lamed, .Mem, .Vav],
    [.Bet, .Shin, .Bet, .Resh],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 44 ∧ verseTotal .Hebrew v0_119 = 3346 := ⟨rfl, rfl⟩

/-- Lamentations 4:11 (Pym 46, 3604). -/
def v0_120 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Het, .Mem, .Tav, .Vav],
    [.Shin, .Pe, .KafFinal],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.Vav, .Yod, .Tsadi, .Tav],
    [.Alef, .Shin],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Yod, .Samekh, .Vav, .Dalet, .Tav, .Yod, .He]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 46 ∧ verseTotal .Hebrew v0_120 = 3604 := ⟨rfl, rfl⟩

/-- Lamentations 4:12 (Pym 48, 2870). -/
def v0_121 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Tav, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Alef],
    [.Tsadi, .Resh],
    [.Vav, .Alef, .Vav, .Yod, .Bet],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 48 ∧ verseTotal .Hebrew v0_121 = 2870 := ⟨rfl, rfl⟩

/-- Lamentations 4:13 (Pym 40, 2220). -/
def v0_122 : VerseOf .Hebrew := [
    [.Mem, .Het, .Tet, .Alef, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .He],
    [.Ayin, .Vav, .Nun, .Vav, .Tav],
    [.Kaf, .He, .Nun, .Yod, .He],
    [.He, .Shin, .Pe, .Kaf, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Dalet, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 40 ∧ verseTotal .Hebrew v0_122 = 2220 := ⟨rfl, rfl⟩

/-- Lamentations 4:14 (Pym 41, 1683). -/
def v0_123 : VerseOf .Hebrew := [
    [.Nun, .Ayin, .Vav],
    [.Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Nun, .Gimel, .Alef, .Lamed, .Vav],
    [.Bet, .Dalet, .MemFinal],
    [.Bet, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Yod, .Gimel, .Ayin, .Vav],
    [.Bet, .Lamed, .Bet, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 41 ∧ verseTotal .Hebrew v0_123 = 1683 := ⟨rfl, rfl⟩

/-- Lamentations 4:15 (Pym 59, 2854). -/
def v0_124 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Resh, .Vav],
    [.Tet, .Mem, .Alef],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Mem, .Vav],
    [.Samekh, .Vav, .Resh, .Vav],
    [.Samekh, .Vav, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Tsadi, .Vav],
    [.Gimel, .MemFinal],
    [.Nun, .Ayin, .Vav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .Pe, .Vav],
    [.Lamed, .Gimel, .Vav, .Resh]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 59 ∧ verseTotal .Hebrew v0_124 = 2854 := ⟨rfl, rfl⟩

/-- Lamentations 4:16 (Pym 49, 1642). -/
def v0_125 : VerseOf .Hebrew := [
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Lamed, .Qof, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .He, .Bet, .Yod, .Tet, .MemFinal],
    [.Pe, .Nun, .Yod],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Vav],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Nun, .Nun, .Vav]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 49 ∧ verseTotal .Hebrew v0_125 = 1642 := ⟨rfl, rfl⟩

/-- Lamentations 4:17 (Pym 52, 2998). -/
def v0_126 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet, .Yod, .Nun, .He],
    [.Tav, .Kaf, .Lamed, .Yod, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Zayin, .Resh, .Tav, .Nun, .Vav],
    [.He, .Bet, .Lamed],
    [.Bet, .Tsadi, .Pe, .Yod, .Tav, .Nun, .Vav],
    [.Tsadi, .Pe, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Shin, .Ayin]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 52 ∧ verseTotal .Hebrew v0_126 = 2998 := ⟨rfl, rfl⟩

/-- Lamentations 4:18 (Pym 47, 2538). -/
def v0_127 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Vav],
    [.Tsadi, .Ayin, .Dalet, .Yod, .Nun, .Vav],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Bet, .Resh, .Het, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Qof, .Resh, .Bet],
    [.Qof, .Tsadi, .Yod, .Nun, .Vav],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Qof, .Tsadi, .Yod, .Nun, .Vav]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 47 ∧ verseTotal .Hebrew v0_127 = 2538 := ⟨rfl, rfl⟩

/-- Lamentations 4:19 (Pym 46, 2634). -/
def v0_128 : VerseOf .Hebrew := [
    [.Qof, .Lamed, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Resh, .Dalet, .Pe, .Yod, .Nun, .Vav],
    [.Mem, .Nun, .Shin, .Resh, .Yod],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Dalet, .Lamed, .Qof, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Resh, .Bet, .Vav],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 46 ∧ verseTotal .Hebrew v0_128 = 2634 := ⟨rfl, rfl⟩

/-- Lamentations 4:20 (Pym 49, 3075). -/
def v0_129 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Het],
    [.Alef, .Pe, .Yod, .Nun, .Vav],
    [.Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Lamed, .Kaf, .Dalet],
    [.Bet, .Shin, .Het, .Yod, .Tav, .Vav, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Nun, .Vav],
    [.Bet, .Tsadi, .Lamed, .Vav],
    [.Nun, .Het, .Yod, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 49 ∧ verseTotal .Hebrew v0_129 = 3075 := ⟨rfl, rfl⟩

/-- Lamentations 4:21 (Pym 52, 5571). -/
def v0_130 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Shin, .Yod],
    [.Vav, .Shin, .Mem, .Het, .Yod],
    [.Bet, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Yod, .Vav, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Vav, .TsadiFinal],
    [.Gimel, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Kaf, .Vav, .Samekh],
    [.Tav, .Shin, .Kaf, .Resh, .Yod],
    [.Vav, .Tav, .Tav, .Ayin, .Resh, .Yod]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 52 ∧ verseTotal .Hebrew v0_130 = 5571 := ⟨rfl, rfl⟩

/-- Lamentations 4:22 (Pym 50, 3204). -/
def v0_131 : VerseOf .Hebrew := [
    [.Tav, .MemFinal],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .He, .Gimel, .Lamed, .Vav, .Tav, .KafFinal],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Bet, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Gimel, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .KafFinal]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 50 ∧ verseTotal .Hebrew v0_131 = 3204 := ⟨rfl, rfl⟩

/-- Lamentations 5:1 (Pym 31, 1787). -/
def v0_132 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .He],
    [.He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.He, .Bet, .Yod, .Tet],
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Het, .Resh, .Pe, .Tav, .Nun, .Vav]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 31 ∧ verseTotal .Hebrew v0_132 = 1787 := ⟨rfl, rfl⟩

/-- Lamentations 5:2 (Pym 27, 1809). -/
def v0_133 : VerseOf .Hebrew := [
    [.Nun, .Het, .Lamed, .Tav, .Nun, .Vav],
    [.Nun, .He, .Pe, .Kaf, .He],
    [.Lamed, .Zayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Nun, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 27 ∧ verseTotal .Hebrew v0_133 = 1809 := ⟨rfl, rfl⟩

/-- Lamentations 5:3 (Pym 29, 1705). -/
def v0_134 : VerseOf .Hebrew := [
    [.Yod, .Tav, .Vav, .Mem, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Bet],
    [.Alef, .Mem, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Alef, .Lamed, .Mem, .Nun, .Vav, .Tav]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 29 ∧ verseTotal .Hebrew v0_134 = 1705 := ⟨rfl, rfl⟩

/-- Lamentations 5:4 (Pym 29, 1589). -/
def v0_135 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Shin, .Tav, .Yod, .Nun, .Vav],
    [.Ayin, .Tsadi, .Yod, .Nun, .Vav],
    [.Bet, .Mem, .Het, .Yod, .Resh],
    [.Yod, .Bet, .Alef, .Vav]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 29 ∧ verseTotal .Hebrew v0_135 = 1589 := ⟨rfl, rfl⟩

/-- Lamentations 5:5 (Pym 28, 1168). -/
def v0_136 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Nun, .Vav],
    [.Nun, .Resh, .Dalet, .Pe, .Nun, .Vav],
    [.Yod, .Gimel, .Ayin, .Nun, .Vav],
    [.Lamed, .Alef],
    [.He, .Vav, .Nun, .Het],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 28 ∧ verseTotal .Hebrew v0_136 = 1168 := ⟨rfl, rfl⟩

/-- Lamentations 5:6 (Pym 22, 1887). -/
def v0_137 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Yod, .Dalet],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Shin, .Bet, .Ayin],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 22 ∧ verseTotal .Hebrew v0_137 = 1887 := ⟨rfl, rfl⟩

/-- Lamentations 5:7 (Pym 31, 1438). -/
def v0_138 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Het, .Tet, .Alef, .Vav],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Samekh, .Bet, .Lamed, .Nun, .Vav]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 31 ∧ verseTotal .Hebrew v0_138 = 1438 := ⟨rfl, rfl⟩

/-- Lamentations 5:8 (Pym 22, 1095). -/
def v0_139 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Bet, .Nun, .Vav],
    [.Pe, .Resh, .Qof],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .Dalet, .MemFinal]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 22 ∧ verseTotal .Hebrew v0_139 = 1095 := ⟨rfl, rfl⟩

/-- Lamentations 5:9 (Pym 27, 1326). -/
def v0_140 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Pe, .Shin, .Nun, .Vav],
    [.Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Het, .Mem, .Nun, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.He, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 27 ∧ verseTotal .Hebrew v0_140 = 1326 := ⟨rfl, rfl⟩

/-- Lamentations 5:10 (Pym 28, 2369). -/
def v0_141 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .Nun, .Vav],
    [.Kaf, .Tav, .Nun, .Vav, .Resh],
    [.Nun, .Kaf, .Mem, .Resh, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Zayin, .Lamed, .Ayin, .Pe, .Vav, .Tav],
    [.Resh, .Ayin, .Bet]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 28 ∧ verseTotal .Hebrew v0_141 = 2369 := ⟨rfl, rfl⟩

/-- Lamentations 5:11 (Pym 25, 1828). -/
def v0_142 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Ayin, .Nun, .Vav],
    [.Bet, .Tav, .Lamed, .Tav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 25 ∧ verseTotal .Hebrew v0_142 = 1828 := ⟨rfl, rfl⟩

/-- Lamentations 5:12 (Pym 27, 1735). -/
def v0_143 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Nun, .Tav, .Lamed, .Vav],
    [.Pe, .Nun, .Yod],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .He, .Dalet, .Resh, .Vav]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 27 ∧ verseTotal .Hebrew v0_143 = 1735 := ⟨rfl, rfl⟩

/-- Lamentations 5:13 (Pym 27, 1590). -/
def v0_144 : VerseOf .Hebrew := [
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Tet, .Het, .Vav, .NunFinal],
    [.Nun, .Shin, .Alef, .Vav],
    [.Vav, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .TsadiFinal],
    [.Kaf, .Shin, .Lamed, .Vav]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 27 ∧ verseTotal .Hebrew v0_144 = 1590 := ⟨rfl, rfl⟩

/-- Lamentations 5:14 (Pym 26, 2384). -/
def v0_145 : VerseOf .Hebrew := [
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Ayin, .Resh],
    [.Shin, .Bet, .Tav, .Vav],
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Mem, .Nun, .Gimel, .Yod, .Nun, .Tav, .MemFinal]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 26 ∧ verseTotal .Hebrew v0_145 = 2384 := ⟨rfl, rfl⟩

/-- Lamentations 5:15 (Pym 24, 1788). -/
def v0_146 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Tav],
    [.Mem, .Shin, .Vav, .Shin],
    [.Lamed, .Bet, .Nun, .Vav],
    [.Nun, .He, .Pe, .KafFinal],
    [.Lamed, .Alef, .Bet, .Lamed],
    [.Mem, .Het, .Lamed, .Nun, .Vav]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 24 ∧ verseTotal .Hebrew v0_146 = 1788 := ⟨rfl, rfl⟩

/-- Lamentations 5:16 (Pym 28, 1659). -/
def v0_147 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Lamed, .He],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Resh, .Alef, .Shin, .Nun, .Vav],
    [.Alef, .Vav, .Yod],
    [.Nun, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Nun, .Vav]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 28 ∧ verseTotal .Hebrew v0_147 = 1659 := ⟨rfl, rfl⟩

/-- Lamentations 5:17 (Pym 29, 901). -/
def v0_148 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Zayin, .He],
    [.He, .Yod, .He],
    [.Dalet, .Vav, .He],
    [.Lamed, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Het, .Shin, .Kaf, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 29 ∧ verseTotal .Hebrew v0_148 = 901 := ⟨rfl, rfl⟩

/-- Lamentations 5:18 (Pym 24, 1666). -/
def v0_149 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Shin, .Shin, .Mem, .MemFinal],
    [.Shin, .Vav, .Ayin, .Lamed, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Vav]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 24 ∧ verseTotal .Hebrew v0_149 = 1666 := ⟨rfl, rfl⟩

/-- Lamentations 5:19 (Pym 26, 1861). -/
def v0_150 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Shin, .Bet],
    [.Kaf, .Samekh, .Alef, .KafFinal],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Vav, .Resh]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 26 ∧ verseTotal .Hebrew v0_150 = 1861 := ⟨rfl, rfl⟩

/-- Lamentations 5:20 (Pym 27, 1923). -/
def v0_151 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Tav, .Shin, .Kaf, .Het, .Nun, .Vav],
    [.Tav, .Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Lamed, .Alef, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 27 ∧ verseTotal .Hebrew v0_151 = 1923 := ⟨rfl, rfl⟩

/-- Lamentations 5:21 (Pym 31, 1416). -/
def v0_152 : VerseOf .Hebrew := [
    [.He, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Nun, .Shin, .Vav, .Bet],
    [.Het, .Dalet, .Shin],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .Qof, .Dalet, .MemFinal]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 31 ∧ verseTotal .Hebrew v0_152 = 1416 := ⟨rfl, rfl⟩

/-- Lamentations 5:22 (Pym 27, 1684). -/
def v0_153 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Alef, .Samekh],
    [.Mem, .Alef, .Samekh, .Tav, .Nun, .Vav],
    [.Qof, .Tsadi, .Pe, .Tav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 27 ∧ verseTotal .Hebrew v0_153 = 1684 := ⟨rfl, rfl⟩
