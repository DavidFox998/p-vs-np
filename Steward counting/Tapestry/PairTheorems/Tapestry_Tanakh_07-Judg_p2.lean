/-!
# The Tapestry — Tanakh 07-Judg, part 2 of 2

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


/-- Judges 14:1 (Pym 38, 4589). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Tav, .Mem, .Nun, .Tav, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Shin, .He],
    [.Bet, .Tav, .Mem, .Nun, .Tav, .He],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 38 ∧ verseTotal .Hebrew v1_0 = 4589 := ⟨rfl, rfl⟩

/-- Judges 14:2 (Pym 65, 5093). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef, .Mem, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Tav, .Mem, .Nun, .Tav, .He],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Het, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .Yod],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 65 ∧ verseTotal .Hebrew v1_1 = 5093 := ⟨rfl, rfl⟩

/-- Judges 14:3 (Pym 105, 6276). -/
def v1_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.He, .Alef, .Yod, .NunFinal],
    [.Bet, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Shin, .He],
    [.Mem, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Qof, .Het],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.He, .Yod, .Alef],
    [.Yod, .Shin, .Resh, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 105 ∧ verseTotal .Hebrew v1_2 = 6276 := ⟨rfl, rfl⟩

/-- Judges 14:4 (Pym 70, 4473). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Yod, .He, .Vav, .He],
    [.He, .Yod, .Alef],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Bet, .Qof, .Shin],
    [.Mem, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 70 ∧ verseTotal .Hebrew v1_3 = 4473 := ⟨rfl, rfl⟩

/-- Judges 14:5 (Pym 61, 5187). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Vav, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Tav, .Mem, .Nun, .Tav, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Kaf, .Resh, .Mem, .Yod],
    [.Tav, .Mem, .Nun, .Tav, .He],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Pe, .Yod, .Resh],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Shin, .Alef, .Gimel],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 61 ∧ verseTotal .Hebrew v1_4 = 5187 := ⟨rfl, rfl⟩

/-- Judges 14:6 (Pym 69, 3468). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Lamed, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Samekh, .Ayin, .He, .Vav],
    [.Kaf, .Shin, .Samekh, .Ayin],
    [.He, .Gimel, .Dalet, .Yod],
    [.Vav, .Mem, .Alef, .Vav, .Mem, .He],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef, .Mem, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 69 ∧ verseTotal .Hebrew v1_5 = 3468 := ⟨rfl, rfl⟩

/-- Judges 14:7 (Pym 28, 2532). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Tav, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 28 ∧ verseTotal .Hebrew v1_6 = 2532 := ⟨rfl, rfl⟩

/-- Judges 14:8 (Pym 61, 4842). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Qof, .Het, .Tav, .He],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Mem, .Pe, .Lamed, .Tav],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Dalet, .Tav],
    [.Dalet, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .Tav],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 61 ∧ verseTotal .Hebrew v1_7 = 4842 := ⟨rfl, rfl⟩

/-- Judges 14:9 (Pym 82, 2740). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .He, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Gimel, .Vav, .Yod, .Tav],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Resh, .Dalet, .He],
    [.He, .Dalet, .Bet, .Shin]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 82 ∧ verseTotal .Hebrew v1_8 = 2740 := ⟨rfl, rfl⟩

/-- Judges 14:10 (Pym 45, 3510). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Bet, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .MemFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .Vav],
    [.He, .Bet, .Het, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 45 ∧ verseTotal .Hebrew v1_9 = 3510 := ⟨rfl, rfl⟩

/-- Judges 14:11 (Pym 37, 2725). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 37 ∧ verseTotal .Hebrew v1_10 = 2725 := ⟨rfl, rfl⟩

/-- Judges 14:12 (Pym 95, 7380). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Alef, .Het, .Vav, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Het, .Yod, .Dalet, .He],
    [.Alef, .MemFinal],
    [.He, .Gimel, .Dalet],
    [.Tav, .Gimel, .Yod, .Dalet, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .Yod],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod],
    [.He, .Mem, .Shin, .Tav, .He],
    [.Vav, .Mem, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Samekh, .Dalet, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Het, .Lamed, .Pe, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 95 ∧ verseTotal .Hebrew v1_11 = 7380 := ⟨rfl, rfl⟩

/-- Judges 14:13 (Pym 79, 5427). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Yod],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Samekh, .Dalet, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Het, .Lamed, .Yod, .Pe, .Vav, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Het, .Vav, .Dalet, .He],
    [.Het, .Yod, .Dalet, .Tav, .KafFinal],
    [.Vav, .Nun, .Shin, .Mem, .Ayin, .Nun, .He]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 79 ∧ verseTotal .Hebrew v1_12 = 5427 := ⟨rfl, rfl⟩

/-- Judges 14:14 (Pym 56, 2707). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .He, .Alef, .Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Ayin, .Zayin],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Tav, .Vav, .Qof],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.He, .Het, .Yod, .Dalet, .He],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 56 ∧ verseTotal .Hebrew v1_13 = 2707 := ⟨rfl, rfl⟩

/-- Judges 14:15 (Pym 93, 7746). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Shin, .Tav],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Pe, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin, .KafFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Yod, .Dalet, .He],
    [.Pe, .NunFinal],
    [.Nun, .Shin, .Resh, .PeFinal],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Bet, .Alef, .Shin],
    [.He, .Lamed, .Yod, .Resh, .Shin, .Nun, .Vav],
    [.Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.He, .Lamed, .Alef]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 93 ∧ verseTotal .Hebrew v1_14 = 7746 := ⟨rfl, rfl⟩

/-- Judges 14:16 (Pym 96, 6363). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .KafFinal],
    [.Alef, .Shin, .Tav],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Resh, .Qof],
    [.Shin, .Nun, .Alef, .Tav, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .He, .Bet, .Tav, .Nun, .Yod],
    [.He, .Het, .Yod, .Dalet, .He],
    [.Het, .Dalet, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.He, .Gimel, .Dalet, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Nun, .He],
    [.Lamed, .Alef, .Bet, .Yod],
    [.Vav, .Lamed, .Alef, .Mem, .Yod],
    [.Lamed, .Alef],
    [.He, .Gimel, .Dalet, .Tav, .Yod],
    [.Vav, .Lamed, .KafFinal],
    [.Alef, .Gimel, .Yod, .Dalet]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 96 ∧ verseTotal .Hebrew v1_15 = 6363 := ⟨rfl, rfl⟩

/-- Judges 14:17 (Pym 76, 4609). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .Shin, .Tav, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .He],
    [.Kaf, .Yod],
    [.He, .Tsadi, .Yod, .Qof, .Tav, .He, .Vav],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.He, .Het, .Yod, .Dalet, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .He]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 76 ∧ verseTotal .Hebrew v1_16 = 4609 := ⟨rfl, rfl⟩

/-- Judges 14:18 (Pym 92, 6154). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Bet, .Alef],
    [.He, .Het, .Resh, .Samekh, .He],
    [.Mem, .He],
    [.Mem, .Tav, .Vav, .Qof],
    [.Mem, .Dalet, .Bet, .Shin],
    [.Vav, .Mem, .He],
    [.Ayin, .Zayin],
    [.Mem, .Alef, .Resh, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Vav, .Lamed, .Alef],
    [.Het, .Resh, .Shin, .Tav, .MemFinal],
    [.Bet, .Ayin, .Gimel, .Lamed, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Het, .Yod, .Dalet, .Tav, .Yod]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 92 ∧ verseTotal .Hebrew v1_17 = 6154 := ⟨rfl, rfl⟩

/-- Judges 14:19 (Pym 94, 5815). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Lamed, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .KafFinal],
    [.Mem, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Het, .Lamed, .Yod, .Tsadi, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Het, .Lamed, .Yod, .Pe, .Vav, .Tav],
    [.Lamed, .Mem, .Gimel, .Yod, .Dalet, .Yod],
    [.He, .Het, .Yod, .Dalet, .He],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .Pe, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He, .Vav]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 94 ∧ verseTotal .Hebrew v1_18 = 5815 := ⟨rfl, rfl⟩

/-- Judges 14:20 (Pym 26, 2981). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Alef, .Shin, .Tav],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Lamed, .Mem, .Resh, .Ayin, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.Resh, .Ayin, .He],
    [.Lamed, .Vav]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 26 ∧ verseTotal .Hebrew v1_19 = 2981 := ⟨rfl, rfl⟩

/-- Judges 15:1 (Pym 80, 4680). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Alef, .He],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Tav, .Yod],
    [.He, .Het, .Dalet, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Bet, .Yod, .He],
    [.Lamed, .Bet, .Vav, .Alef]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 80 ∧ verseTotal .Hebrew v1_20 = 4680 := ⟨rfl, rfl⟩

/-- Judges 15:2 (Pym 70, 5291). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Shin, .Nun, .Alef],
    [.Shin, .Nun, .Alef, .Tav, .He],
    [.Vav, .Alef, .Tav, .Nun, .Nun, .He],
    [.Lamed, .Mem, .Resh, .Ayin, .KafFinal],
    [.He, .Lamed, .Alef],
    [.Alef, .Het, .Tav, .He],
    [.He, .Qof, .Tet, .Nun, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Mem, .Mem, .Nun, .He],
    [.Tav, .He, .Yod],
    [.Nun, .Alef],
    [.Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .He]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 70 ∧ verseTotal .Hebrew v1_21 = 5291 := ⟨rfl, rfl⟩

/-- Judges 15:3 (Pym 43, 3584). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Nun, .Qof, .Yod, .Tav, .Yod],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Mem, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Mem, .MemFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 43 ∧ verseTotal .Hebrew v1_22 = 3584 := ⟨rfl, rfl⟩

/-- Judges 15:4 (Pym 75, 4761). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Vav, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Lamed, .Pe, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Zayin, .Nun, .Bet],
    [.Alef, .Lamed],
    [.Zayin, .Nun, .Bet],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Lamed, .Pe, .Yod, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.He, .Zayin, .Nun, .Bet, .Vav, .Tav],
    [.Bet, .Tav, .Vav, .KafFinal]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 75 ∧ verseTotal .Hebrew v1_23 = 4761 := ⟨rfl, rfl⟩

/-- Judges 15:5 (Pym 55, 4154). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Ayin, .Resh],
    [.Alef, .Shin],
    [.Bet, .Lamed, .Pe, .Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Bet, .Qof, .Mem, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Ayin, .Resh],
    [.Mem, .Gimel, .Dalet, .Yod, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Mem, .He],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .Resh, .MemFinal],
    [.Zayin, .Yod, .Tav]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 55 ∧ verseTotal .Hebrew v1_24 = 4154 := ⟨rfl, rfl⟩

/-- Judges 15:6 (Pym 92, 8700). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Ayin, .Shin, .He],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Het, .Tav, .NunFinal],
    [.He, .Tav, .Mem, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Lamed, .Mem, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .Pe, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 92 ∧ verseTotal .Hebrew v1_25 = 8700 := ⟨rfl, rfl⟩

/-- Judges 15:7 (Pym 44, 3314). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Nun, .Qof, .Mem, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Alef, .Het, .Resh],
    [.Alef, .Het, .Dalet, .Lamed]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 44 ∧ verseTotal .Hebrew v1_26 = 3314 := ⟨rfl, rfl⟩

/-- Judges 15:8 (Pym 43, 2381). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Shin, .Vav, .Qof],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Samekh, .Ayin, .Yod, .PeFinal],
    [.Samekh, .Lamed, .Ayin],
    [.Ayin, .Yod, .Tet, .MemFinal]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 43 ∧ verseTotal .Hebrew v1_27 = 2381 := ⟨rfl, rfl⟩

/-- Judges 15:9 (Pym 32, 1525). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Nun, .Tet, .Shin, .Vav],
    [.Bet, .Lamed, .Het, .Yod]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 32 ∧ verseTotal .Hebrew v1_28 = 1525 := ⟨rfl, rfl⟩

/-- Judges 15:10 (Pym 67, 5042). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Mem, .He],
    [.Ayin, .Lamed, .Yod, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Samekh, .Vav, .Resh],
    [.Alef, .Tav],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 67 ∧ verseTotal .Hebrew v1_29 = 5042 := ⟨rfl, rfl⟩

/-- Judges 15:11 (Pym 111, 8744). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Samekh, .Ayin, .Yod, .PeFinal],
    [.Samekh, .Lamed, .Ayin],
    [.Ayin, .Yod, .Tet, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.He, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 111 ∧ verseTotal .Hebrew v1_30 = 8744 := ⟨rfl, rfl⟩

/-- Judges 15:12 (Pym 64, 5249). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Samekh, .Resh, .KafFinal],
    [.Yod, .Resh, .Dalet, .Nun, .Vav],
    [.Lamed, .Tav, .Tav, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.He, .Shin, .Bet, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Pe, .NunFinal],
    [.Tav, .Pe, .Gimel, .Ayin, .Vav, .NunFinal],
    [.Bet, .Yod],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 64 ∧ verseTotal .Hebrew v1_31 = 5249 := ⟨rfl, rfl⟩

/-- Judges 15:13 (Pym 80, 4775). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Samekh, .Resh],
    [.Nun, .Alef, .Samekh, .Resh, .KafFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav, .KafFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .He, .Mem, .Tav],
    [.Lamed, .Alef],
    [.Nun, .Mem, .Yod, .Tav, .KafFinal],
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Bet, .Tav, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav, .He, .Vav],
    [.Mem, .NunFinal],
    [.He, .Samekh, .Lamed, .Ayin]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 80 ∧ verseTotal .Hebrew v1_32 = 4775 := ⟨rfl, rfl⟩

/-- Judges 15:14 (Pym 104, 7747). -/
def v1_33 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Bet, .Alef],
    [.Ayin, .Dalet],
    [.Lamed, .Het, .Yod],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Tav, .Tsadi, .Lamed, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .He, .Yod, .Yod, .Nun, .He],
    [.He, .Ayin, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Zayin, .Resh, .Vav, .Ayin, .Vav, .Tav, .Yod, .Vav],
    [.Kaf, .Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Resh, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Yod, .Mem, .Samekh, .Vav],
    [.Alef, .Samekh, .Vav, .Resh, .Yod, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .Vav]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 104 ∧ verseTotal .Hebrew v1_33 = 7747 := ⟨rfl, rfl⟩

/-- Judges 15:15 (Pym 40, 1641). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Lamed, .Het, .Yod],
    [.Het, .Mem, .Vav, .Resh],
    [.Tet, .Resh, .Yod, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Het, .He],
    [.Vav, .Yod, .KafFinal],
    [.Bet, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 40 ∧ verseTotal .Hebrew v1_34 = 1641 := ⟨rfl, rfl⟩

/-- Judges 15:16 (Pym 49, 3390). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Bet, .Lamed, .Het, .Yod],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Het, .Mem, .Vav, .Resh],
    [.Het, .Mem, .Resh, .Tav, .Yod, .MemFinal],
    [.Bet, .Lamed, .Het, .Yod],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.He, .Kaf, .Yod, .Tav, .Yod],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 49 ∧ verseTotal .Hebrew v1_35 = 3390 := ⟨rfl, rfl⟩

/-- Judges 15:17 (Pym 46, 2460). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Tav, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.He, .Lamed, .Het, .Yod],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Resh, .Mem, .Tav],
    [.Lamed, .Het, .Yod]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 46 ∧ verseTotal .Hebrew v1_36 = 2460 := ⟨rfl, rfl⟩

/-- Judges 15:18 (Pym 81, 5846). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Mem, .Alef],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tav, .He],
    [.Nun, .Tav, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.He, .Tav, .Shin, .Vav, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Mem, .Vav, .Tav],
    [.Bet, .Tsadi, .Mem, .Alef],
    [.Vav, .Nun, .Pe, .Lamed, .Tav, .Yod],
    [.Bet, .Yod, .Dalet],
    [.He, .Ayin, .Resh, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 81 ∧ verseTotal .Hebrew v1_37 = 5846 := ⟨rfl, rfl⟩

/-- Judges 15:19 (Pym 86, 5969). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Qof, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Kaf, .Tav, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Het, .Yod],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav],
    [.Vav, .Tav, .Shin, .Bet],
    [.Resh, .Vav, .Het, .Vav],
    [.Vav, .Yod, .Het, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .He],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Qof, .Vav, .Resh, .Alef],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Het, .Yod],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 86 ∧ verseTotal .Hebrew v1_38 = 5969 := ⟨rfl, rfl⟩

/-- Judges 15:20 (Pym 30, 3244). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Mem, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 30 ∧ verseTotal .Hebrew v1_39 = 3244 := ⟨rfl, rfl⟩

/-- Judges 16:1 (Pym 34, 2240). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Ayin, .Zayin, .Tav, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Zayin, .Vav, .Nun, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 34 ∧ verseTotal .Hebrew v1_40 = 2240 := ⟨rfl, rfl⟩

/-- Judges 16:2 (Pym 82, 5113). -/
def v1_41 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Zayin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.He, .Nun, .He],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Vav, .Yod, .Alef, .Resh, .Bet, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Tav, .Het, .Resh, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Dalet],
    [.Alef, .Vav, .Resh],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .He, .Resh, .Gimel, .Nun, .He, .Vav]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 82 ∧ verseTotal .Hebrew v1_41 = 5113 := ⟨rfl, rfl⟩

/-- Judges 16:3 (Pym 112, 7958). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Het, .Tsadi, .Yod],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Bet, .Het, .Tsadi, .Yod],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Het, .Zayin],
    [.Bet, .Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Bet, .Shin, .Tav, .Yod],
    [.He, .Mem, .Zayin, .Vav, .Zayin, .Vav, .Tav],
    [.Vav, .Yod, .Samekh, .Ayin, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Bet, .Resh, .Yod, .Het],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .Pe, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Het, .Bet, .Resh, .Vav, .NunFinal]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 112 ∧ verseTotal .Hebrew v1_42 = 7958 := ⟨rfl, rfl⟩

/-- Judges 16:4 (Pym 34, 1770). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Alef, .He, .Bet],
    [.Alef, .Shin, .He],
    [.Bet, .Nun, .Het, .Lamed],
    [.Shin, .Resh, .Qof],
    [.Vav, .Shin, .Mem, .He],
    [.Dalet, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 34 ∧ verseTotal .Hebrew v1_43 = 1770 := ⟨rfl, rfl⟩

/-- Judges 16:5 (Pym 94, 5274). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .He],
    [.Pe, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .Vav],
    [.Vav, .Resh, .Alef, .Yod],
    [.Bet, .Mem, .He],
    [.Kaf, .Het, .Vav],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Mem, .He],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Samekh, .Resh, .Nun, .He, .Vav],
    [.Lamed, .Ayin, .Nun, .Tav, .Vav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 94 ∧ verseTotal .Hebrew v1_44 = 5274 := ⟨rfl, rfl⟩

/-- Judges 16:6 (Pym 50, 2999). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Dalet, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Bet, .Mem, .He],
    [.Kaf, .Het, .KafFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Mem, .He],
    [.Tav, .Alef, .Samekh, .Resh],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav, .KafFinal]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 50 ∧ verseTotal .Hebrew v1_45 = 2999 := ⟨rfl, rfl⟩

/-- Judges 16:7 (Pym 65, 4234). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Alef, .MemFinal],
    [.Yod, .Alef, .Samekh, .Resh, .Nun, .Yod],
    [.Bet, .Shin, .Bet, .Ayin, .He],
    [.Yod, .Tav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Het, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Het, .Lamed, .Yod, .Tav, .Yod],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Alef, .Het, .Dalet],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 65 ∧ verseTotal .Hebrew v1_46 = 4234 := ⟨rfl, rfl⟩

/-- Judges 16:8 (Pym 49, 3935). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Lamed, .He],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Yod, .Tav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Het, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Tav, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 49 ∧ verseTotal .Hebrew v1_47 = 3935 := ⟨rfl, rfl⟩

/-- Judges 16:9 (Pym 86, 7846). -/
def v1_48 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .Bet],
    [.Yod, .Shin, .Bet],
    [.Lamed, .He],
    [.Bet, .Het, .Dalet, .Resh],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Nun, .Tav, .Qof],
    [.Alef, .Tav],
    [.He, .Yod, .Tav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Nun, .Tav, .Qof],
    [.Pe, .Tav, .Yod, .Lamed],
    [.He, .Nun, .Ayin, .Resh, .Tav],
    [.Bet, .He, .Resh, .Yod, .Het, .Vav],
    [.Alef, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Kaf, .Het, .Vav]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 86 ∧ verseTotal .Hebrew v1_48 = 7846 := ⟨rfl, rfl⟩

/-- Judges 16:10 (Pym 58, 4393). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Dalet, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.He, .Nun, .He],
    [.He, .Tav, .Lamed, .Tav],
    [.Bet, .Yod],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal],
    [.Ayin, .Tav, .He],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Bet, .Mem, .He],
    [.Tav, .Alef, .Samekh, .Resh]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 58 ∧ verseTotal .Hebrew v1_49 = 4393 := ⟨rfl, rfl⟩

/-- Judges 16:11 (Pym 70, 3922). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .MemFinal],
    [.Alef, .Samekh, .Vav, .Resh],
    [.Yod, .Alef, .Samekh, .Resh, .Vav, .Nun, .Yod],
    [.Bet, .Ayin, .Bet, .Tav, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Shin, .He],
    [.Bet, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Het, .Lamed, .Yod, .Tav, .Yod],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Alef, .Het, .Dalet],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 70 ∧ verseTotal .Hebrew v1_50 = 3922 := ⟨rfl, rfl⟩

/-- Judges 16:12 (Pym 84, 6804). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Dalet, .Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Bet, .Tav, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Bet, .He, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Vav, .He, .Alef, .Resh, .Bet],
    [.Yod, .Shin, .Bet],
    [.Bet, .Het, .Dalet, .Resh],
    [.Vav, .Yod, .Nun, .Tav, .Qof, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Zayin, .Resh, .Ayin, .Tav, .Yod, .Vav],
    [.Kaf, .Het, .Vav, .Tet]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 84 ∧ verseTotal .Hebrew v1_51 = 6804 := ⟨rfl, rfl⟩

/-- Judges 16:13 (Pym 93, 7382). -/
def v1_52 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Dalet, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Nun, .He],
    [.He, .Tav, .Lamed, .Tav],
    [.Bet, .Yod],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .Yod],
    [.Bet, .Mem, .He],
    [.Tav, .Alef, .Samekh, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .MemFinal],
    [.Tav, .Alef, .Resh, .Gimel, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Het, .Lamed, .Pe, .Vav, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Samekh, .Kaf, .Tav]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 93 ∧ verseTotal .Hebrew v1_52 = 7382 := ⟨rfl, rfl⟩

/-- Judges 16:14 (Pym 65, 6891). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .Qof, .Ayin],
    [.Bet, .Yod, .Tav, .Dalet],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Yod, .Qof, .TsadiFinal],
    [.Mem, .Shin, .Nun, .Tav, .Vav],
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Alef, .Tav],
    [.He, .Yod, .Tav, .Dalet],
    [.He, .Alef, .Resh, .Gimel],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Samekh, .Kaf, .Tav]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 65 ∧ verseTotal .Hebrew v1_53 = 6891 := ⟨rfl, rfl⟩

/-- Judges 16:15 (Pym 67, 4690). -/
def v1_54 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .KafFinal],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .He, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Tav, .Yod],
    [.Zayin, .He],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Tav, .Lamed, .Tav],
    [.Bet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Gimel, .Dalet, .Tav],
    [.Lamed, .Yod],
    [.Bet, .Mem, .He],
    [.Kaf, .Het, .KafFinal],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 67 ∧ verseTotal .Hebrew v1_54 = 4690 := ⟨rfl, rfl⟩

/-- Judges 16:16 (Pym 46, 2931). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.He, .Tsadi, .Yod, .Qof, .He],
    [.Lamed, .Vav],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Lamed, .Tsadi, .He, .Vav],
    [.Vav, .Tav, .Qof, .Tsadi, .Resh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Mem, .Vav, .Tav]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 46 ∧ verseTotal .Hebrew v1_55 = 2931 := ⟨rfl, rfl⟩

/-- Judges 16:17 (Pym 92, 4394). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Mem, .Vav, .Resh, .He],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Zayin, .Yod, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Alef, .Mem, .Yod],
    [.Alef, .MemFinal],
    [.Gimel, .Lamed, .Het, .Tav, .Yod],
    [.Vav, .Samekh, .Resh],
    [.Mem, .Mem, .Nun, .Yod],
    [.Kaf, .Het, .Yod],
    [.Vav, .Het, .Lamed, .Yod, .Tav, .Yod],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 92 ∧ verseTotal .Hebrew v1_56 = 4394 := ⟨rfl, rfl⟩

/-- Judges 16:18 (Pym 102, 6752). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Dalet, .Lamed, .Yod, .Lamed, .He],
    [.Kaf, .Yod],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Lamed, .Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Yod, .Dalet, .MemFinal]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 102 ∧ verseTotal .Hebrew v1_57 = 6752 := ⟨rfl, rfl⟩

/-- Judges 16:19 (Pym 65, 5925). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Yod, .Shin, .Nun, .He, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .He],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Vav, .Tav, .Gimel, .Lamed, .Het],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Het, .Lamed, .Pe, .Vav, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Tav, .Het, .Lamed],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Kaf, .Het, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 65 ∧ verseTotal .Hebrew v1_58 = 5925 := ⟨rfl, rfl⟩

/-- Judges 16:20 (Pym 72, 5018). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Qof, .TsadiFinal],
    [.Mem, .Shin, .Nun, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tsadi, .Alef],
    [.Kaf, .Pe, .Ayin, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Ayin, .Resh],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 72 ∧ verseTotal .Hebrew v1_59 = 5018 := ⟨rfl, rfl⟩

/-- Judges 16:21 (Pym 76, 4913). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Het, .Zayin, .Vav, .He, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Qof, .Resh, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Vav, .Resh, .Yod, .Dalet, .Vav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Ayin, .Zayin, .Tav, .He],
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .Vav, .He, .Vav],
    [.Bet, .Nun, .Het, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Tet, .Vav, .Het, .NunFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Alef, .Samekh, .Yod, .Resh, .Yod, .MemFinal]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 76 ∧ verseTotal .Hebrew v1_60 = 4913 := ⟨rfl, rfl⟩

/-- Judges 16:22 (Pym 22, 1861). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.Resh, .Alef, .Shin, .Vav],
    [.Lamed, .Tsadi, .Mem, .Het],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Gimel, .Lamed, .Het]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 22 ∧ verseTotal .Hebrew v1_61 = 1861 := ⟨rfl, rfl⟩

/-- Judges 16:23 (Pym 78, 4182). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Zayin, .Bet, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Dalet, .Gimel, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Shin, .Mem, .Het, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Nun, .Vav]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 78 ∧ verseTotal .Hebrew v1_62 = 4182 := ⟨rfl, rfl⟩

/-- Judges 16:24 (Pym 82, 5019). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Vav, .Yod, .Bet, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Het, .Resh, .Yod, .Bet],
    [.Alef, .Resh, .Tsadi, .Nun, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Resh, .Bet, .He],
    [.Alef, .Tav],
    [.Het, .Lamed, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 82 ∧ verseTotal .Hebrew v1_63 = 5019 := ⟨rfl, rfl⟩

/-- Judges 16:25 (Pym 91, 5008). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Het, .Qof],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Alef, .Samekh, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Het, .Qof],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 91 ∧ verseTotal .Hebrew v1_64 = 5008 := ⟨rfl, rfl⟩

/-- Judges 16:26 (Pym 76, 4768). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Mem, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Yod, .Dalet, .Vav],
    [.He, .Nun, .Yod, .Het, .He],
    [.Alef, .Vav, .Tav, .Yod],
    [.Vav, .He, .Yod, .Mem, .Shin, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Shin, .Ayin, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 76 ∧ verseTotal .Hebrew v1_65 = 4768 := ⟨rfl, rfl⟩

/-- Judges 16:27 (Pym 74, 6211). -/
def v1_66 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Alef],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .He],
    [.Kaf, .Lamed],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Gimel, .Gimel],
    [.Kaf, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .He],
    [.He, .Resh, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Het, .Vav, .Qof],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 74 ∧ verseTotal .Hebrew v1_66 = 6211 := ⟨rfl, rfl⟩

/-- Judges 16:28 (Pym 86, 4903). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh, .Nun, .Yod],
    [.Nun, .Alef],
    [.Vav, .Het, .Zayin, .Qof, .Nun, .Yod],
    [.Nun, .Alef],
    [.Alef, .KafFinal],
    [.He, .Pe, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Qof, .Mem, .He],
    [.Nun, .Qof, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Mem, .Shin, .Tav, .Yod],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 86 ∧ verseTotal .Hebrew v1_67 = 4903 := ⟨rfl, rfl⟩

/-- Judges 16:29 (Pym 69, 4563). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Pe, .Tav],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.He, .Tav, .Vav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Samekh, .Mem, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Bet, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Het, .Dalet],
    [.Bet, .Shin, .Mem, .Alef, .Lamed, .Vav]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 69 ∧ verseTotal .Hebrew v1_68 = 4563 := ⟨rfl, rfl⟩

/-- Judges 16:30 (Pym 100, 8278). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Tav, .Mem, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Ayin, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet],
    [.Bet, .Kaf, .Het],
    [.Vav, .Yod, .Pe, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Resh, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Mem, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Yod, .Tav],
    [.Bet, .Mem, .Vav, .Tav, .Vav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Alef, .Shin, .Resh],
    [.He, .Mem, .Yod, .Tav],
    [.Bet, .Het, .Yod, .Yod, .Vav]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 100 ∧ verseTotal .Hebrew v1_69 = 8278 := ⟨rfl, rfl⟩

/-- Judges 16:31 (Pym 93, 6310). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Alef, .Shin, .Tav, .Alef, .Lamed],
    [.Bet, .Qof, .Bet, .Resh],
    [.Mem, .Nun, .Vav, .Het],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 93 ∧ verseTotal .Hebrew v1_70 = 6310 := ⟨rfl, rfl⟩

/-- Judges 17:1 (Pym 25, 1361). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 25 ∧ verseTotal .Hebrew v1_71 = 1361 := ⟨rfl, rfl⟩

/-- Judges 17:2 (Pym 87, 5260). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Mem, .Vav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .He],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Mem, .Resh, .Tav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Nun, .He],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Alef, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Vav],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 87 ∧ verseTotal .Hebrew v1_72 = 5260 := ⟨rfl, rfl⟩

/-- Judges 17:3 (Pym 83, 5831). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .He],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Mem, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Vav],
    [.He, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Pe, .Samekh, .Lamed],
    [.Vav, .Mem, .Samekh, .Kaf, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 83 ∧ verseTotal .Hebrew v1_73 = 5831 := ⟨rfl, rfl⟩

/-- Judges 17:4 (Pym 68, 4680). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Mem, .Vav],
    [.Vav, .Tav, .Qof, .Het],
    [.Alef, .Mem, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Tav, .Tav, .Nun, .He, .Vav],
    [.Lamed, .Tsadi, .Vav, .Resh, .PeFinal],
    [.Vav, .Yod, .Ayin, .Shin, .He, .Vav],
    [.Pe, .Samekh, .Lamed],
    [.Vav, .Mem, .Samekh, .Kaf, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 68 ∧ verseTotal .Hebrew v1_74 = 4680 := ⟨rfl, rfl⟩

/-- Judges 17:5 (Pym 60, 2939). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Mem, .Yod, .Kaf, .He],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Yod, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Mem, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Kaf, .He, .NunFinal]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 60 ∧ verseTotal .Hebrew v1_75 = 2939 := ⟨rfl, rfl⟩

/-- Judges 17:6 (Pym 37, 2205). -/
def v1_76 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 37 ∧ verseTotal .Hebrew v1_76 = 2205 := ⟨rfl, rfl⟩

/-- Judges 17:7 (Pym 45, 2434). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Nun, .Ayin, .Resh],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Vav, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Gimel, .Resh],
    [.Shin, .MemFinal]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 45 ∧ verseTotal .Hebrew v1_77 = 2434 := ⟨rfl, rfl⟩

/-- Judges 17:8 (Pym 66, 4302). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Mem, .He, .Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Bet, .Alef, .Shin, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Dalet, .Resh, .Kaf, .Vav]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 66 ∧ verseTotal .Hebrew v1_78 = 4302 := ⟨rfl, rfl⟩

/-- Judges 17:9 (Pym 67, 2885). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Yod, .Kaf, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Vav, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Bet, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Tsadi, .Alef]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 67 ∧ verseTotal .Hebrew v1_79 = 2885 := ⟨rfl, rfl⟩

/-- Judges 17:10 (Pym 77, 3813). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Yod, .Kaf, .He],
    [.Shin, .Bet, .He],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Alef, .Bet],
    [.Vav, .Lamed, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Resh, .KafFinal],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Het, .Yod, .Tav, .KafFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .Yod]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 77 ∧ verseTotal .Hebrew v1_80 = 3813 := ⟨rfl, rfl⟩

/-- Judges 17:11 (Pym 38, 2086). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Mem, .Bet, .Nun, .Yod, .Vav]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 38 ∧ verseTotal .Hebrew v1_81 = 2086 := ⟨rfl, rfl⟩

/-- Judges 17:12 (Pym 43, 1645). -/
def v1_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Mem, .Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet],
    [.He, .Lamed, .Vav, .Yod],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.He, .Nun, .Ayin, .Resh],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .He]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 43 ∧ verseTotal .Hebrew v1_82 = 1645 := ⟨rfl, rfl⟩

/-- Judges 17:13 (Pym 45, 1684). -/
def v1_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod, .Kaf, .He],
    [.Ayin, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Yod, .Tet, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Lamed, .Yod],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Kaf, .He, .NunFinal]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 45 ∧ verseTotal .Hebrew v1_83 = 1684 := ⟨rfl, rfl⟩

/-- Judges 18:1 (Pym 88, 4486). -/
def v1_84 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Shin, .Bet, .Tet],
    [.He, .Dalet, .Nun, .Yod],
    [.Mem, .Bet, .Qof, .Shin],
    [.Lamed, .Vav],
    [.Nun, .Het, .Lamed, .He],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Lamed, .He],
    [.Lamed, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Nun, .Het, .Lamed, .He]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 88 ∧ verseTotal .Hebrew v1_84 = 4486 := ⟨rfl, rfl⟩

/-- Judges 18:2 (Pym 124, 8797). -/
def v1_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .Vav, .Tav, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Mem, .Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Mem, .Alef, .Shin, .Tav, .Alef, .Lamed],
    [.Lamed, .Resh, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Het, .Qof, .Resh, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Het, .Qof, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .He],
    [.Vav, .Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 124 ∧ verseTotal .Hebrew v1_85 = 8797 := ⟨rfl, rfl⟩

/-- Judges 18:3 (Pym 79, 3979). -/
def v1_86 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .He],
    [.Vav, .He, .Mem, .He],
    [.He, .Kaf, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Lamed, .Vav, .Yod],
    [.Vav, .Yod, .Samekh, .Vav, .Resh, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Mem, .Yod],
    [.He, .Bet, .Yod, .Alef, .KafFinal],
    [.He, .Lamed, .MemFinal],
    [.Vav, .Mem, .He],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .He],
    [.Bet, .Zayin, .He],
    [.Vav, .Mem, .He],
    [.Lamed, .KafFinal],
    [.Pe, .He]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 79 ∧ verseTotal .Hebrew v1_86 = 3979 := ⟨rfl, rfl⟩

/-- Judges 18:4 (Pym 42, 1652). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Zayin, .He],
    [.Vav, .Kaf, .Zayin, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Mem, .Yod, .Kaf, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Resh, .Nun, .Yod],
    [.Vav, .Alef, .He, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Kaf, .He, .NunFinal]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 42 ∧ verseTotal .Hebrew v1_87 = 1652 := ⟨rfl, rfl⟩

/-- Judges 18:5 (Pym 52, 2563). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Alef, .Lamed],
    [.Nun, .Alef],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Nun, .Dalet, .Ayin, .He],
    [.He, .Tav, .Tsadi, .Lamed, .Yod, .Het],
    [.Dalet, .Resh, .Kaf, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 52 ∧ verseTotal .Hebrew v1_88 = 2563 := ⟨rfl, rfl⟩

/-- Judges 18:6 (Pym 41, 2226). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Kaf, .Vav],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Nun, .Kaf, .Het],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .Kaf, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Bet, .He]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 41 ∧ verseTotal .Hebrew v1_89 = 2226 := ⟨rfl, rfl⟩

/-- Judges 18:7 (Pym 121, 7722). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Het, .Mem, .Shin, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Yod, .Shin, .He],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Lamed, .Bet, .Tet, .Het],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Tsadi, .Dalet, .Nun, .Yod, .MemFinal],
    [.Shin, .Qof, .Tet],
    [.Vav, .Bet, .Tet, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Vav, .Resh, .Shin],
    [.Ayin, .Tsadi, .Resh],
    [.Vav, .Resh, .Het, .Qof, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Mem, .Tsadi, .Dalet, .Nun, .Yod, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 121 ∧ verseTotal .Hebrew v1_90 = 7722 := ⟨rfl, rfl⟩

/-- Judges 18:8 (Pym 41, 2111). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Shin, .Tav, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Mem, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 41 ∧ verseTotal .Hebrew v1_91 = 2111 := ⟨rfl, rfl⟩

/-- Judges 18:9 (Pym 77, 5469). -/
def v1_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Qof, .Vav, .Mem, .He],
    [.Vav, .Nun, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Nun, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Mem, .Het, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Tsadi, .Lamed, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Bet, .Alef],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 77 ∧ verseTotal .Hebrew v1_92 = 5469 := ⟨rfl, rfl⟩

/-- Judges 18:10 (Pym 74, 4777). -/
def v1_93 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Alef, .Kaf, .MemFinal],
    [.Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Bet, .Tet, .Het],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Bet, .Tav],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Het, .Samekh, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 74 ∧ verseTotal .Hebrew v1_93 = 4777 := ⟨rfl, rfl⟩

/-- Judges 18:11 (Pym 51, 4410). -/
def v1_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Dalet, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Mem, .Alef, .Shin, .Tav, .Alef, .Lamed],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Het, .Gimel, .Vav, .Resh],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 51 ∧ verseTotal .Hebrew v1_94 = 4410 := ⟨rfl, rfl⟩

/-- Judges 18:12 (Pym 74, 3614). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Het, .Nun, .He],
    [.Dalet, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Nun, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 74 ∧ verseTotal .Hebrew v1_95 = 3614 := ⟨rfl, rfl⟩

/-- Judges 18:13 (Pym 30, 1796). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .He]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 30 ∧ verseTotal .Hebrew v1_96 = 1796 := ⟨rfl, rfl⟩

/-- Judges 18:14 (Pym 98, 6944). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Het, .Mem, .Shin, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Resh, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Bet, .Bet, .Tav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Pe, .Samekh, .Lamed],
    [.Vav, .Mem, .Samekh, .Kaf, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Dalet, .Ayin, .Vav],
    [.Mem, .He],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 98 ∧ verseTotal .Hebrew v1_97 = 6944 := ⟨rfl, rfl⟩

/-- Judges 18:15 (Pym 47, 2759). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Vav, .Resh, .Vav],
    [.Shin, .Mem, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Lamed, .Vav, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .He],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 47 ∧ verseTotal .Hebrew v1_98 = 2759 := ⟨rfl, rfl⟩

/-- Judges 18:16 (Pym 46, 4161). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Het, .Gimel, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .MemFinal],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Mem, .Bet, .Nun, .Yod],
    [.Dalet, .NunFinal]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 46 ∧ verseTotal .Hebrew v1_99 = 4161 := ⟨rfl, rfl⟩

/-- Judges 18:17 (Pym 112, 8672). -/
def v1_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Het, .Mem, .Shin, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Resh, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Vav],
    [.Shin, .Mem, .He],
    [.Lamed, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Samekh, .Kaf, .He],
    [.Vav, .He, .Kaf, .He, .NunFinal],
    [.Nun, .Tsadi, .Bet],
    [.Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Het, .Gimel, .Vav, .Resh],
    [.Kaf, .Lamed, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 112 ∧ verseTotal .Hebrew v1_100 = 8672 := ⟨rfl, rfl⟩

/-- Judges 18:18 (Pym 69, 4343). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .He],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Pe, .Samekh, .Lamed],
    [.He, .Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Samekh, .Kaf, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 69 ∧ verseTotal .Hebrew v1_101 = 4343 := ⟨rfl, rfl⟩

/-- Judges 18:19 (Pym 94, 5064). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.He, .Het, .Resh, .Shin],
    [.Shin, .Yod, .MemFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Alef, .Bet],
    [.Vav, .Lamed, .Kaf, .He, .NunFinal],
    [.He, .Tet, .Vav, .Bet],
    [.He, .Yod, .Vav, .Tav, .KafFinal],
    [.Kaf, .He, .NunFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Vav],
    [.He, .Yod, .Vav, .Tav, .KafFinal],
    [.Kaf, .He, .NunFinal],
    [.Lamed, .Shin, .Bet, .Tet],
    [.Vav, .Lamed, .Mem, .Shin, .Pe, .Het, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 94 ∧ verseTotal .Hebrew v1_102 = 5064 := ⟨rfl, rfl⟩

/-- Judges 18:20 (Pym 49, 2932). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Lamed, .Bet],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Samekh, .Lamed],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 49 ∧ verseTotal .Hebrew v1_103 = 2932 := ⟨rfl, rfl⟩

/-- Judges 18:21 (Pym 44, 2362). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.He, .Tet, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Qof, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Bet, .Vav, .Dalet, .He],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 44 ∧ verseTotal .Hebrew v1_104 = 2362 := ⟨rfl, rfl⟩

/-- Judges 18:22 (Pym 63, 4259). -/
def v1_105 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.He, .Resh, .Het, .Yod, .Qof, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .He],
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Mem, .Yod, .Kaf, .He],
    [.Nun, .Zayin, .Ayin, .Qof, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Yod, .Qof, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 63 ∧ verseTotal .Hebrew v1_105 = 4259 := ⟨rfl, rfl⟩

/-- Judges 18:23 (Pym 45, 1859). -/
def v1_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Mem, .Yod, .Kaf, .He],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Zayin, .Ayin, .Qof, .Tav]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 45 ∧ verseTotal .Hebrew v1_106 = 1859 := ⟨rfl, rfl⟩

/-- Judges 18:24 (Pym 61, 4539). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Tav, .Lamed, .Kaf, .Vav],
    [.Vav, .Mem, .He],
    [.Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Mem, .He],
    [.Zayin, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Mem, .He],
    [.Lamed, .KafFinal]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 61 ∧ verseTotal .Hebrew v1_107 = 4539 := ⟨rfl, rfl⟩

/-- Judges 18:25 (Pym 68, 4901). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Pe, .Gimel, .Ayin, .Vav],
    [.Bet, .Kaf, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Resh, .Yod],
    [.Nun, .Pe, .Shin],
    [.Vav, .Alef, .Samekh, .Pe, .Tav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Nun, .Pe, .Shin],
    [.Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 68 ∧ verseTotal .Hebrew v1_108 = 4901 := ⟨rfl, rfl⟩

/-- Judges 18:26 (Pym 51, 2068). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Lamed, .Dalet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Yod, .Kaf, .He],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 51 ∧ verseTotal .Hebrew v1_109 = 2068 := ⟨rfl, rfl⟩

/-- Judges 18:27 (Pym 84, 6105). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Lamed, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Yod, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Lamed, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Shin, .Qof, .Tet],
    [.Vav, .Bet, .Tet, .Het],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 84 ∧ verseTotal .Hebrew v1_110 = 6105 := ⟨rfl, rfl⟩

/-- Judges 18:28 (Pym 76, 3789). -/
def v1_111 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed],
    [.Kaf, .Yod],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.He, .Yod, .Alef],
    [.Mem, .Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Yod, .Alef],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Resh, .Het, .Vav, .Bet],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 76 ∧ verseTotal .Hebrew v1_111 = 3789 := ⟨rfl, rfl⟩

/-- Judges 18:29 (Pym 57, 4212). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Dalet, .NunFinal],
    [.Bet, .Shin, .MemFinal],
    [.Dalet, .NunFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Lamed, .Dalet],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Yod, .Shin],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Resh, .Alef, .Shin, .Nun, .He]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 57 ∧ verseTotal .Hebrew v1_112 = 4212 := ⟨rfl, rfl⟩

/-- Judges 18:30 (Pym 76, 4015). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Yod, .Mem, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Gimel, .Resh, .Shin, .MemFinal],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.He, .Yod, .Vav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tet],
    [.He, .Dalet, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 76 ∧ verseTotal .Hebrew v1_113 = 4015 := ⟨rfl, rfl⟩

/-- Judges 18:31 (Pym 46, 3340). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Samekh, .Lamed],
    [.Mem, .Yod, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Yod, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Lamed, .He]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 46 ∧ verseTotal .Hebrew v1_114 = 3340 := ⟨rfl, rfl⟩

/-- Judges 19:1 (Pym 76, 4101). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Vav, .Yod],
    [.Gimel, .Resh],
    [.Bet, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Lamed, .Vav],
    [.Alef, .Shin, .He],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 76 ∧ verseTotal .Hebrew v1_115 = 4101 := ⟨rfl, rfl⟩

/-- Judges 19:2 (Pym 65, 4429). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Zayin, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin, .Vav],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Mem, .Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 65 ∧ verseTotal .Hebrew v1_116 = 4429 := ⟨rfl, rfl⟩

/-- Judges 19:3 (Pym 88, 4906). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Yod, .Shin, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .He],
    [.Lamed, .He, .Shin, .Yod, .Bet, .Vav],
    [.Vav, .Nun, .Ayin, .Resh, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Tsadi, .Mem, .Dalet],
    [.Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Bet, .Yod, .Alef, .He, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Yod, .Resh, .Alef, .He, .Vav],
    [.Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 88 ∧ verseTotal .Hebrew v1_117 = 4906 := ⟨rfl, rfl⟩

/-- Judges 19:4 (Pym 53, 4048). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Bet, .Vav],
    [.Het, .Tav, .Nun, .Vav],
    [.Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 53 ∧ verseTotal .Hebrew v1_118 = 4048 := ⟨rfl, rfl⟩

/-- Judges 19:5 (Pym 71, 4228). -/
def v1_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Alef, .Lamed],
    [.Het, .Tav, .Nun, .Vav],
    [.Samekh, .Ayin, .Dalet],
    [.Lamed, .Bet, .KafFinal],
    [.Pe, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Het, .Resh],
    [.Tav, .Lamed, .Kaf, .Vav]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 71 ∧ verseTotal .Hebrew v1_119 = 4228 := ⟨rfl, rfl⟩

/-- Judges 19:6 (Pym 61, 2767). -/
def v1_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Vav, .Alef, .Lamed],
    [.Nun, .Alef],
    [.Vav, .Lamed, .Yod, .NunFinal],
    [.Vav, .Yod, .Tet, .Bet],
    [.Lamed, .Bet, .KafFinal]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 61 ∧ verseTotal .Hebrew v1_120 = 2767 := ⟨rfl, rfl⟩

/-- Judges 19:7 (Pym 33, 2564). -/
def v1_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Vav, .Yod, .Pe, .Tsadi, .Resh],
    [.Bet, .Vav],
    [.Het, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Lamed, .NunFinal],
    [.Shin, .MemFinal]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 33 ∧ verseTotal .Hebrew v1_121 = 2564 := ⟨rfl, rfl⟩

/-- Judges 19:8 (Pym 74, 4015). -/
def v1_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Samekh, .Ayin, .Dalet],
    [.Nun, .Alef],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .He, .Tav, .Mem, .He, .Mem, .He, .Vav],
    [.Ayin, .Dalet],
    [.Nun, .Tet, .Vav, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 74 ∧ verseTotal .Hebrew v1_122 = 4015 := ⟨rfl, rfl⟩

/-- Judges 19:9 (Pym 119, 6508). -/
def v1_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.He, .Vav, .Alef],
    [.Vav, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Vav],
    [.Vav, .Nun, .Ayin, .Resh, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Het, .Tav, .Nun, .Vav],
    [.Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Resh, .Pe, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Resh, .Bet],
    [.Lamed, .Yod, .Nun, .Vav],
    [.Nun, .Alef],
    [.He, .Nun, .He],
    [.Het, .Nun, .Vav, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .NunFinal],
    [.Pe, .He],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .He, .Shin, .Kaf, .Mem, .Tav, .MemFinal],
    [.Mem, .Het, .Resh],
    [.Lamed, .Dalet, .Resh, .Kaf, .Kaf, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Lamed, .Alef, .He, .Lamed, .KafFinal]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 119 ∧ verseTotal .Hebrew v1_123 = 6508 := ⟨rfl, rfl⟩

/-- Judges 19:10 (Pym 73, 3027). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Nun, .Kaf, .Het],
    [.Yod, .Bet, .Vav, .Samekh],
    [.He, .Yod, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Tsadi, .Mem, .Dalet],
    [.Het, .Mem, .Vav, .Resh, .Yod, .MemFinal],
    [.Het, .Bet, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 73 ∧ verseTotal .Hebrew v1_124 = 3027 := ⟨rfl, rfl⟩

/-- Judges 19:11 (Pym 67, 2636). -/
def v1_125 : VerseOf .Hebrew := [
    [.He, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Bet, .Vav, .Samekh],
    [.Vav, .He, .Yod, .Vav, .MemFinal],
    [.Resh, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Vav, .Nun, .Samekh, .Vav, .Resh, .He],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Nun, .Lamed, .Yod, .NunFinal],
    [.Bet, .He]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 67 ∧ verseTotal .Hebrew v1_125 = 2636 := ⟨rfl, rfl⟩

/-- Judges 19:12 (Pym 58, 3036). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Nun, .Kaf, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .He],
    [.Vav, .Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Ayin, .He]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 58 ∧ verseTotal .Hebrew v1_126 = 3036 := ⟨rfl, rfl⟩

/-- Judges 19:13 (Pym 43, 2060). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Ayin, .Resh, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Nun, .Qof, .Resh, .Bet, .He],
    [.Bet, .Alef, .Het, .Dalet],
    [.He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Nun, .Vav],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Alef, .Vav],
    [.Bet, .Resh, .Mem, .He]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 43 ∧ verseTotal .Hebrew v1_127 = 2060 := ⟨rfl, rfl⟩

/-- Judges 19:14 (Pym 39, 2384). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Tav, .Bet, .Alef],
    [.Lamed, .He, .MemFinal],
    [.He, .Shin, .Mem, .Shin],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 39 ∧ verseTotal .Hebrew v1_128 = 2384 := ⟨rfl, rfl⟩

/-- Judges 19:15 (Pym 61, 3243). -/
def v1_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Lamed, .Vav, .NunFinal],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Resh, .Het, .Vav, .Bet],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Samekh, .PeFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Lamed, .Lamed, .Vav, .NunFinal]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 61 ∧ verseTotal .Hebrew v1_129 = 3243 := ⟨rfl, rfl⟩

/-- Judges 19:16 (Pym 71, 3667). -/
def v1_130 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Alef],
    [.Mem, .NunFinal],
    [.Mem, .Ayin, .Shin, .He, .Vav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Mem, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Gimel, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Mem, .Yod, .Nun, .Yod]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 71 ∧ verseTotal .Hebrew v1_130 = 3667 := ⟨rfl, rfl⟩

/-- Judges 19:17 (Pym 59, 3865). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Alef, .Resh, .Het],
    [.Bet, .Resh, .Het, .Bet],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .Qof, .NunFinal],
    [.Alef, .Nun, .He],
    [.Tav, .Lamed, .KafFinal],
    [.Vav, .Mem, .Alef, .Yod, .NunFinal],
    [.Tav, .Bet, .Vav, .Alef]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 59 ∧ verseTotal .Hebrew v1_131 = 3865 := ⟨rfl, rfl⟩

/-- Judges 19:18 (Pym 105, 6022). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.Yod, .Resh, .Kaf, .Tav, .Yod],
    [.He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Alef, .Lamed, .KafFinal],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Nun, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Samekh, .PeFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav, .He]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 105 ∧ verseTotal .Hebrew v1_132 = 6022 := ⟨rfl, rfl⟩

/-- Judges 19:19 (Pym 68, 3644). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Tav, .Bet, .NunFinal],
    [.Gimel, .MemFinal],
    [.Mem, .Samekh, .Pe, .Vav, .Alef],
    [.Yod, .Shin],
    [.Lamed, .Het, .Mem, .Vav, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Yod, .Shin],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .Lamed, .Nun, .Ayin, .Resh],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Samekh, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 68 ∧ verseTotal .Hebrew v1_133 = 3644 := ⟨rfl, rfl⟩

/-- Judges 19:20 (Pym 44, 2984). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .Qof, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Resh, .Qof],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Samekh, .Vav, .Resh, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Qof],
    [.Bet, .Resh, .Het, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .NunFinal]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 44 ∧ verseTotal .Hebrew v1_134 = 2984 := ⟨rfl, rfl⟩

/-- Judges 19:21 (Pym 47, 2279). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He, .Vav],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Bet, .Vav, .Lamed],
    [.Lamed, .Het, .Mem, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Het, .Tsadi, .Vav],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 47 ∧ verseTotal .Hebrew v1_135 = 2279 := ⟨rfl, rfl⟩

/-- Judges 19:22 (Pym 116, 7604). -/
def v1_136 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Mem, .Yod, .Tet, .Yod, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Nun, .Samekh, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Tav, .Dalet, .Pe, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Lamed, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .Qof, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Vav, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Nun, .Dalet, .Ayin, .Nun, .Vav]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 116 ∧ verseTotal .Hebrew v1_136 = 7604 := ⟨rfl, rfl⟩

/-- Judges 19:23 (Pym 81, 5391). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 81 ∧ verseTotal .Hebrew v1_137 = 5391 := ⟨rfl, rfl⟩

/-- Judges 19:24 (Pym 84, 5113). -/
def v1_138 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Bet, .Tav, .Yod],
    [.He, .Bet, .Tav, .Vav, .Lamed, .He],
    [.Vav, .Pe, .Yod, .Lamed, .Gimel, .Shin, .He, .Vav],
    [.Alef, .Vav, .Tsadi, .Yod, .Alef, .He],
    [.Nun, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Ayin, .Nun, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.He, .Nun, .Bet, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 84 ∧ verseTotal .Hebrew v1_138 = 5113 := ⟨rfl, rfl⟩

/-- Judges 19:25 (Pym 94, 5072). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.He, .Alef, .Yod, .Shin],
    [.Bet, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Het, .Vav, .TsadiFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Yod, .Tav, .Ayin, .Lamed, .Lamed, .Vav],
    [.Bet, .He],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav, .He],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Shin, .Het, .Resh]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 94 ∧ verseTotal .Hebrew v1_139 = 5072 := ⟨rfl, rfl⟩

/-- Judges 19:26 (Pym 48, 4528). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Vav, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Vav, .Nun, .Yod, .He],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Alef, .Vav, .Resh]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 48 ∧ verseTotal .Hebrew v1_140 = 4528 := ⟨rfl, rfl⟩

/-- Judges 19:27 (Pym 75, 5689). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .He, .Nun, .He],
    [.He, .Alef, .Shin, .He],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin, .Vav],
    [.Nun, .Pe, .Lamed, .Tav],
    [.Pe, .Tav, .Het],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Dalet, .Yod, .He],
    [.Ayin, .Lamed],
    [.He, .Samekh, .PeFinal]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 75 ∧ verseTotal .Hebrew v1_141 = 5689 := ⟨rfl, rfl⟩

/-- Judges 19:28 (Pym 54, 2004). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Qof, .Vav, .Mem, .Yod],
    [.Vav, .Nun, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Nun, .He],
    [.Vav, .Yod, .Qof, .Het, .He],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 54 ∧ verseTotal .Hebrew v1_142 = 2004 := ⟨rfl, rfl⟩

/-- Judges 19:29 (Pym 77, 5276). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Mem, .Alef, .Kaf, .Lamed, .Tav],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Bet, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Vav],
    [.Vav, .Yod, .Nun, .Tav, .Het, .He],
    [.Lamed, .Ayin, .Tsadi, .Mem, .Yod, .He],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Tav, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .He],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 77 ∧ verseTotal .Hebrew v1_143 = 5276 := ⟨rfl, rfl⟩

/-- Judges 19:30 (Pym 87, 5199). -/
def v1_144 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Resh, .Alef, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Nun, .He, .Yod, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Resh, .Alef, .Tav, .He],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Lamed, .Mem, .Yod, .Vav, .MemFinal],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Ayin, .Tsadi, .Vav],
    [.Vav, .Dalet, .Bet, .Resh, .Vav]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 87 ∧ verseTotal .Hebrew v1_144 = 5199 := ⟨rfl, rfl⟩

/-- Judges 20:1 (Pym 64, 3200). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .Qof, .He, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Mem, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 64 ∧ verseTotal .Hebrew v1_145 = 3200 := ⟨rfl, rfl⟩

/-- Judges 20:2 (Pym 63, 4480). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Pe, .Nun, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Qof, .He, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 63 ∧ verseTotal .Hebrew v1_146 = 4480 := ⟨rfl, rfl⟩

/-- Judges 20:3 (Pym 67, 3882). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Yod, .Kaf, .He],
    [.Nun, .He, .Yod, .Tav, .He],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 67 ∧ verseTotal .Hebrew v1_147 = 3882 := ⟨rfl, rfl⟩

/-- Judges 20:4 (Pym 63, 3937). -/
def v1_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Lamed, .Vav, .Yod],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Shin, .He],
    [.He, .Nun, .Resh, .Tsadi, .Het, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Bet, .Ayin, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Alef, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod],
    [.Lamed, .Lamed, .Vav, .NunFinal]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 63 ∧ verseTotal .Hebrew v1_148 = 3937 := ⟨rfl, rfl⟩

/-- Judges 20:5 (Pym 62, 4073). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Alef, .Vav, .Tav, .Yod],
    [.Dalet, .Mem, .Vav],
    [.Lamed, .He, .Resh, .Gimel],
    [.Vav, .Alef, .Tav],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod],
    [.Ayin, .Nun, .Vav],
    [.Vav, .Tav, .Mem, .Tav]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 62 ∧ verseTotal .Hebrew v1_149 = 4073 := ⟨rfl, rfl⟩

/-- Judges 20:6 (Pym 57, 3761). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Zayin],
    [.Bet, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod],
    [.Vav, .Alef, .Nun, .Tav, .Het, .He],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Dalet, .He],
    [.Nun, .Het, .Lamed, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Zayin, .Mem, .He],
    [.Vav, .Nun, .Bet, .Lamed, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 57 ∧ verseTotal .Hebrew v1_150 = 3761 := ⟨rfl, rfl⟩

/-- Judges 20:7 (Pym 31, 1328). -/
def v1_151 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Bet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Ayin, .Tsadi, .He],
    [.He, .Lamed, .MemFinal]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 31 ∧ verseTotal .Hebrew v1_151 = 1328 := ⟨rfl, rfl⟩

/-- Judges 20:8 (Pym 48, 2562). -/
def v1_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Samekh, .Vav, .Resh],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 48 ∧ verseTotal .Hebrew v1_152 = 2562 := ⟨rfl, rfl⟩

/-- Judges 20:9 (Pym 31, 2096). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .Gimel, .Bet, .Ayin, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 31 ∧ verseTotal .Hebrew v1_153 = 2096 := ⟨rfl, rfl⟩

/-- Judges 20:10 (Pym 97, 6243). -/
def v1_154 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Nun, .Vav],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Alef, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Alef, .He],
    [.Lamed, .Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Lamed, .Resh, .Bet, .Bet, .He],
    [.Lamed, .Qof, .Het, .Tav],
    [.Tsadi, .Dalet, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Bet, .Vav, .Alef, .MemFinal],
    [.Lamed, .Gimel, .Bet, .Ayin],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Nun, .Bet, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 97 ∧ verseTotal .Hebrew v1_154 = 6243 := ⟨rfl, rfl⟩

/-- Judges 20:11 (Pym 33, 1979). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Het, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 33 ∧ verseTotal .Hebrew v1_155 = 1979 := ⟨rfl, rfl⟩

/-- Judges 20:12 (Pym 57, 4190). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .He, .Yod, .Tav, .He],
    [.Bet, .Kaf, .MemFinal]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 57 ∧ verseTotal .Hebrew v1_156 = 4190 := ⟨rfl, rfl⟩

/-- Judges 20:13 (Pym 84, 5709). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Vav, .Nun, .Mem, .Yod, .Tav, .MemFinal],
    [.Vav, .Nun, .Bet, .Ayin, .Resh, .He],
    [.Resh, .Ayin, .He],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Vav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 84 ∧ verseTotal .Hebrew v1_157 = 5709 := ⟨rfl, rfl⟩

/-- Judges 20:14 (Pym 47, 2664). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Gimel, .Bet, .Ayin, .Tav, .He],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 47 ∧ verseTotal .Hebrew v1_158 = 2664 := ⟨rfl, rfl⟩

/-- Judges 20:15 (Pym 83, 5957). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Qof, .Dalet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Yod, .Shin, .Bet, .Yod],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.He, .Tav, .Pe, .Qof, .Dalet, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Vav, .Resh]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 83 ∧ verseTotal .Hebrew v1_159 = 5957 := ⟨rfl, rfl⟩

/-- Judges 20:16 (Pym 58, 2901). -/
def v1_160 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Vav, .Resh],
    [.Alef, .Tet, .Resh],
    [.Yod, .Dalet],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .He],
    [.Qof, .Lamed, .Ayin],
    [.Bet, .Alef, .Bet, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Shin, .Ayin, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Tet, .Alef]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 58 ∧ verseTotal .Hebrew v1_160 = 2901 := ⟨rfl, rfl⟩

/-- Judges 20:17 (Pym 56, 3939). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Tav, .Pe, .Qof, .Dalet, .Vav],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet],
    [.Kaf, .Lamed],
    [.Zayin, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 56 ∧ verseTotal .Hebrew v1_161 = 3939 := ⟨rfl, rfl⟩

/-- Judges 20:18 (Pym 90, 3965). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod],
    [.Yod, .Ayin, .Lamed, .He],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Tav, .Het, .Lamed, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Tav, .Het, .Lamed, .He]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 90 ∧ verseTotal .Hebrew v1_162 = 3965 := ⟨rfl, rfl⟩

/-- Judges 20:19 (Pym 30, 1340). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .He]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 30 ∧ verseTotal .Hebrew v1_163 = 1340 := ⟨rfl, rfl⟩

/-- Judges 20:20 (Pym 54, 3218). -/
def v1_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .He]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 54 ∧ verseTotal .Hebrew v1_164 = 3218 := ⟨rfl, rfl⟩

/-- Judges 20:21 (Pym 61, 3604). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Vav, .Yod, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 61 ∧ verseTotal .Hebrew v1_165 = 3604 := ⟨rfl, rfl⟩

/-- Judges 20:22 (Pym 55, 4048). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Samekh, .Pe, .Vav],
    [.Lamed, .Ayin, .Resh, .KafFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Resh, .Kaf, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 55 ∧ verseTotal .Hebrew v1_166 = 4048 := ⟨rfl, rfl⟩

/-- Judges 20:23 (Pym 92, 3795). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .Gimel, .Shin, .Tav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 92 ∧ verseTotal .Hebrew v1_167 = 3795 := ⟨rfl, rfl⟩

/-- Judges 20:24 (Pym 32, 1595). -/
def v1_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 32 ∧ verseTotal .Hebrew v1_168 = 1595 := ⟨rfl, rfl⟩

/-- Judges 20:25 (Pym 78, 5847). -/
def v1_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Mem, .Nun, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Shin, .Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 78 ∧ verseTotal .Hebrew v1_169 = 5847 := ⟨rfl, rfl⟩

/-- Judges 20:26 (Pym 94, 4152). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tsadi, .Vav, .Mem, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 94 ∧ verseTotal .Hebrew v1_170 = 4152 := ⟨rfl, rfl⟩

/-- Judges 20:27 (Pym 44, 2442). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 44 ∧ verseTotal .Hebrew v1_171 = 2442 := ⟨rfl, rfl⟩

/-- Judges 20:28 (Pym 102, 4138). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Het, .Dalet, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Het, .Resh],
    [.Alef, .Tav, .Nun, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 102 ∧ verseTotal .Hebrew v1_172 = 4138 := ⟨rfl, rfl⟩

/-- Judges 20:29 (Pym 25, 1340). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 25 ∧ verseTotal .Hebrew v1_173 = 1340 := ⟨rfl, rfl⟩

/-- Judges 20:30 (Pym 54, 2513). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Kaf, .Pe, .Ayin, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 54 ∧ verseTotal .Hebrew v1_174 = 2513 := ⟨rfl, rfl⟩

/-- Judges 20:31 (Pym 107, 8061). -/
def v1_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Tav, .Qof, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Het, .Lamed, .Vav],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Mem, .He, .Ayin, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Pe, .Ayin, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.Bet, .Mem, .Samekh, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Tav],
    [.Ayin, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Het, .Tav],
    [.Gimel, .Bet, .Ayin, .Tav, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Kaf, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 107 ∧ verseTotal .Hebrew v1_175 = 8061 := ⟨rfl, rfl⟩

/-- Judges 20:32 (Pym 73, 4100). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Nun, .Gimel, .Pe, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Mem, .Resh, .Vav],
    [.Nun, .Nun, .Vav, .Samekh, .He],
    [.Vav, .Nun, .Tav, .Qof, .Nun, .He, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Samekh, .Lamed, .Vav, .Tav]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 73 ∧ verseTotal .Hebrew v1_176 = 4100 := ⟨rfl, rfl⟩

/-- Judges 20:33 (Pym 59, 3809). -/
def v1_177 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Mem, .Vav],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Tav, .Mem, .Resh],
    [.Vav, .Alef, .Resh, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Gimel, .Yod, .Het],
    [.Mem, .Mem, .Qof, .Mem, .Vav],
    [.Mem, .Mem, .Ayin, .Resh, .He],
    [.Gimel, .Bet, .Ayin]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 59 ∧ verseTotal .Hebrew v1_177 = 3809 := ⟨rfl, rfl⟩

/-- Judges 20:34 (Pym 73, 3846). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Lamed, .Gimel, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Vav, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Kaf, .Bet, .Dalet, .He],
    [.Vav, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Ayin, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Resh, .Ayin, .He]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 73 ∧ verseTotal .Hebrew v1_178 = 3846 := ⟨rfl, rfl⟩

/-- Judges 20:35 (Pym 84, 5120). -/
def v1_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 84 ∧ verseTotal .Hebrew v1_179 = 5120 := ⟨rfl, rfl⟩

/-- Judges 20:36 (Pym 67, 3555). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Pe, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Bet, .Tet, .Het, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Vav],
    [.Alef, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .He]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 67 ∧ verseTotal .Hebrew v1_180 = 3555 := ⟨rfl, rfl⟩

/-- Judges 20:37 (Pym 49, 2756). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .Bet],
    [.He, .Het, .Yod, .Shin, .Vav],
    [.Vav, .Yod, .Pe, .Shin, .Tet, .Vav],
    [.Alef, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Vav, .Yod, .Mem, .Shin, .KafFinal],
    [.He, .Alef, .Resh, .Bet],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 49 ∧ verseTotal .Hebrew v1_181 = 2756 := ⟨rfl, rfl⟩

/-- Judges 20:38 (Pym 48, 3680). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Vav, .Ayin, .Dalet],
    [.He, .Yod, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .Bet],
    [.He, .Resh, .Bet],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav, .MemFinal],
    [.Mem, .Shin, .Alef, .Tav],
    [.He, .Ayin, .Shin, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 48 ∧ verseTotal .Hebrew v1_182 = 3680 := ⟨rfl, rfl⟩

/-- Judges 20:39 (Pym 92, 5255). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.He, .Het, .Lamed],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .KafFinal],
    [.Nun, .Gimel, .Vav, .PeFinal],
    [.Nun, .Gimel, .PeFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Resh, .Alef, .Shin, .Nun, .He]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 92 ∧ verseTotal .Hebrew v1_183 = 5255 := ⟨rfl, rfl⟩

/-- Judges 20:40 (Pym 63, 3720). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Shin, .Alef, .Tav],
    [.He, .Het, .Lamed, .He],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Ayin, .Mem, .Vav, .Dalet],
    [.Ayin, .Shin, .NunFinal],
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Lamed, .He],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Shin, .Mem, .Yod, .Mem, .He]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 63 ∧ verseTotal .Hebrew v1_184 = 3720 := ⟨rfl, rfl⟩

/-- Judges 20:41 (Pym 44, 2269). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Pe, .KafFinal],
    [.Vav, .Yod, .Bet, .He, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Ayin, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Resh, .Ayin, .He]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 44 ∧ verseTotal .Hebrew v1_185 = 2269 := ⟨rfl, rfl⟩

/-- Judges 20:42 (Pym 68, 4873). -/
def v1_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Dalet, .Bet, .Yod, .Qof, .Tav, .He, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Mem, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Het, .Yod, .Tav, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .Vav]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 68 ∧ verseTotal .Hebrew v1_186 = 4873 := ⟨rfl, rfl⟩

/-- Judges 20:43 (Pym 48, 3020). -/
def v1_187 : VerseOf .Hebrew := [
    [.Kaf, .Tav, .Resh, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.He, .Resh, .Dalet, .Yod, .Pe, .He, .Vav],
    [.Mem, .Nun, .Vav, .Het, .He],
    [.He, .Dalet, .Resh, .Yod, .Kaf, .He, .Vav],
    [.Ayin, .Dalet],
    [.Nun, .Kaf, .Het],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 48 ∧ verseTotal .Hebrew v1_187 = 3020 := ⟨rfl, rfl⟩

/-- Judges 20:44 (Pym 38, 2607). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Mem, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 38 ∧ verseTotal .Hebrew v1_188 = 2607 := ⟨rfl, rfl⟩

/-- Judges 20:45 (Pym 85, 4151). -/
def v1_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Lamed],
    [.Samekh, .Lamed, .Ayin],
    [.He, .Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Lamed, .He, .Vav],
    [.Bet, .Mem, .Samekh, .Lamed, .Vav, .Tav],
    [.Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Dalet, .Bet, .Yod, .Qof, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Gimel, .Dalet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 85 ∧ verseTotal .Hebrew v1_189 = 4151 := ⟨rfl, rfl⟩

/-- Judges 20:46 (Pym 62, 3480). -/
def v1_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 62 ∧ verseTotal .Hebrew v1_190 = 3480 := ⟨rfl, rfl⟩

/-- Judges 20:47 (Pym 58, 3812). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Lamed],
    [.Samekh, .Lamed, .Ayin],
    [.He, .Resh, .Mem, .Vav, .NunFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Samekh, .Lamed, .Ayin],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 58 ∧ verseTotal .Hebrew v1_191 = 3812 := ⟨rfl, rfl⟩

/-- Judges 20:48 (Pym 78, 4716). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Mem, .Tav, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Het, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 78 ∧ verseTotal .Hebrew v1_192 = 4716 := ⟨rfl, rfl⟩

/-- Judges 21:1 (Pym 47, 3632). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Bet, .Mem, .Tsadi, .Pe, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Mem, .Mem, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Tav, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 47 ∧ verseTotal .Hebrew v1_193 = 3632 := ⟨rfl, rfl⟩

/-- Judges 21:2 (Pym 56, 2471). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Bet, .Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 56 ∧ verseTotal .Hebrew v1_194 = 2471 := ⟨rfl, rfl⟩

/-- Judges 21:3 (Pym 56, 3507). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Pe, .Qof, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Bet, .Tet],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 56 ∧ verseTotal .Hebrew v1_195 = 3507 := ⟨rfl, rfl⟩

/-- Judges 21:4 (Pym 45, 2751). -/
def v1_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 45 ∧ verseTotal .Hebrew v1_196 = 2751 := ⟨rfl, rfl⟩

/-- Judges 21:5 (Pym 95, 5707). -/
def v1_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .He],
    [.Bet, .Qof, .He, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Shin, .Bet, .Vav, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 95 ∧ verseTotal .Hebrew v1_197 = 5707 := ⟨rfl, rfl⟩

/-- Judges 21:6 (Pym 51, 2287). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het, .Mem, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Gimel, .Dalet, .Ayin],
    [.He, .Yod, .Vav, .MemFinal],
    [.Shin, .Bet, .Tet],
    [.Alef, .Het, .Dalet],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 51 ∧ verseTotal .Hebrew v1_198 = 2287 := ⟨rfl, rfl⟩

/-- Judges 21:7 (Pym 61, 4679). -/
def v1_199 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Shin, .Bet, .Ayin, .Nun, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Bet, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 61 ∧ verseTotal .Hebrew v1_199 = 4679 := ⟨rfl, rfl⟩

/-- Judges 21:8 (Pym 73, 3332). -/
def v1_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Yod],
    [.Alef, .Het, .Dalet],
    [.Mem, .Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Mem, .Yod, .Bet, .Yod, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.He, .Qof, .He, .Lamed]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 73 ∧ verseTotal .Hebrew v1_200 = 3332 := ⟨rfl, rfl⟩

/-- Judges 21:9 (Pym 34, 2280). -/
def v1_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Qof, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Bet, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 34 ∧ verseTotal .Hebrew v1_201 = 2280 := ⟨rfl, rfl⟩

/-- Judges 21:10 (Pym 85, 5693). -/
def v1_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Dalet, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Vav, .Yod, .Tsadi, .Vav, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .He, .Kaf, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Bet, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Tet, .PeFinal]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 85 ∧ verseTotal .Hebrew v1_202 = 5693 := ⟨rfl, rfl⟩

/-- Judges 21:11 (Pym 42, 3882). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Mem, .Shin, .Kaf, .Bet],
    [.Zayin, .Kaf, .Resh],
    [.Tav, .Het, .Resh, .Yod, .Mem, .Vav]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 42 ∧ verseTotal .Hebrew v1_203 = 3882 := ⟨rfl, rfl⟩

/-- Judges 21:12 (Pym 88, 5929). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Mem, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Bet, .Yod, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Nun, .Ayin, .Resh, .He],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .He],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Mem, .Shin, .Kaf, .Bet],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Shin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 88 ∧ verseTotal .Hebrew v1_204 = 5929 := ⟨rfl, rfl⟩

/-- Judges 21:13 (Pym 52, 2700). -/
def v1_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Samekh, .Lamed, .Ayin],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 52 ∧ verseTotal .Hebrew v1_205 = 2700 := ⟨rfl, rfl⟩

/-- Judges 21:14 (Pym 58, 3578). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Yod, .Vav],
    [.Mem, .Nun, .Shin, .Yod],
    [.Yod, .Bet, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .NunFinal]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 58 ∧ verseTotal .Hebrew v1_206 = 3578 := ⟨rfl, rfl⟩

/-- Judges 21:15 (Pym 35, 2066). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .MemFinal],
    [.Nun, .Het, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Resh, .TsadiFinal],
    [.Bet, .Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 35 ∧ verseTotal .Hebrew v1_207 = 2066 := ⟨rfl, rfl⟩

/-- Judges 21:16 (Pym 48, 3077). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Mem, .Dalet, .He],
    [.Mem, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Shin, .He]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 48 ∧ verseTotal .Hebrew v1_208 = 3077 := ⟨rfl, rfl⟩

/-- Judges 21:17 (Pym 37, 2481). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Resh, .Shin, .Tav],
    [.Pe, .Lamed, .Yod, .Tet, .He],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Het, .He],
    [.Shin, .Bet, .Tet],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 37 ∧ verseTotal .Hebrew v1_209 = 2481 := ⟨rfl, rfl⟩

/-- Judges 21:18 (Pym 65, 4854). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Vav, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 65 ∧ verseTotal .Hebrew v1_210 = 4854 := ⟨rfl, rfl⟩

/-- Judges 21:19 (Pym 83, 4440). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Nun, .He],
    [.Het, .Gimel],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Lamed, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Pe, .Vav, .Nun, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.He, .Shin, .Mem, .Shin],
    [.Lamed, .Mem, .Samekh, .Lamed, .He],
    [.He, .Ayin, .Lamed, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Shin, .Kaf, .Mem, .He],
    [.Vav, .Mem, .Nun, .Gimel, .Bet],
    [.Lamed, .Lamed, .Bet, .Vav, .Nun, .He]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 83 ∧ verseTotal .Hebrew v1_211 = 4440 := ⟨rfl, rfl⟩

/-- Judges 21:20 (Pym 33, 2015). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Resh, .Bet, .Tav, .MemFinal],
    [.Bet, .Kaf, .Resh, .Mem, .Yod, .MemFinal]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 33 ∧ verseTotal .Hebrew v1_212 = 2015 := ⟨rfl, rfl⟩

/-- Judges 21:21 (Pym 87, 6626). -/
def v1_213 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Vav, .Tav],
    [.Shin, .Yod, .Lamed, .Vav],
    [.Lamed, .Het, .Vav, .Lamed],
    [.Bet, .Mem, .Het, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Tet, .Pe, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Tav, .Vav],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Shin, .Yod, .Lamed, .Vav],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 87 ∧ verseTotal .Hebrew v1_213 = 6626 := ⟨rfl, rfl⟩

/-- Judges 21:22 (Pym 95, 5988). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Alef, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Vav],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Het, .Nun, .Vav, .Nun, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Tav, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Tav, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Ayin, .Tav],
    [.Tav, .Alef, .Shin, .Mem, .Vav]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 95 ∧ verseTotal .Hebrew v1_214 = 5988 := ⟨rfl, rfl⟩

/-- Judges 21:23 (Pym 84, 5137). -/
def v1_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Het, .Lamed, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Zayin, .Lamed, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 84 ∧ verseTotal .Hebrew v1_215 = 5137 := ⟨rfl, rfl⟩

/-- Judges 21:24 (Pym 58, 4809). -/
def v1_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Shin, .Bet, .Tet, .Vav],
    [.Vav, .Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 58 ∧ verseTotal .Hebrew v1_216 = 4809 := ⟨rfl, rfl⟩

/-- Judges 21:25 (Pym 37, 2205). -/
def v1_217 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 37 ∧ verseTotal .Hebrew v1_217 = 2205 := ⟨rfl, rfl⟩
