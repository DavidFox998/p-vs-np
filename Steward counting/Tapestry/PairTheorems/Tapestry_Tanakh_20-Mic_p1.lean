/-!
# The Tapestry — Tanakh 20-Mic, part 1 of 1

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


/-- Micah 1:1 (Pym 71, 4427). -/
def v0_0 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Mem, .Yod, .Kaf, .He],
    [.He, .Mem, .Resh, .Shin, .Tav, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Alef, .Het, .Zayin],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 71 ∧ verseTotal .Hebrew v0_0 = 4427 := ⟨rfl, rfl⟩

/-- Micah 1:2 (Pym 56, 2334). -/
def v0_1 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.He, .Qof, .Shin, .Yod, .Bet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Alef, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Dalet],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .He, .Yod, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 56 ∧ verseTotal .Hebrew v0_1 = 2334 := ⟨rfl, rfl⟩

/-- Micah 1:3 (Pym 36, 1748). -/
def v0_2 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Mem, .Vav, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 36 ∧ verseTotal .Hebrew v0_2 = 1748 := ⟨rfl, rfl⟩

/-- Micah 1:4 (Pym 54, 3329). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Mem, .Samekh, .Vav],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Vav, .He, .Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.Yod, .Tav, .Bet, .Qof, .Ayin, .Vav],
    [.Kaf, .Dalet, .Vav, .Nun, .Gimel],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Alef, .Shin],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Mem, .Gimel, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Vav, .Resh, .Dalet]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 54 ∧ verseTotal .Hebrew v0_3 = 3329 := ⟨rfl, rfl⟩

/-- Micah 1:5 (Pym 68, 4959). -/
def v0_4 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Shin, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Bet, .Het, .Tet, .Alef, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod],
    [.Pe, .Shin, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.He, .Lamed, .Vav, .Alef],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Mem, .Yod],
    [.Bet, .Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 68 ∧ verseTotal .Hebrew v0_4 = 4959 := ⟨rfl, rfl⟩

/-- Micah 1:6 (Pym 49, 3064). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Mem, .Tet, .Ayin, .Yod],
    [.Kaf, .Resh, .MemFinal],
    [.Vav, .He, .Gimel, .Resh, .Tav, .Yod],
    [.Lamed, .Gimel, .Yod],
    [.Alef, .Bet, .Nun, .Yod, .He],
    [.Vav, .Yod, .Samekh, .Dalet, .Yod, .He],
    [.Alef, .Gimel, .Lamed, .He]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 49 ∧ verseTotal .Hebrew v0_5 = 3064 := ⟨rfl, rfl⟩

/-- Micah 1:7 (Pym 77, 4936). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Pe, .Samekh, .Yod, .Lamed, .Yod, .He],
    [.Yod, .Kaf, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Tav, .Nun, .Nun, .Yod, .He],
    [.Yod, .Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Tsadi, .Bet, .Yod, .He],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Tav, .Nun, .NunFinal],
    [.Zayin, .Vav, .Nun, .He],
    [.Qof, .Bet, .Tsadi, .He],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Tav, .Nun, .NunFinal],
    [.Zayin, .Vav, .Nun, .He],
    [.Yod, .Shin, .Vav, .Bet, .Vav]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 77 ∧ verseTotal .Hebrew v0_6 = 4936 := ⟨rfl, rfl⟩

/-- Micah 1:8 (Pym 57, 3240). -/
def v0_7 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Samekh, .Pe, .Dalet, .He],
    [.Vav, .Alef, .Yod, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Yod, .Lamed, .Kaf, .He],
    [.Shin, .Yod, .Lamed, .Lamed],
    [.Vav, .Ayin, .Resh, .Vav, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Mem, .Samekh, .Pe, .Dalet],
    [.Kaf, .Tav, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Lamed],
    [.Kaf, .Bet, .Nun, .Vav, .Tav],
    [.Yod, .Ayin, .Nun, .He]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 57 ∧ verseTotal .Hebrew v0_7 = 3240 := ⟨rfl, rfl⟩

/-- Micah 1:9 (Pym 44, 2562). -/
def v0_8 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Vav, .Shin, .He],
    [.Mem, .Kaf, .Vav, .Tav, .Yod, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef, .He],
    [.Ayin, .Dalet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Gimel, .Ayin],
    [.Ayin, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Ayin, .Dalet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 44 ∧ verseTotal .Hebrew v0_8 = 2562 := ⟨rfl, rfl⟩

/-- Micah 1:10 (Pym 38, 3720). -/
def v0_9 : VerseOf .Hebrew := [
    [.Bet, .Gimel, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Kaf, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Lamed, .Ayin, .Pe, .Resh, .He],
    [.Ayin, .Pe, .Resh],
    [.He, .Tav, .Pe, .Lamed, .Shin, .Tav, .Yod]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 38 ∧ verseTotal .Hebrew v0_9 = 3720 := ⟨rfl, rfl⟩

/-- Micah 1:11 (Pym 60, 5173). -/
def v0_10 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Shin, .Pe, .Yod, .Resh],
    [.Ayin, .Resh, .Yod, .He],
    [.Bet, .Shin, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Alef, .He],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Tsadi, .Alef, .Nun, .NunFinal],
    [.Mem, .Samekh, .Pe, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Tsadi, .Lamed],
    [.Yod, .Qof, .Het],
    [.Mem, .Kaf, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Tav, .Vav]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 60 ∧ verseTotal .Hebrew v0_10 = 5173 := ⟨rfl, rfl⟩

/-- Micah 1:12 (Pym 42, 3651). -/
def v0_11 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Lamed, .He],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Mem, .Resh, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Resh, .Ayin],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 42 ∧ verseTotal .Hebrew v0_11 = 3651 := ⟨rfl, rfl⟩

/-- Micah 1:13 (Pym 59, 5713). -/
def v0_12 : VerseOf .Hebrew := [
    [.Resh, .Tav, .MemFinal],
    [.He, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Lamed, .Resh, .Kaf, .Shin],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Het, .Tet, .Alef, .Tav],
    [.He, .Yod, .Alef],
    [.Lamed, .Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Bet, .KafFinal],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 59 ∧ verseTotal .Hebrew v0_12 = 5713 := ⟨rfl, rfl⟩

/-- Micah 1:14 (Pym 45, 3986). -/
def v0_13 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Tav, .Tav, .Nun, .Yod],
    [.Shin, .Lamed, .Vav, .Het, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Vav, .Resh, .Shin, .Tav],
    [.Gimel, .Tav],
    [.Bet, .Tav, .Yod],
    [.Alef, .Kaf, .Zayin, .Yod, .Bet],
    [.Lamed, .Alef, .Kaf, .Zayin, .Bet],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 45 ∧ verseTotal .Hebrew v0_13 = 3986 := ⟨rfl, rfl⟩

/-- Micah 1:15 (Pym 39, 2725). -/
def v0_14 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.He, .Yod, .Resh, .Shin],
    [.Alef, .Bet, .Yod],
    [.Lamed, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Mem, .Resh, .Shin, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Dalet, .Lamed, .MemFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 39 ∧ verseTotal .Hebrew v0_14 = 2725 := ⟨rfl, rfl⟩

/-- Micah 1:16 (Pym 42, 2757). -/
def v0_15 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Het, .Yod],
    [.Vav, .Gimel, .Zayin, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Tav, .Ayin, .Nun, .Vav, .Gimel, .Yod, .KafFinal],
    [.He, .Resh, .Het, .Bet, .Yod],
    [.Qof, .Resh, .Het, .Tav, .KafFinal],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Gimel, .Lamed, .Vav],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 42 ∧ verseTotal .Hebrew v0_15 = 2757 := ⟨rfl, rfl⟩

/-- Micah 2:1 (Pym 49, 3134). -/
def v0_16 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Het, .Shin, .Bet, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Pe, .Ayin, .Lamed, .Yod],
    [.Resh, .Ayin],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Vav, .Tav, .MemFinal],
    [.Bet, .Alef, .Vav, .Resh],
    [.He, .Bet, .Qof, .Resh],
    [.Yod, .Ayin, .Shin, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Lamed, .Alef, .Lamed],
    [.Yod, .Dalet, .MemFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 49 ∧ verseTotal .Hebrew v0_16 = 3134 := ⟨rfl, rfl⟩

/-- Micah 2:2 (Pym 47, 3575). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Dalet, .Vav],
    [.Shin, .Dalet, .Vav, .Tav],
    [.Vav, .Gimel, .Zayin, .Lamed, .Vav],
    [.Vav, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Vav, .Ayin, .Shin, .Qof, .Vav],
    [.Gimel, .Bet, .Resh],
    [.Vav, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 47 ∧ verseTotal .Hebrew v0_17 = 3575 := ⟨rfl, rfl⟩

/-- Micah 2:3 (Pym 76, 6013). -/
def v0_18 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Het, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Het, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Yod, .Shin, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Tsadi, .Vav, .Alef, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Resh, .Vav, .Mem, .He],
    [.Kaf, .Yod],
    [.Ayin, .Tav],
    [.Resh, .Ayin, .He],
    [.He, .Yod, .Alef]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 76 ∧ verseTotal .Hebrew v0_18 = 6013 := ⟨rfl, rfl⟩

/-- Micah 2:4 (Pym 75, 3899). -/
def v0_19 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Shin, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Shin, .Lamed],
    [.Vav, .Nun, .He, .He],
    [.Nun, .He, .Yod],
    [.Nun, .He, .Yod, .He],
    [.Alef, .Mem, .Resh],
    [.Shin, .Dalet, .Vav, .Dalet],
    [.Nun, .Shin, .Dalet, .Nun, .Vav],
    [.Het, .Lamed, .Qof],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Mem, .Yod, .Resh],
    [.Alef, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .Shin],
    [.Lamed, .Yod],
    [.Lamed, .Shin, .Vav, .Bet, .Bet],
    [.Shin, .Dalet, .Yod, .Nun, .Vav],
    [.Yod, .Het, .Lamed, .Qof]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 75 ∧ verseTotal .Hebrew v0_19 = 3899 := ⟨rfl, rfl⟩

/-- Micah 2:5 (Pym 32, 1055). -/
def v0_20 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Shin, .Lamed, .Yod, .KafFinal],
    [.Het, .Bet, .Lamed],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Bet, .Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 32 ∧ verseTotal .Hebrew v0_20 = 1055 := ⟨rfl, rfl⟩

/-- Micah 2:6 (Pym 32, 1493). -/
def v0_21 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tet, .Pe, .Vav],
    [.Yod, .Tet, .Yod, .Pe, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Tet, .Pe, .Vav],
    [.Lamed, .Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Gimel],
    [.Kaf, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 32 ∧ verseTotal .Hebrew v0_21 = 1493 := ⟨rfl, rfl⟩

/-- Micah 2:7 (Pym 58, 2735). -/
def v0_22 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Vav, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.He, .Qof, .Tsadi, .Resh],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Yod, .Shin, .Resh],
    [.He, .Vav, .Lamed, .KafFinal]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 58 ∧ verseTotal .Hebrew v0_22 = 2735 := ⟨rfl, rfl⟩

/-- Micah 2:8 (Pym 54, 3211). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Mem, .Vav, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Alef, .Vav, .Yod, .Bet],
    [.Yod, .Qof, .Vav, .Mem, .MemFinal],
    [.Mem, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Dalet, .Resh],
    [.Tav, .Pe, .Shin, .Tet, .Vav, .NunFinal],
    [.Mem, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Tet, .Het],
    [.Shin, .Vav, .Bet, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 54 ∧ verseTotal .Hebrew v0_23 = 3211 := ⟨rfl, rfl⟩

/-- Micah 2:9 (Pym 43, 3623). -/
def v0_24 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Tav, .Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Tav, .Ayin, .Nun, .Gimel, .Yod, .He],
    [.Mem, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Lamed, .Yod, .He],
    [.Tav, .Qof, .Het, .Vav],
    [.He, .Dalet, .Resh, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 43 ∧ verseTotal .Hebrew v0_24 = 3623 := ⟨rfl, rfl⟩

/-- Micah 2:10 (Pym 42, 1998). -/
def v0_25 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .Vav],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Zayin, .Alef, .Tav],
    [.He, .Mem, .Nun, .Vav, .Het, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Tet, .Mem, .Alef, .He],
    [.Tav, .Het, .Bet, .Lamed],
    [.Vav, .Het, .Bet, .Lamed],
    [.Nun, .Mem, .Resh, .TsadiFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 42 ∧ verseTotal .Hebrew v0_25 = 1998 := ⟨rfl, rfl⟩

/-- Micah 2:11 (Pym 46, 2344). -/
def v0_26 : VerseOf .Hebrew := [
    [.Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.He, .Lamed, .KafFinal],
    [.Resh, .Vav, .Het],
    [.Vav, .Shin, .Qof, .Resh],
    [.Kaf, .Zayin, .Bet],
    [.Alef, .Tet, .PeFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Yod, .Yod, .NunFinal],
    [.Vav, .Lamed, .Shin, .Kaf, .Resh],
    [.Vav, .He, .Yod, .He],
    [.Mem, .Tet, .Yod, .PeFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 46 ∧ verseTotal .Hebrew v0_26 = 2344 := ⟨rfl, rfl⟩

/-- Micah 2:12 (Pym 71, 4793). -/
def v0_27 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .PeFinal],
    [.Alef, .Alef, .Samekh, .PeFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Lamed, .KafFinal],
    [.Qof, .Bet, .TsadiFinal],
    [.Alef, .Qof, .Bet, .TsadiFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Het, .Dalet],
    [.Alef, .Shin, .Yod, .Mem, .Nun, .Vav],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Bet, .Tsadi, .Resh, .He],
    [.Kaf, .Ayin, .Dalet, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Dalet, .Bet, .Resh, .Vav],
    [.Tav, .He, .Yod, .Mem, .Nun, .He],
    [.Mem, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 71 ∧ verseTotal .Hebrew v0_27 = 4793 := ⟨rfl, rfl⟩

/-- Micah 2:13 (Pym 58, 3264). -/
def v0_28 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.He, .Pe, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Pe, .Resh, .Tsadi, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Alef, .Shin, .MemFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 58 ∧ verseTotal .Hebrew v0_28 = 3264 := ⟨rfl, rfl⟩

/-- Micah 3:1 (Pym 50, 4097). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Resh, .Alef, .Shin, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Qof, .Tsadi, .Yod, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 50 ∧ verseTotal .Hebrew v0_29 = 4097 := ⟨rfl, rfl⟩

/-- Micah 3:2 (Pym 43, 2571). -/
def v0_30 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Alef, .Yod],
    [.Tet, .Vav, .Bet],
    [.Vav, .Alef, .He, .Bet, .Yod],
    [.Resh, .Ayin, .He],
    [.Gimel, .Zayin, .Lamed, .Yod],
    [.Ayin, .Vav, .Resh, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Shin, .Alef, .Resh, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .MemFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 43 ∧ verseTotal .Hebrew v0_30 = 2571 := ⟨rfl, rfl⟩

/-- Micah 3:3 (Pym 71, 6237). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Shin, .Alef, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Ayin, .Vav, .Resh, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Pe, .Shin, .Yod, .Tet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Tav, .Yod, .He, .MemFinal],
    [.Pe, .Tsadi, .Het, .Vav],
    [.Vav, .Pe, .Resh, .Shin, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Samekh, .Yod, .Resh],
    [.Vav, .Kaf, .Bet, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Qof, .Lamed, .Het, .Tav]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 71 ∧ verseTotal .Hebrew v0_31 = 6237 := ⟨rfl, rfl⟩

/-- Micah 3:4 (Pym 58, 3304). -/
def v0_32 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Mem, .He, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Resh, .Ayin, .Vav],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 58 ∧ verseTotal .Hebrew v0_32 = 3304 := ⟨rfl, rfl⟩

/-- Micah 3:5 (Pym 79, 5005). -/
def v0_33 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Mem, .Tav, .Ayin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.He, .Nun, .Shin, .Kaf, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod, .He, .MemFinal],
    [.Vav, .Qof, .Dalet, .Shin, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 79 ∧ verseTotal .Hebrew v0_33 = 5005 := ⟨rfl, rfl⟩

/-- Micah 3:6 (Pym 57, 2448). -/
def v0_34 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Het, .Zayin, .Vav, .NunFinal],
    [.Vav, .Het, .Shin, .Kaf, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Qof, .Samekh, .MemFinal],
    [.Vav, .Bet, .Alef, .He],
    [.He, .Shin, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Qof, .Dalet, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 57 ∧ verseTotal .Hebrew v0_34 = 2448 := ⟨rfl, rfl⟩

/-- Micah 3:7 (Pym 46, 1982). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Vav],
    [.He, .Het, .Zayin, .Yod, .MemFinal],
    [.Vav, .Het, .Pe, .Resh, .Vav],
    [.He, .Qof, .Samekh, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tet, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Ayin, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 46 ∧ verseTotal .Hebrew v0_35 = 1982 := ⟨rfl, rfl⟩

/-- Micah 3:8 (Pym 62, 3692). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Tav, .Yod],
    [.Kaf, .Het],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Pe, .Shin, .Ayin, .Vav],
    [.Vav, .Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 62 ∧ verseTotal .Hebrew v0_36 = 3692 := ⟨rfl, rfl⟩

/-- Micah 3:9 (Pym 60, 5658). -/
def v0_37 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Zayin, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Qof, .Tsadi, .Yod, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .Tav, .Ayin, .Bet, .Yod, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Shin, .Resh, .He],
    [.Yod, .Ayin, .Qof, .Shin, .Vav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 60 ∧ verseTotal .Hebrew v0_37 = 5658 := ⟨rfl, rfl⟩

/-- Micah 3:10 (Pym 24, 1014). -/
def v0_38 : VerseOf .Hebrew := [
    [.Bet, .Nun, .He],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Bet, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Ayin, .Vav, .Lamed, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 24 ∧ verseTotal .Hebrew v0_38 = 1014 := ⟨rfl, rfl⟩

/-- Micah 3:11 (Pym 89, 4423). -/
def v0_39 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Yod, .He],
    [.Bet, .Shin, .Het, .Dalet],
    [.Yod, .Shin, .Pe, .Tet, .Vav],
    [.Vav, .Kaf, .He, .Nun, .Yod, .He],
    [.Bet, .Mem, .Het, .Yod, .Resh],
    [.Yod, .Vav, .Resh, .Vav],
    [.Vav, .Nun, .Bet, .Yod, .Alef, .Yod, .He],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Yod, .Qof, .Samekh, .Mem, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Ayin, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Resh, .Bet, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Resh, .Ayin, .He]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 89 ∧ verseTotal .Hebrew v0_39 = 4423 := ⟨rfl, rfl⟩

/-- Micah 3:12 (Pym 50, 4136). -/
def v0_40 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Bet, .Gimel, .Lamed, .Lamed, .Kaf, .MemFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Shin, .Dalet, .He],
    [.Tav, .Het, .Resh, .Shin],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Yod, .Yod, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.Vav, .He, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Bet, .Mem, .Vav, .Tav],
    [.Yod, .Ayin, .Resh]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 50 ∧ verseTotal .Hebrew v0_40 = 4136 := ⟨rfl, rfl⟩

/-- Micah 4:1 (Pym 67, 3747). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.He, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.He, .Vav, .Alef],
    [.Mem, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Vav, .Nun, .He, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 67 ∧ verseTotal .Hebrew v0_41 = 3747 := ⟨rfl, rfl⟩

/-- Micah 4:2 (Pym 101, 5275). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Vav, .Resh, .Nun, .Vav],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Nun, .Lamed, .Kaf, .He],
    [.Bet, .Alef, .Resh, .Het, .Tav, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Tav, .Tsadi, .Alef],
    [.Tav, .Vav, .Resh, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 101 ∧ verseTotal .Hebrew v0_42 = 5275 := ⟨rfl, rfl⟩

/-- Micah 4:3 (Pym 104, 6288). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Tet],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Kaf, .Yod, .Het],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Resh, .Het, .Vav, .Qof],
    [.Vav, .Kaf, .Tav, .Tav, .Vav],
    [.Het, .Resh, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Nun, .Yod, .Tav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef, .Vav],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Mem, .Dalet, .Vav, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 104 ∧ verseTotal .Hebrew v0_43 = 6288 := ⟨rfl, rfl⟩

/-- Micah 4:4 (Pym 49, 4433). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Tav, .Het, .Tav],
    [.Gimel, .Pe, .Nun, .Vav],
    [.Vav, .Tav, .Het, .Tav],
    [.Tav, .Alef, .Nun, .Tav, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 49 ∧ verseTotal .Hebrew v0_44 = 4433 := ⟨rfl, rfl⟩

/-- Micah 4:5 (Pym 54, 1963). -/
def v0_45 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Lamed, .KafFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 54 ∧ verseTotal .Hebrew v0_45 = 1963 := ⟨rfl, rfl⟩

/-- Micah 4:6 (Pym 44, 2006). -/
def v0_46 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Samekh, .Pe, .He],
    [.He, .Tsadi, .Lamed, .Ayin, .He],
    [.Vav, .He, .Nun, .Dalet, .Het, .He],
    [.Alef, .Qof, .Bet, .Tsadi, .He],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Resh, .Ayin, .Tav, .Yod]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 44 ∧ verseTotal .Hebrew v0_46 = 2006 := ⟨rfl, rfl⟩

/-- Micah 4:7 (Pym 64, 4036). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Tsadi, .Lamed, .Ayin, .He],
    [.Lamed, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.Vav, .He, .Nun, .He, .Lamed, .Alef, .He],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Mem, .Ayin, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 64 ∧ verseTotal .Hebrew v0_47 = 4036 := ⟨rfl, rfl⟩

/-- Micah 4:8 (Pym 58, 4954). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Dalet, .Resh],
    [.Ayin, .Pe, .Lamed],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Ayin, .Dalet, .Yod, .KafFinal],
    [.Tav, .Alef, .Tav, .He],
    [.Vav, .Bet, .Alef, .He],
    [.He, .Mem, .Mem, .Shin, .Lamed, .He],
    [.He, .Resh, .Alef, .Shin, .Nun, .He],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Lamed, .Bet, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 58 ∧ verseTotal .Hebrew v0_48 = 4954 := ⟨rfl, rfl⟩

/-- Micah 4:9 (Pym 49, 2235). -/
def v0_49 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Lamed, .Mem, .He],
    [.Tav, .Resh, .Yod, .Ayin, .Yod],
    [.Resh, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .KafFinal],
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Ayin, .Tsadi, .KafFinal],
    [.Alef, .Bet, .Dalet],
    [.Kaf, .Yod],
    [.He, .Het, .Zayin, .Yod, .Qof, .KafFinal],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Yod, .Vav, .Lamed, .Dalet, .He]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 49 ∧ verseTotal .Hebrew v0_49 = 2235 := ⟨rfl, rfl⟩

/-- Micah 4:10 (Pym 78, 5212). -/
def v0_50 : VerseOf .Hebrew := [
    [.Het, .Vav, .Lamed, .Yod],
    [.Vav, .Gimel, .Het, .Yod],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Yod, .Vav, .Lamed, .Dalet, .He],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Tav, .Tsadi, .Alef, .Yod],
    [.Mem, .Qof, .Resh, .Yod, .He],
    [.Vav, .Shin, .Kaf, .Nun, .Tav],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Bet, .Alef, .Tav],
    [.Ayin, .Dalet],
    [.Bet, .Bet, .Lamed],
    [.Shin, .MemFinal],
    [.Tav, .Nun, .Tsadi, .Lamed, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .Gimel, .Alef, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .PeFinal],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 78 ∧ verseTotal .Hebrew v0_50 = 5212 := ⟨rfl, rfl⟩

/-- Micah 4:11 (Pym 46, 2728). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Tav, .Het, .Nun, .PeFinal],
    [.Vav, .Tav, .Het, .Zayin],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 46 ∧ verseTotal .Hebrew v0_51 = 2728 := ⟨rfl, rfl⟩

/-- Micah 4:12 (Pym 47, 2495). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Bet, .Yod, .Nun, .Vav],
    [.Ayin, .Tsadi, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Bet, .Tsadi, .MemFinal],
    [.Kaf, .Ayin, .Mem, .Yod, .Resh],
    [.Gimel, .Resh, .Nun, .He]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 47 ∧ verseTotal .Hebrew v0_52 = 2495 := ⟨rfl, rfl⟩

/-- Micah 4:13 (Pym 91, 5917). -/
def v0_53 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .Yod],
    [.Vav, .Dalet, .Vav, .Shin, .Yod],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Nun, .KafFinal],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Pe, .Resh, .Samekh, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Nun, .Het, .Vav, .Shin, .He],
    [.Vav, .He, .Dalet, .Qof, .Vav, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Resh, .Mem, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Ayin, .MemFinal],
    [.Vav, .Het, .Yod, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 91 ∧ verseTotal .Hebrew v0_53 = 5917 := ⟨rfl, rfl⟩

/-- Micah 4:14 (Pym 49, 4390). -/
def v0_54 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Tav, .Tav, .Gimel, .Dalet, .Dalet, .Yod],
    [.Bet, .Tav],
    [.Gimel, .Dalet, .Vav, .Dalet],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Shin, .Bet, .Tet],
    [.Yod, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Yod],
    [.Alef, .Tav],
    [.Shin, .Pe, .Tet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 49 ∧ verseTotal .Hebrew v0_54 = 4390 := ⟨rfl, rfl⟩

/-- Micah 5:1 (Pym 77, 5162). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Pe, .Resh, .Tav, .He],
    [.Tsadi, .Ayin, .Yod, .Resh],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Bet, .Alef, .Lamed, .Pe, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Mem, .KafFinal],
    [.Lamed, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Vav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Mem, .Yod, .Mem, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 77 ∧ verseTotal .Hebrew v0_55 = 5162 := ⟨rfl, rfl⟩

/-- Micah 5:2 (Pym 44, 2966). -/
def v0_56 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Tav, .Nun, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Tav],
    [.Yod, .Vav, .Lamed, .Dalet, .He],
    [.Yod, .Lamed, .Dalet, .He],
    [.Vav, .Yod, .Tav, .Resh],
    [.Alef, .Het, .Yod, .Vav],
    [.Yod, .Shin, .Vav, .Bet, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 44 ∧ verseTotal .Hebrew v0_56 = 2966 := ⟨rfl, rfl⟩

/-- Micah 5:3 (Pym 54, 2378). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Vav, .Resh, .Ayin, .He],
    [.Bet, .Ayin, .Zayin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Alef, .Vav, .NunFinal],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 54 ∧ verseTotal .Hebrew v0_57 = 2378 := ⟨rfl, rfl⟩

/-- Micah 5:4 (Pym 73, 3964). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Zayin, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Vav, .Alef],
    [.Bet, .Alef, .Resh, .Tsadi, .Nun, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Yod, .Dalet, .Resh, .KafFinal],
    [.Bet, .Alef, .Resh, .Mem, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .He, .Qof, .Mem, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Bet, .Ayin, .He],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Nun, .Samekh, .Yod, .Kaf, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 73 ∧ verseTotal .Hebrew v0_58 = 3964 := ⟨rfl, rfl⟩

/-- Micah 5:5 (Pym 69, 4645). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Mem, .Resh, .Dalet],
    [.Bet, .Pe, .Tav, .Het, .Yod, .He],
    [.Vav, .He, .Tsadi, .Yod, .Lamed],
    [.Mem, .Alef, .Shin, .Vav, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Vav, .Alef],
    [.Bet, .Alef, .Resh, .Tsadi, .Nun, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Yod, .Dalet, .Resh, .KafFinal],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed, .Nun, .Vav]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 69 ∧ verseTotal .Hebrew v0_59 = 4645 := ⟨rfl, rfl⟩

/-- Micah 5:6 (Pym 75, 4353). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Tet, .Lamed],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Resh, .Bet, .Yod, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Shin, .Bet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Vav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Yod, .Het, .Lamed],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 75 ∧ verseTotal .Hebrew v0_60 = 4353 := ⟨rfl, rfl⟩

/-- Micah 5:7 (Pym 81, 5276). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Bet, .Bet, .He, .Mem, .Vav, .Tav],
    [.Yod, .Ayin, .Resh],
    [.Kaf, .Kaf, .Pe, .Yod, .Resh],
    [.Bet, .Ayin, .Dalet, .Resh, .Yod],
    [.Tsadi, .Alef, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .MemFinal],
    [.Ayin, .Bet, .Resh],
    [.Vav, .Resh, .Mem, .Samekh],
    [.Vav, .Tet, .Resh, .PeFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 81 ∧ verseTotal .Hebrew v0_61 = 5276 := ⟨rfl, rfl⟩

/-- Micah 5:8 (Pym 25, 1829). -/
def v0_62 : VerseOf .Hebrew := [
    [.Tav, .Resh, .MemFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Resh, .Yod, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Yod, .Kaf, .Resh, .Tav, .Vav]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 25 ∧ verseTotal .Hebrew v0_62 = 1829 := ⟨rfl, rfl⟩

/-- Micah 5:9 (Pym 49, 2497). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Samekh, .Vav, .Samekh, .Yod, .KafFinal],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Mem, .Resh, .Kaf, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 49 ∧ verseTotal .Hebrew v0_63 = 2497 := ⟨rfl, rfl⟩

/-- Micah 5:10 (Pym 27, 2325). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Ayin, .Resh, .Yod],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Vav, .He, .Resh, .Samekh, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .KafFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 27 ∧ verseTotal .Hebrew v0_64 = 2325 := ⟨rfl, rfl⟩

/-- Micah 5:11 (Pym 31, 1549). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Kaf, .Shin, .Pe, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Vav, .Mem, .Ayin, .Vav, .Nun, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 31 ∧ verseTotal .Hebrew v0_65 = 1549 := ⟨rfl, rfl⟩

/-- Micah 5:12 (Pym 46, 3512). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Pe, .Samekh, .Yod, .Lamed, .Yod, .KafFinal],
    [.Vav, .Mem, .Tsadi, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Het, .Vav, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .KafFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 46 ∧ verseTotal .Hebrew v0_66 = 3512 := ⟨rfl, rfl⟩

/-- Micah 5:13 (Pym 28, 3134). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Shin, .Tav, .Yod],
    [.Alef, .Shin, .Yod, .Resh, .Yod, .KafFinal],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal],
    [.Vav, .He, .Shin, .Mem, .Dalet, .Tav, .Yod],
    [.Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 28 ∧ verseTotal .Hebrew v0_67 = 3134 := ⟨rfl, rfl⟩

/-- Micah 5:14 (Pym 33, 2543). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Alef, .PeFinal],
    [.Vav, .Bet, .Het, .Mem, .He],
    [.Nun, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 33 ∧ verseTotal .Hebrew v0_68 = 2543 := ⟨rfl, rfl⟩

/-- Micah 6:1 (Pym 48, 4168). -/
def v0_69 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Qof, .Vav, .MemFinal],
    [.Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Mem, .Ayin, .Nun, .He],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Qof, .Vav, .Lamed, .KafFinal]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 48 ∧ verseTotal .Hebrew v0_69 = 4168 := ⟨rfl, rfl⟩

/-- Micah 6:2 (Pym 59, 3852). -/
def v0_70 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Alef, .Tav, .Nun, .Yod, .MemFinal],
    [.Mem, .Samekh, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Resh, .Yod, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Tav, .Vav, .Kaf, .Het]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 59 ∧ verseTotal .Hebrew v0_70 = 3852 := ⟨rfl, rfl⟩

/-- Micah 6:3 (Pym 26, 1659). -/
def v0_71 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Yod],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .He],
    [.He, .Lamed, .Alef, .Tav, .Yod, .KafFinal],
    [.Ayin, .Nun, .He],
    [.Bet, .Yod]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 26 ∧ verseTotal .Hebrew v0_71 = 1659 := ⟨rfl, rfl⟩

/-- Micah 6:4 (Pym 57, 4217). -/
def v0_72 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Ayin, .Lamed, .Tav, .Yod, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Pe, .Dalet, .Yod, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 57 ∧ verseTotal .Hebrew v0_72 = 4217 := ⟨rfl, rfl⟩

/-- Micah 6:5 (Pym 72, 3828). -/
def v0_73 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Yod],
    [.Zayin, .Kaf, .Resh],
    [.Nun, .Alef],
    [.Mem, .He],
    [.Yod, .Ayin, .TsadiFinal],
    [.Bet, .Lamed, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Mem, .He],
    [.Ayin, .Nun, .He],
    [.Alef, .Tav, .Vav],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Shin, .Tet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Ayin, .Tav],
    [.Tsadi, .Dalet, .Qof, .Vav, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 72 ∧ verseTotal .Hebrew v0_73 = 3828 := ⟨rfl, rfl⟩

/-- Micah 6:6 (Pym 48, 1973). -/
def v0_74 : VerseOf .Hebrew := [
    [.Bet, .Mem, .He],
    [.Alef, .Qof, .Dalet, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Kaf, .PeFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.He, .Alef, .Qof, .Dalet, .Mem, .Nun, .Vav],
    [.Bet, .Ayin, .Vav, .Lamed, .Vav, .Tav],
    [.Bet, .Ayin, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 48 ∧ verseTotal .Hebrew v0_74 = 1973 := ⟨rfl, rfl⟩

/-- Micah 6:7 (Pym 60, 4023). -/
def v0_75 : VerseOf .Hebrew := [
    [.He, .Yod, .Resh, .Tsadi, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Lamed, .Pe, .Yod],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Bet, .Resh, .Bet, .Bet, .Vav, .Tav],
    [.Nun, .Het, .Lamed, .Yod],
    [.Shin, .Mem, .NunFinal],
    [.He, .Alef, .Tav, .NunFinal],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Pe, .Resh, .Yod],
    [.Bet, .Tet, .Nun, .Yod],
    [.Het, .Tet, .Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 60 ∧ verseTotal .Hebrew v0_75 = 4023 := ⟨rfl, rfl⟩

/-- Micah 6:8 (Pym 63, 3475). -/
def v0_76 : VerseOf .Hebrew := [
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .He],
    [.Tet, .Vav, .Bet],
    [.Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Vav, .Resh, .Shin],
    [.Mem, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Alef, .He, .Bet, .Tav],
    [.Het, .Samekh, .Dalet],
    [.Vav, .He, .Tsadi, .Nun, .Ayin],
    [.Lamed, .Kaf, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 63 ∧ verseTotal .Hebrew v0_76 = 3475 := ⟨rfl, rfl⟩

/-- Micah 6:9 (Pym 42, 2701). -/
def v0_77 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Yod, .Qof, .Resh, .Alef],
    [.Vav, .Tav, .Vav, .Shin, .Yod, .He],
    [.Yod, .Resh, .Alef, .He],
    [.Shin, .Mem, .KafFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Mem, .Tet, .He],
    [.Vav, .Mem, .Yod],
    [.Yod, .Ayin, .Dalet, .He]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 42 ∧ verseTotal .Hebrew v0_77 = 2701 := ⟨rfl, rfl⟩

/-- Micah 6:10 (Pym 34, 3523). -/
def v0_78 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.He, .Alef, .Shin],
    [.Bet, .Yod, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Alef, .Yod, .Pe, .Tav],
    [.Resh, .Zayin, .Vav, .NunFinal],
    [.Zayin, .Ayin, .Vav, .Mem, .He]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 34 ∧ verseTotal .Hebrew v0_78 = 3523 := ⟨rfl, rfl⟩

/-- Micah 6:11 (Pym 27, 1164). -/
def v0_79 : VerseOf .Hebrew := [
    [.He, .Alef, .Zayin, .Kaf, .He],
    [.Bet, .Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Bet, .Kaf, .Yod, .Samekh],
    [.Alef, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 27 ∧ verseTotal .Hebrew v0_79 = 1164 := ⟨rfl, rfl⟩

/-- Micah 6:12 (Pym 44, 3250). -/
def v0_80 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Resh, .Yod, .He],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Het, .Mem, .Samekh],
    [.Vav, .Yod, .Shin, .Bet, .Yod, .He],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Shin, .Qof, .Resh],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Resh, .Mem, .Yod, .He],
    [.Bet, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 44 ∧ verseTotal .Hebrew v0_80 = 3250 := ⟨rfl, rfl⟩

/-- Micah 6:13 (Pym 28, 1947). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.He, .Het, .Lamed, .Yod, .Tav, .Yod],
    [.He, .Kaf, .Vav, .Tav, .KafFinal],
    [.He, .Shin, .Mem, .MemFinal],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .KafFinal]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 28 ∧ verseTotal .Hebrew v0_81 = 1947 := ⟨rfl, rfl⟩

/-- Micah 6:14 (Pym 51, 5086). -/
def v0_82 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Shin, .Het, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Vav, .Tav, .Samekh, .Gimel],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Pe, .Lamed, .Yod, .Tet],
    [.Vav, .Alef, .Shin, .Resh],
    [.Tav, .Pe, .Lamed, .Tet],
    [.Lamed, .Het, .Resh, .Bet],
    [.Alef, .Tav, .NunFinal]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 51 ∧ verseTotal .Hebrew v0_82 = 5086 := ⟨rfl, rfl⟩

/-- Micah 6:15 (Pym 51, 6410). -/
def v0_83 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Tsadi, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Tav, .Dalet, .Resh, .KafFinal],
    [.Zayin, .Yod, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Samekh, .Vav, .KafFinal],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Tav, .He],
    [.Yod, .Yod, .NunFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 51 ∧ verseTotal .Hebrew v0_83 = 6410 := ⟨rfl, rfl⟩

/-- Micah 6:16 (Pym 77, 8080). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Tav, .Mem, .Resh],
    [.Het, .Qof, .Vav, .Tav],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Tav, .Lamed, .Kaf, .Vav],
    [.Bet, .Mem, .Ayin, .Tsadi, .Vav, .Tav, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod, .He],
    [.Lamed, .Shin, .Resh, .Qof, .He],
    [.Vav, .Het, .Resh, .Pe, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Tav, .Shin, .Alef, .Vav]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 77 ∧ verseTotal .Hebrew v0_84 = 8080 := ⟨rfl, rfl⟩

/-- Micah 7:1 (Pym 56, 3389). -/
def v0_85 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Lamed, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Alef, .Samekh, .Pe, .Yod],
    [.Qof, .Yod, .TsadiFinal],
    [.Kaf, .Ayin, .Lamed, .Lamed, .Tav],
    [.Bet, .Tsadi, .Yod, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Shin, .Kaf, .Vav, .Lamed],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh, .He],
    [.Alef, .Vav, .Tav, .He],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 56 ∧ verseTotal .Hebrew v0_85 = 3389 := ⟨rfl, rfl⟩

/-- Micah 7:2 (Pym 55, 2638). -/
def v0_86 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Dalet],
    [.Het, .Samekh, .Yod, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Resh],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Mem, .Yod, .MemFinal],
    [.Yod, .Alef, .Resh, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .He, .Vav],
    [.Yod, .Tsadi, .Vav, .Dalet, .Vav],
    [.Het, .Resh, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 55 ∧ verseTotal .Hebrew v0_86 = 2638 := ⟨rfl, rfl⟩

/-- Micah 7:3 (Pym 57, 3823). -/
def v0_87 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin],
    [.Kaf, .Pe, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Tet, .Yod, .Bet],
    [.He, .Shin, .Resh],
    [.Shin, .Alef, .Lamed],
    [.Vav, .He, .Shin, .Pe, .Tet],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.He, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Ayin, .Bet, .Tav, .Vav, .He]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 57 ∧ verseTotal .Hebrew v0_87 = 3823 := ⟨rfl, rfl⟩

/-- Micah 7:4 (Pym 46, 3181). -/
def v0_88 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet, .MemFinal],
    [.Kaf, .Het, .Dalet, .Qof],
    [.Yod, .Shin, .Resh],
    [.Mem, .Mem, .Samekh, .Vav, .Kaf, .He],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Tsadi, .Pe, .Yod, .KafFinal],
    [.Pe, .Qof, .Dalet, .Tav, .KafFinal],
    [.Bet, .Alef, .He],
    [.Ayin, .Tav, .He],
    [.Tav, .He, .Yod, .He],
    [.Mem, .Bet, .Vav, .Kaf, .Tav, .MemFinal]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 46 ∧ verseTotal .Hebrew v0_88 = 3181 := ⟨rfl, rfl⟩

/-- Micah 7:5 (Pym 42, 3433). -/
def v0_89 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Resh, .Ayin],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Tet, .Het, .Vav],
    [.Bet, .Alef, .Lamed, .Vav, .PeFinal],
    [.Mem, .Shin, .Kaf, .Bet, .Tav],
    [.Het, .Yod, .Qof, .KafFinal],
    [.Shin, .Mem, .Resh],
    [.Pe, .Tav, .Het, .Yod],
    [.Pe, .Yod, .KafFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 42 ∧ verseTotal .Hebrew v0_89 = 3433 := ⟨rfl, rfl⟩

/-- Micah 7:6 (Pym 42, 2425). -/
def v0_90 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Bet, .Lamed],
    [.Alef, .Bet],
    [.Bet, .Tav],
    [.Qof, .Mem, .He],
    [.Bet, .Alef, .Mem, .He],
    [.Kaf, .Lamed, .He],
    [.Bet, .Het, .Mem, .Tav, .He],
    [.Alef, .Yod, .Bet, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 42 ∧ verseTotal .Hebrew v0_90 = 2425 := ⟨rfl, rfl⟩

/-- Micah 7:7 (Pym 38, 1323). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Tsadi, .Pe, .He],
    [.Alef, .Vav, .Het, .Yod, .Lamed, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 38 ∧ verseTotal .Hebrew v0_91 = 1323 := ⟨rfl, rfl⟩

/-- Micah 7:8 (Pym 43, 3338). -/
def v0_92 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Het, .Yod],
    [.Alef, .Yod, .Bet, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Lamed, .Tav, .Yod],
    [.Qof, .Mem, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Bet],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Resh],
    [.Lamed, .Yod]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 43 ∧ verseTotal .Hebrew v0_92 = 3338 := ⟨rfl, rfl⟩

/-- Micah 7:9 (Pym 62, 4041). -/
def v0_93 : VerseOf .Hebrew := [
    [.Zayin, .Ayin, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Alef],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Yod, .Bet],
    [.Resh, .Yod, .Bet, .Yod],
    [.Vav, .Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Yod],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Alef, .Resh, .Alef, .He],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .Vav]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 62 ∧ verseTotal .Hebrew v0_93 = 4041 := ⟨rfl, rfl⟩

/-- Micah 7:10 (Pym 71, 4871). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Yod, .Bet, .Tav, .Yod],
    [.Vav, .Tav, .Kaf, .Samekh, .He],
    [.Bet, .Vav, .Shin, .He],
    [.He, .Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Bet, .He],
    [.Ayin, .Tav, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Mem, .Resh, .Mem, .Samekh],
    [.Kaf, .Tet, .Yod, .Tet],
    [.Het, .Vav, .Tsadi, .Vav, .Tav]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 71 ∧ verseTotal .Hebrew v0_94 = 4871 := ⟨rfl, rfl⟩

/-- Micah 7:11 (Pym 26, 1280). -/
def v0_95 : VerseOf .Hebrew := [
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Gimel, .Dalet, .Resh, .Yod, .KafFinal],
    [.Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Resh, .Het, .Qof],
    [.Het, .Qof]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 26 ∧ verseTotal .Hebrew v0_95 = 1280 := ⟨rfl, rfl⟩

/-- Micah 7:12 (Pym 58, 2830). -/
def v0_96 : VerseOf .Hebrew := [
    [.Yod, .Vav, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Dalet, .Yod, .KafFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Lamed, .Mem, .Nun, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Ayin, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Lamed, .Mem, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Nun, .He, .Resh],
    [.Vav, .Yod, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .He, .Resh],
    [.He, .He, .Resh]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 58 ∧ verseTotal .Hebrew v0_96 = 2830 := ⟨rfl, rfl⟩

/-- Micah 7:13 (Pym 32, 2119). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Mem, .Mem, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .He],
    [.Mem, .Pe, .Resh, .Yod],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 32 ∧ verseTotal .Hebrew v0_97 = 2119 := ⟨rfl, rfl⟩

/-- Micah 7:14 (Pym 58, 3782). -/
def v0_98 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Shin, .Bet, .Tet, .KafFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Shin, .Kaf, .Nun, .Yod],
    [.Lamed, .Bet, .Dalet, .Dalet],
    [.Yod, .Ayin, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Kaf, .Resh, .Mem, .Lamed],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Bet, .Shin, .NunFinal],
    [.Vav, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 58 ∧ verseTotal .Hebrew v0_98 = 3782 := ⟨rfl, rfl⟩

/-- Micah 7:15 (Pym 28, 2127). -/
def v0_99 : VerseOf .Hebrew := [
    [.Kaf, .Yod, .Mem, .Yod],
    [.Tsadi, .Alef, .Tav, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Alef, .Nun, .Vav],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 28 ∧ verseTotal .Hebrew v0_99 = 2127 := ⟨rfl, rfl⟩

/-- Micah 7:16 (Pym 45, 2982). -/
def v0_100 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .MemFinal],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Pe, .He],
    [.Alef, .Zayin, .Nun, .Yod, .He, .MemFinal],
    [.Tav, .Het, .Resh, .Shin, .Nun, .He]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 45 ∧ verseTotal .Hebrew v0_100 = 2982 := ⟨rfl, rfl⟩

/-- Micah 7:17 (Pym 59, 2782). -/
def v0_101 : VerseOf .Hebrew := [
    [.Yod, .Lamed, .Het, .Kaf, .Vav],
    [.Ayin, .Pe, .Resh],
    [.Kaf, .Nun, .Het, .Shin],
    [.Kaf, .Zayin, .Het, .Lamed, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Resh, .Gimel, .Zayin, .Vav],
    [.Mem, .Mem, .Samekh, .Gimel, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Yod, .Pe, .Het, .Dalet, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 59 ∧ verseTotal .Hebrew v0_101 = 2782 := ⟨rfl, rfl⟩

/-- Micah 7:18 (Pym 58, 3551). -/
def v0_102 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Nun, .Shin, .Alef],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Shin, .Ayin],
    [.Lamed, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Alef],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Lamed, .Ayin, .Dalet],
    [.Alef, .Pe, .Vav],
    [.Kaf, .Yod],
    [.Het, .Pe, .TsadiFinal],
    [.Het, .Samekh, .Dalet],
    [.He, .Vav, .Alef]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 58 ∧ verseTotal .Hebrew v0_102 = 3551 := ⟨rfl, rfl⟩

/-- Micah 7:19 (Pym 43, 3454). -/
def v0_103 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Vav, .Bet],
    [.Yod, .Resh, .Het, .Mem, .Nun, .Vav],
    [.Yod, .Kaf, .Bet, .Shin],
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Tav, .Shin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Mem, .Tsadi, .Lamed, .Vav, .Tav],
    [.Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 43 ∧ verseTotal .Hebrew v0_103 = 3454 := ⟨rfl, rfl⟩

/-- Micah 7:20 (Pym 42, 3919). -/
def v0_104 : VerseOf .Hebrew := [
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Mem, .Tav],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Yod, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 42 ∧ verseTotal .Hebrew v0_104 = 3919 := ⟨rfl, rfl⟩
