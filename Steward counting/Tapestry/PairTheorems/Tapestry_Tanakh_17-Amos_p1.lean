/-!
# The Tapestry — Tanakh 17-Amos, part 1 of 1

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


/-- Amos 1:1 (Pym 91, 6106). -/
def v0_0 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Mem, .Vav, .Samekh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Bet, .Nun, .Qof, .Dalet, .Yod, .MemFinal],
    [.Mem, .Tav, .Qof, .Vav, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Het, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Mem, .Yod],
    [.Ayin, .Zayin, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Shin]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 91 ∧ verseTotal .Hebrew v0_0 = 6106 := ⟨rfl, rfl⟩

/-- Amos 1:2 (Pym 59, 3968). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Shin, .Alef, .Gimel],
    [.Vav, .Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Vav, .Alef, .Bet, .Lamed, .Vav],
    [.Nun, .Alef, .Vav, .Tav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Shin],
    [.Resh, .Alef, .Shin],
    [.He, .Kaf, .Resh, .Mem, .Lamed]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 59 ∧ verseTotal .Hebrew v0_1 = 3968 := ⟨rfl, rfl⟩

/-- Amos 1:3 (Pym 63, 4628). -/
def v0_2 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Vav, .Shin, .MemFinal],
    [.Bet, .Het, .Resh, .Tsadi, .Vav, .Tav],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 63 ∧ verseTotal .Hebrew v0_2 = 4628 := ⟨rfl, rfl⟩

/-- Amos 1:4 (Pym 32, 2339). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Bet, .Yod, .Tav],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 32 ∧ verseTotal .Hebrew v0_3 = 2339 := ⟨rfl, rfl⟩

/-- Amos 1:5 (Pym 67, 5547). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Resh, .Tav, .Yod],
    [.Bet, .Resh, .Yod, .Het],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Mem, .Bet, .Qof, .Ayin, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Tav, .Vav, .Mem, .KafFinal],
    [.Shin, .Bet, .Tet],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Dalet, .NunFinal],
    [.Vav, .Gimel, .Lamed, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Resh, .MemFinal],
    [.Qof, .Yod, .Resh, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 67 ∧ verseTotal .Hebrew v0_4 = 5547 := ⟨rfl, rfl⟩

/-- Amos 1:6 (Pym 65, 4140). -/
def v0_5 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Ayin, .Zayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Lamed, .Vav, .Tav, .MemFinal],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .He, .Samekh, .Gimel, .Yod, .Resh],
    [.Lamed, .Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 65 ∧ verseTotal .Hebrew v0_5 = 4140 := ⟨rfl, rfl⟩

/-- Amos 1:7 (Pym 28, 2361). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Het, .Vav, .Mem, .Tav],
    [.Ayin, .Zayin, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Tav, .Yod, .He]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 28 ∧ verseTotal .Hebrew v0_6 = 2361 := ⟨rfl, rfl⟩

/-- Amos 1:8 (Pym 76, 6035). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Mem, .Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Vav, .Tav, .Vav, .Mem, .KafFinal],
    [.Shin, .Bet, .Tet],
    [.Mem, .Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Bet, .Dalet, .Vav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 76 ∧ verseTotal .Hebrew v0_7 = 6035 := ⟨rfl, rfl⟩

/-- Amos 1:9 (Pym 73, 4815). -/
def v0_8 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Tsadi, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Gimel, .Yod, .Resh, .MemFinal],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Het, .Yod, .MemFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 73 ∧ verseTotal .Hebrew v0_8 = 4815 := ⟨rfl, rfl⟩

/-- Amos 1:10 (Pym 27, 2569). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Het, .Vav, .Mem, .Tav],
    [.Tsadi, .Resh],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Tav, .Yod, .He]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 27 ∧ verseTotal .Hebrew v0_9 = 2569 := ⟨rfl, rfl⟩

/-- Amos 1:11 (Pym 86, 5800). -/
def v0_10 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Dalet, .Pe, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Shin, .Het, .Tav],
    [.Resh, .Het, .Mem, .Yod, .Vav],
    [.Vav, .Yod, .Tet, .Resh, .PeFinal],
    [.Lamed, .Ayin, .Dalet],
    [.Alef, .Pe, .Vav],
    [.Vav, .Ayin, .Bet, .Resh, .Tav, .Vav],
    [.Shin, .Mem, .Resh, .He],
    [.Nun, .Tsadi, .Het]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 86 ∧ verseTotal .Hebrew v0_10 = 5800 := ⟨rfl, rfl⟩

/-- Amos 1:12 (Pym 28, 2613). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Tav, .Yod, .Mem, .NunFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav],
    [.Bet, .Tsadi, .Resh, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 28 ∧ verseTotal .Hebrew v0_11 = 2613 := ⟨rfl, rfl⟩

/-- Amos 1:13 (Pym 73, 4431). -/
def v0_12 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Qof, .Ayin, .MemFinal],
    [.He, .Resh, .Vav, .Tav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Resh, .Het, .Yod, .Bet],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 73 ∧ verseTotal .Hebrew v0_12 = 4431 := ⟨rfl, rfl⟩

/-- Amos 1:14 (Pym 55, 3654). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Het, .Vav, .Mem, .Tav],
    [.Resh, .Bet, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .He],
    [.Bet, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Samekh, .Ayin, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Samekh, .Vav, .Pe, .He]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 55 ∧ verseTotal .Hebrew v0_13 = 3654 := ⟨rfl, rfl⟩

/-- Amos 1:15 (Pym 32, 1066). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .KafFinal],
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Gimel, .Vav, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 32 ∧ verseTotal .Hebrew v0_14 = 1066 := ⟨rfl, rfl⟩

/-- Amos 2:1 (Pym 61, 4097). -/
def v0_15 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Resh, .Pe, .Vav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Shin, .Yod, .Dalet]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 61 ∧ verseTotal .Hebrew v0_15 = 4097 := ⟨rfl, rfl⟩

/-- Amos 2:2 (Pym 56, 4847). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Mem, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav],
    [.He, .Qof, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .Mem, .Tav],
    [.Bet, .Shin, .Alef, .Vav, .NunFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 56 ∧ verseTotal .Hebrew v0_16 = 4847 := ⟨rfl, rfl⟩

/-- Amos 2:3 (Pym 37, 2552). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Shin, .Vav, .Pe, .Tet],
    [.Mem, .Qof, .Resh, .Bet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod, .He],
    [.Alef, .He, .Resh, .Vav, .Gimel],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 37 ∧ verseTotal .Hebrew v0_17 = 2552 := ⟨rfl, rfl⟩

/-- Amos 2:4 (Pym 97, 6573). -/
def v0_18 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Alef, .Samekh, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Qof, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Vav],
    [.Vav, .Yod, .Tav, .Ayin, .Vav, .MemFinal],
    [.Kaf, .Zayin, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 97 ∧ verseTotal .Hebrew v0_18 = 6573 := ⟨rfl, rfl⟩

/-- Amos 2:5 (Pym 31, 2432). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 31 ∧ verseTotal .Hebrew v0_19 = 2432 := ⟨rfl, rfl⟩

/-- Amos 2:6 (Pym 70, 4133). -/
def v0_20 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Kaf, .Resh, .MemFinal],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Nun, .Ayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 70 ∧ verseTotal .Hebrew v0_20 = 4133 := ⟨rfl, rfl⟩

/-- Amos 2:7 (Pym 69, 4377). -/
def v0_21 : VerseOf .Hebrew := [
    [.He, .Shin, .Alef, .Pe, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Yod, .Tet, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Vav, .Alef, .Bet, .Yod, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Het, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 69 ∧ verseTotal .Hebrew v0_21 = 4377 := ⟨rfl, rfl⟩

/-- Amos 2:8 (Pym 48, 2279). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Yod, .Tet, .Vav],
    [.Alef, .Tsadi, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Ayin, .Nun, .Vav, .Shin, .Yod, .MemFinal],
    [.Yod, .Shin, .Tav, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 48 ∧ verseTotal .Hebrew v0_22 = 2279 := ⟨rfl, rfl⟩

/-- Amos 2:9 (Pym 78, 5333). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Shin, .Mem, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Gimel, .Bet, .He],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Gimel, .Bet, .He, .Vav],
    [.Vav, .Het, .Samekh, .NunFinal],
    [.He, .Vav, .Alef],
    [.Kaf, .Alef, .Lamed, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Mem, .Yod, .Dalet],
    [.Pe, .Resh, .Yod, .Vav],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Shin, .Resh, .Shin, .Yod, .Vav],
    [.Mem, .Tav, .Het, .Tav]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 78 ∧ verseTotal .Hebrew v0_23 = 5333 := ⟨rfl, rfl⟩

/-- Amos 2:10 (Pym 61, 5112). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Vav, .Lamed, .KafFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Alef, .Mem, .Resh, .Yod]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 61 ∧ verseTotal .Hebrew v0_24 = 5112 := ⟨rfl, rfl⟩

/-- Amos 2:11 (Pym 57, 2406). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Mem, .Bet, .Het, .Vav, .Resh, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Nun, .Zayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .PeFinal],
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 57 ∧ verseTotal .Hebrew v0_25 = 2406 := ⟨rfl, rfl⟩

/-- Amos 2:12 (Pym 42, 3126). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Qof, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Zayin, .Resh, .Yod, .MemFinal],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Tsadi, .Vav, .Yod, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Bet, .Alef, .Vav]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 42 ∧ verseTotal .Hebrew v0_26 = 3126 := ⟨rfl, rfl⟩

/-- Amos 2:13 (Pym 41, 2889). -/
def v0_27 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Ayin, .Yod, .Qof],
    [.Tav, .Het, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Yod, .Qof],
    [.He, .Ayin, .Gimel, .Lamed, .He],
    [.He, .Mem, .Lamed, .Alef, .He],
    [.Lamed, .He],
    [.Ayin, .Mem, .Yod, .Resh]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 41 ∧ verseTotal .Hebrew v0_27 = 2889 := ⟨rfl, rfl⟩

/-- Amos 2:14 (Pym 39, 1439). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Dalet],
    [.Mem, .Nun, .Vav, .Samekh],
    [.Mem, .Qof, .Lamed],
    [.Vav, .Het, .Zayin, .Qof],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .TsadiFinal],
    [.Kaf, .Het, .Vav],
    [.Vav, .Gimel, .Bet, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 39 ∧ verseTotal .Hebrew v0_28 = 1439 := ⟨rfl, rfl⟩

/-- Amos 2:15 (Pym 47, 3168). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Shin],
    [.He, .Qof, .Shin, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Vav, .Qof, .Lamed],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Vav, .Resh, .Kaf, .Bet],
    [.He, .Samekh, .Vav, .Samekh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 47 ∧ verseTotal .Hebrew v0_29 = 3168 := ⟨rfl, rfl⟩

/-- Amos 2:16 (Pym 38, 1082). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Yod, .TsadiFinal],
    [.Lamed, .Bet, .Vav],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Resh, .Vav, .MemFinal],
    [.Yod, .Nun, .Vav, .Samekh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 38 ∧ verseTotal .Hebrew v0_30 = 1082 := ⟨rfl, rfl⟩

/-- Amos 3:1 (Pym 68, 5147). -/
def v0_31 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Het, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 68 ∧ verseTotal .Hebrew v0_31 = 5147 := ⟨rfl, rfl⟩

/-- Amos 3:2 (Pym 49, 3806). -/
def v0_32 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 49 ∧ verseTotal .Hebrew v0_32 = 3806 := ⟨rfl, rfl⟩

/-- Amos 3:3 (Pym 24, 1118). -/
def v0_33 : VerseOf .Hebrew := [
    [.He, .Yod, .Lamed, .Kaf, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Alef, .MemFinal],
    [.Nun, .Vav, .Ayin, .Dalet, .Vav]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 24 ∧ verseTotal .Hebrew v0_33 = 1118 := ⟨rfl, rfl⟩

/-- Amos 3:4 (Pym 49, 3269). -/
def v0_34 : VerseOf .Hebrew := [
    [.He, .Yod, .Shin, .Alef, .Gimel],
    [.Alef, .Resh, .Yod, .He],
    [.Bet, .Yod, .Ayin, .Resh],
    [.Vav, .Tet, .Resh, .PeFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.He, .Yod, .Tav, .NunFinal],
    [.Kaf, .Pe, .Yod, .Resh],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Mem, .Mem, .Ayin, .Nun, .Tav, .Vav],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Kaf, .Dalet]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 49 ∧ verseTotal .Hebrew v0_34 = 3269 := ⟨rfl, rfl⟩

/-- Amos 3:5 (Pym 52, 2443). -/
def v0_35 : VerseOf .Hebrew := [
    [.He, .Tav, .Pe, .Lamed],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Het],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Vav, .Qof, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He],
    [.He, .Yod, .Ayin, .Lamed, .He],
    [.Pe, .Het],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Lamed, .Kaf, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .Kaf, .Vav, .Dalet]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 52 ∧ verseTotal .Hebrew v0_35 = 2443 := ⟨rfl, rfl⟩

/-- Amos 3:6 (Pym 47, 3320). -/
def v0_36 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Tav, .Qof, .Ayin],
    [.Shin, .Vav, .Pe, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Resh, .Dalet, .Vav],
    [.Alef, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .He]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 47 ∧ verseTotal .Hebrew v0_36 = 3320 := ⟨rfl, rfl⟩

/-- Amos 3:7 (Pym 44, 1169). -/
def v0_37 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Gimel, .Lamed, .He],
    [.Samekh, .Vav, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 44 ∧ verseTotal .Hebrew v0_37 = 1169 := ⟨rfl, rfl⟩

/-- Amos 3:8 (Pym 34, 1263). -/
def v0_38 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Yod, .He],
    [.Shin, .Alef, .Gimel],
    [.Mem, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Resh, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Bet, .Alef]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 34 ∧ verseTotal .Hebrew v0_38 = 1263 := ⟨rfl, rfl⟩

/-- Amos 3:9 (Pym 88, 6923). -/
def v0_39 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav],
    [.Bet, .Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.He, .Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Resh, .Alef, .Vav],
    [.Mem, .He, .Vav, .Mem, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Vav, .Ayin, .Shin, .Vav, .Qof, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .He]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 88 ∧ verseTotal .Hebrew v0_39 = 6923 := ⟨rfl, rfl⟩

/-- Amos 3:10 (Pym 45, 2627). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Nun, .Kaf, .Het, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Het, .Mem, .Samekh],
    [.Vav, .Shin, .Dalet],
    [.Bet, .Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 45 ∧ verseTotal .Hebrew v0_40 = 2627 := ⟨rfl, rfl⟩

/-- Amos 3:11 (Pym 51, 2339). -/
def v0_41 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Resh],
    [.Vav, .Samekh, .Bet, .Yod, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Vav, .Resh, .Dalet],
    [.Mem, .Mem, .KafFinal],
    [.Ayin, .Zayin, .KafFinal],
    [.Vav, .Nun, .Bet, .Zayin, .Vav],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 51 ∧ verseTotal .Hebrew v0_41 = 2339 := ⟨rfl, rfl⟩

/-- Amos 3:12 (Pym 87, 6113). -/
def v0_42 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Yod, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Mem, .Pe, .Yod],
    [.He, .Alef, .Resh, .Yod],
    [.Shin, .Tav, .Yod],
    [.Kaf, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Dalet, .Lamed],
    [.Alef, .Zayin, .NunFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Nun, .Tsadi, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Bet, .Pe, .Alef, .Tav],
    [.Mem, .Tet, .He],
    [.Vav, .Bet, .Dalet, .Mem, .Shin, .Qof],
    [.Ayin, .Resh, .Shin]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 87 ∧ verseTotal .Hebrew v0_42 = 6113 := ⟨rfl, rfl⟩

/-- Amos 3:13 (Pym 39, 1845). -/
def v0_43 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .He, .Ayin, .Yod, .Dalet, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 39 ∧ verseTotal .Hebrew v0_43 = 1845 := ⟨rfl, rfl⟩

/-- Amos 3:14 (Pym 67, 4455). -/
def v0_44 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Pe, .Qof, .Dalet, .Yod],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Nun, .Gimel, .Dalet, .Ayin, .Vav],
    [.Qof, .Resh, .Nun, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Lamed, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 67 ∧ verseTotal .Hebrew v0_44 = 4455 := ⟨rfl, rfl⟩

/-- Amos 3:15 (Pym 52, 3632). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Het, .Resh, .PeFinal],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Qof, .Yod, .TsadiFinal],
    [.Vav, .Alef, .Bet, .Dalet, .Vav],
    [.Bet, .Tav, .Yod],
    [.He, .Shin, .NunFinal],
    [.Vav, .Samekh, .Pe, .Vav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 52 ∧ verseTotal .Hebrew v0_45 = 3632 := ⟨rfl, rfl⟩

/-- Amos 4:1 (Pym 75, 6436). -/
def v0_46 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Pe, .Resh, .Vav, .Tav],
    [.He, .Bet, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .He, .Resh],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Shin, .Qof, .Vav, .Tav],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.He, .Resh, .Tsadi, .Tsadi, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .He],
    [.Vav, .Nun, .Shin, .Tav, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 75 ∧ verseTotal .Hebrew v0_46 = 6436 := ⟨rfl, rfl⟩

/-- Amos 4:2 (Pym 66, 4095). -/
def v0_47 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Dalet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Tsadi, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .Kaf, .NunFinal],
    [.Bet, .Samekh, .Yod, .Resh, .Vav, .Tav],
    [.Dalet, .Vav, .Gimel, .He]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 66 ∧ verseTotal .Hebrew v0_47 = 4095 := ⟨rfl, rfl⟩

/-- Amos 4:3 (Pym 40, 2584). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Tav, .Tsadi, .Alef, .Nun, .He],
    [.Alef, .Shin, .He],
    [.Nun, .Gimel, .Dalet, .He],
    [.Vav, .He, .Shin, .Lamed, .Kaf, .Tav, .Nun, .He],
    [.He, .He, .Resh, .Mem, .Vav, .Nun, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 40 ∧ verseTotal .Hebrew v0_48 = 2584 := ⟨rfl, rfl⟩

/-- Amos 4:4 (Pym 59, 4367). -/
def v0_49 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Pe, .Shin, .Ayin, .Vav],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.He, .Resh, .Bet, .Vav],
    [.Lamed, .Pe, .Shin, .Ayin],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Zayin, .Bet, .Het, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 59 ∧ verseTotal .Hebrew v0_49 = 4367 := ⟨rfl, rfl⟩

/-- Amos 4:5 (Pym 56, 3447). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Tet, .Resh],
    [.Mem, .Het, .Mem, .TsadiFinal],
    [.Tav, .Vav, .Dalet, .He],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Nun, .Dalet, .Bet, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .He, .Bet, .Tav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 56 ∧ verseTotal .Hebrew v0_50 = 3447 := ⟨rfl, rfl⟩

/-- Amos 4:6 (Pym 65, 4108). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Nun, .Qof, .Yod, .Vav, .NunFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Het, .Samekh, .Resh],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Tav, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 65 ∧ verseTotal .Hebrew v0_51 = 4108 := ⟨rfl, rfl⟩

/-- Amos 4:7 (Pym 104, 8971). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Nun, .Ayin, .Tav, .Yod],
    [.Mem, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Shin, .MemFinal],
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Shin, .Lamed, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Qof, .Tsadi, .Yod, .Resh],
    [.Vav, .He, .Mem, .Tet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Alef, .Het, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Alef, .Het, .Tav],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Tet, .Yod, .Resh],
    [.Het, .Lamed, .Qof, .He],
    [.Alef, .Het, .Tav],
    [.Tav, .Mem, .Tet, .Resh],
    [.Vav, .Het, .Lamed, .Qof, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Tet, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Tav, .Yod, .Bet, .Shin]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 104 ∧ verseTotal .Hebrew v0_52 = 8971 := ⟨rfl, rfl⟩

/-- Amos 4:8 (Pym 56, 5183). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Ayin, .Vav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Alef, .Het, .Tav],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Tav, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 56 ∧ verseTotal .Hebrew v0_53 = 5183 := ⟨rfl, rfl⟩

/-- Amos 4:9 (Pym 80, 5316). -/
def v0_54 : VerseOf .Hebrew := [
    [.He, .Kaf, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Shin, .Dalet, .Pe, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Resh, .Qof, .Vav, .NunFinal],
    [.He, .Resh, .Bet, .Vav, .Tav],
    [.Gimel, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Alef, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Zayin, .Yod, .Tav, .Yod, .Kaf, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.He, .Gimel, .Zayin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Tav, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 80 ∧ verseTotal .Hebrew v0_54 = 5316 := ⟨rfl, rfl⟩

/-- Amos 4:10 (Pym 84, 5068). -/
def v0_55 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Gimel, .Tav, .Yod],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Het, .Vav, .Resh, .Yod, .Kaf, .MemFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Bet, .Yod],
    [.Samekh, .Vav, .Samekh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Ayin, .Lamed, .He],
    [.Bet, .Alef, .Shin],
    [.Mem, .Het, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Alef, .Pe, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Tav, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 84 ∧ verseTotal .Hebrew v0_55 = 5068 := ⟨rfl, rfl⟩

/-- Amos 4:11 (Pym 65, 4678). -/
def v0_56 : VerseOf .Hebrew := [
    [.He, .Pe, .Kaf, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Kaf, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Resh, .He],
    [.Vav, .Tav, .He, .Yod, .Vav],
    [.Kaf, .Alef, .Vav, .Dalet],
    [.Mem, .Tsadi, .Lamed],
    [.Mem, .Shin, .Resh, .Pe, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Tav, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 65 ∧ verseTotal .Hebrew v0_56 = 4678 := ⟨rfl, rfl⟩

/-- Amos 4:12 (Pym 49, 3547). -/
def v0_57 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.He, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 49 ∧ verseTotal .Hebrew v0_57 = 3547 := ⟨rfl, rfl⟩

/-- Amos 4:13 (Pym 73, 4609). -/
def v0_58 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.He, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Alef],
    [.Resh, .Vav, .Het],
    [.Vav, .Mem, .Gimel, .Yod, .Dalet],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Mem, .He],
    [.Shin, .Het, .Vav],
    [.Ayin, .Shin, .He],
    [.Shin, .Het, .Resh],
    [.Ayin, .Yod, .Pe, .He],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Mem, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 73 ∧ verseTotal .Hebrew v0_58 = 4609 := ⟨rfl, rfl⟩

/-- Amos 5:1 (Pym 40, 3266). -/
def v0_59 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Shin, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Qof, .Yod, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 40 ∧ verseTotal .Hebrew v0_59 = 3266 := ⟨rfl, rfl⟩

/-- Amos 5:2 (Pym 43, 3447). -/
def v0_60 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Lamed, .He],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Yod, .PeFinal],
    [.Qof, .Vav, .MemFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Tet, .Shin, .He],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .He],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Yod, .Mem, .He]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 43 ∧ verseTotal .Hebrew v0_60 = 3447 := ⟨rfl, rfl⟩

/-- Amos 5:3 (Pym 63, 5279). -/
def v0_61 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Yod, .Tsadi, .Alef, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Tav, .Shin, .Alef, .Yod, .Resh],
    [.Mem, .Alef, .He],
    [.Vav, .He, .Yod, .Vav, .Tsadi, .Alef, .Tav],
    [.Mem, .Alef, .He],
    [.Tav, .Shin, .Alef, .Yod, .Resh],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 63 ∧ verseTotal .Hebrew v0_61 = 5279 := ⟨rfl, rfl⟩

/-- Amos 5:4 (Pym 30, 1905). -/
def v0_62 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Resh, .Shin, .Vav, .Nun, .Yod],
    [.Vav, .Het, .Yod, .Vav]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 30 ∧ verseTotal .Hebrew v0_62 = 1905 := ⟨rfl, rfl⟩

/-- Amos 5:5 (Pym 67, 3950). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Dalet, .Resh, .Shin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Alef, .Vav],
    [.Vav, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh, .Vav],
    [.Kaf, .Yod],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Gimel, .Lamed, .He],
    [.Yod, .Gimel, .Lamed, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Vav, .NunFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 67 ∧ verseTotal .Hebrew v0_63 = 3950 := ⟨rfl, rfl⟩

/-- Amos 5:6 (Pym 49, 2793). -/
def v0_64 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Yod, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Tsadi, .Lamed, .Het],
    [.Kaf, .Alef, .Shin],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Kaf, .Bet, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 49 ∧ verseTotal .Hebrew v0_64 = 2793 := ⟨rfl, rfl⟩

/-- Amos 5:7 (Pym 29, 1379). -/
def v0_65 : VerseOf .Hebrew := [
    [.He, .He, .Pe, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Ayin, .Nun, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .Yod, .Het, .Vav]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 29 ∧ verseTotal .Hebrew v0_65 = 1379 := ⟨rfl, rfl⟩

/-- Amos 5:8 (Pym 71, 3876). -/
def v0_66 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Kaf, .Yod, .Mem, .He],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .He, .Pe, .KafFinal],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.He, .Het, .Shin, .Yod, .KafFinal],
    [.He, .Qof, .Vav, .Resh, .Alef],
    [.Lamed, .Mem, .Yod],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 71 ∧ verseTotal .Hebrew v0_66 = 3876 := ⟨rfl, rfl⟩

/-- Amos 5:9 (Pym 25, 1332). -/
def v0_67 : VerseOf .Hebrew := [
    [.He, .Mem, .Bet, .Lamed, .Yod, .Gimel],
    [.Shin, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Zayin],
    [.Vav, .Shin, .Dalet],
    [.Ayin, .Lamed],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 25 ∧ verseTotal .Hebrew v0_67 = 1332 := ⟨rfl, rfl⟩

/-- Amos 5:10 (Pym 26, 2203). -/
def v0_68 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Alef, .Vav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Mem, .Vav, .Kaf, .Yod, .Het],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Yod, .Tav, .Ayin, .Bet, .Vav]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 26 ∧ verseTotal .Hebrew v0_68 = 2203 := ⟨rfl, rfl⟩

/-- Amos 5:11 (Pym 77, 7057). -/
def v0_69 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Ayin, .NunFinal],
    [.Bet, .Vav, .Shin, .Samekh, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Lamed],
    [.Vav, .Mem, .Shin, .Alef, .Tav],
    [.Bet, .Resh],
    [.Tav, .Qof, .Het, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Bet, .Tav, .Yod],
    [.Gimel, .Zayin, .Yod, .Tav],
    [.Bet, .Nun, .Yod, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Vav],
    [.Bet, .MemFinal],
    [.Kaf, .Resh, .Mem, .Yod],
    [.Het, .Mem, .Dalet],
    [.Nun, .Tet, .Ayin, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Vav],
    [.Alef, .Tav],
    [.Yod, .Yod, .Nun, .MemFinal]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 77 ∧ verseTotal .Hebrew v0_69 = 7057 := ⟨rfl, rfl⟩

/-- Amos 5:12 (Pym 60, 3909). -/
def v0_70 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Pe, .Shin, .Ayin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Het, .Tet, .Alef, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tsadi, .Resh, .Resh, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Qof, .Het, .Yod],
    [.Kaf, .Pe, .Resh],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Tet, .Vav]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 60 ∧ verseTotal .Hebrew v0_70 = 3909 := ⟨rfl, rfl⟩

/-- Amos 5:13 (Pym 29, 1843). -/
def v0_71 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Yod, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tav],
    [.Resh, .Ayin, .He],
    [.He, .Yod, .Alef]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 29 ∧ verseTotal .Hebrew v0_71 = 1843 := ⟨rfl, rfl⟩

/-- Amos 5:14 (Pym 52, 3783). -/
def v0_72 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Shin, .Vav],
    [.Tet, .Vav, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Resh, .Ayin],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Yod, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 52 ∧ verseTotal .Hebrew v0_72 = 3783 := ⟨rfl, rfl⟩

/-- Amos 5:15 (Pym 58, 3588). -/
def v0_73 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Alef, .Vav],
    [.Resh, .Ayin],
    [.Vav, .Alef, .He, .Bet, .Vav],
    [.Tet, .Vav, .Bet],
    [.Vav, .He, .Tsadi, .Yod, .Gimel, .Vav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Het, .Nun, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 58 ∧ verseTotal .Hebrew v0_73 = 3588 := ⟨rfl, rfl⟩

/-- Amos 5:16 (Pym 83, 3685). -/
def v0_74 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Resh, .Het, .Bet, .Vav, .Tav],
    [.Mem, .Samekh, .Pe, .Dalet],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Vav],
    [.He, .Vav],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Kaf, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Lamed],
    [.Vav, .Mem, .Samekh, .Pe, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod],
    [.Nun, .He, .Yod]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 83 ∧ verseTotal .Hebrew v0_74 = 3685 := ⟨rfl, rfl⟩

/-- Amos 5:17 (Pym 31, 1446). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Mem, .Samekh, .Pe, .Dalet],
    [.Kaf, .Yod],
    [.Alef, .Ayin, .Bet, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 31 ∧ verseTotal .Hebrew v0_75 = 1446 := ⟨rfl, rfl⟩

/-- Amos 5:18 (Pym 46, 1849). -/
def v0_76 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.He, .Mem, .Tav, .Alef, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Resh]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 46 ∧ verseTotal .Hebrew v0_76 = 1849 := ⟨rfl, rfl⟩

/-- Amos 5:19 (Pym 56, 3262). -/
def v0_77 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Nun, .Vav, .Samekh],
    [.Alef, .Yod, .Shin],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .Yod],
    [.Vav, .Pe, .Gimel, .Ayin, .Vav],
    [.He, .Dalet, .Bet],
    [.Vav, .Bet, .Alef],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.Vav, .Nun, .Shin, .Kaf, .Vav],
    [.He, .Nun, .Het, .Shin]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 56 ∧ verseTotal .Hebrew v0_77 = 3262 := ⟨rfl, rfl⟩

/-- Amos 5:20 (Pym 31, 938). -/
def v0_78 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Het, .Shin, .KafFinal],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Resh],
    [.Vav, .Alef, .Pe, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Gimel, .He],
    [.Lamed, .Vav]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 31 ∧ verseTotal .Hebrew v0_78 = 938 := ⟨rfl, rfl⟩

/-- Amos 5:21 (Pym 30, 2441). -/
def v0_79 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Mem, .Alef, .Samekh, .Tav, .Yod],
    [.Het, .Gimel, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Resh, .Yod, .Het],
    [.Bet, .Ayin, .Tsadi, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 30 ∧ verseTotal .Hebrew v0_79 = 2441 := ⟨rfl, rfl⟩

/-- Amos 5:22 (Pym 45, 2774). -/
def v0_80 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Lamed, .Vav],
    [.Lamed, .Yod],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Mem, .Nun, .Het, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Resh, .Yod, .Alef, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Yod, .Tet]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 45 ∧ verseTotal .Hebrew v0_80 = 2774 := ⟨rfl, rfl⟩

/-- Amos 5:23 (Pym 31, 2253). -/
def v0_81 : VerseOf .Hebrew := [
    [.He, .Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.He, .Mem, .Vav, .NunFinal],
    [.Shin, .Resh, .Yod, .KafFinal],
    [.Vav, .Zayin, .Mem, .Resh, .Tav],
    [.Nun, .Bet, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Mem, .Ayin]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 31 ∧ verseTotal .Hebrew v0_81 = 2253 := ⟨rfl, rfl⟩

/-- Amos 5:24 (Pym 25, 1362). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Kaf, .Nun, .Het, .Lamed],
    [.Alef, .Yod, .Tav, .NunFinal]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 25 ∧ verseTotal .Hebrew v0_82 = 1362 := ⟨rfl, rfl⟩

/-- Amos 5:25 (Pym 40, 2848). -/
def v0_83 : VerseOf .Hebrew := [
    [.He, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.He, .Gimel, .Shin, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 40 ∧ verseTotal .Hebrew v0_83 = 2848 := ⟨rfl, rfl⟩

/-- Amos 5:26 (Pym 51, 4122). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Yod, .Vav, .NunFinal],
    [.Tsadi, .Lamed, .Mem, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Vav, .Kaf, .Bet],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 51 ∧ verseTotal .Hebrew v0_84 = 4122 := ⟨rfl, rfl⟩

/-- Amos 5:27 (Pym 40, 2638). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .He, .Lamed, .Alef, .He],
    [.Lamed, .Dalet, .Mem, .Shin, .Qof],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 40 ∧ verseTotal .Hebrew v0_85 = 2638 := ⟨rfl, rfl⟩

/-- Amos 6:1 (Pym 59, 3698). -/
def v0_86 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.He, .Shin, .Alef, .Nun, .Nun, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .He, .Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Nun, .Qof, .Bet, .Yod],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 59 ∧ verseTotal .Hebrew v0_86 = 3698 := ⟨rfl, rfl⟩

/-- Amos 6:2 (Pym 71, 4375). -/
def v0_87 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh, .Vav],
    [.Kaf, .Lamed, .Nun, .He],
    [.Vav, .Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Het, .Mem, .Tav],
    [.Resh, .Bet, .He],
    [.Vav, .Resh, .Dalet, .Vav],
    [.Gimel, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .MemFinal],
    [.Resh, .Bet],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.Mem, .Gimel, .Bet, .Lamed, .Kaf, .MemFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 71 ∧ verseTotal .Hebrew v0_87 = 4375 := ⟨rfl, rfl⟩

/-- Amos 6:3 (Pym 25, 2090). -/
def v0_88 : VerseOf .Hebrew := [
    [.He, .Mem, .Nun, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Resh, .Ayin],
    [.Vav, .Tav, .Gimel, .Yod, .Shin, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav],
    [.Het, .Mem, .Samekh]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 25 ∧ verseTotal .Hebrew v0_88 = 2090 := ⟨rfl, rfl⟩

/-- Amos 6:4 (Pym 56, 4247). -/
def v0_89 : VerseOf .Hebrew := [
    [.He, .Shin, .Kaf, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .Vav, .Tav],
    [.Shin, .NunFinal],
    [.Vav, .Samekh, .Resh, .Het, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Resh, .Shin, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Ayin, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Mem, .Resh, .Bet, .Qof]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 56 ∧ verseTotal .Hebrew v0_89 = 4247 := ⟨rfl, rfl⟩

/-- Amos 6:5 (Pym 32, 1626). -/
def v0_90 : VerseOf .Hebrew := [
    [.He, .Pe, .Resh, .Tet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Nun, .Bet, .Lamed],
    [.Kaf, .Dalet, .Vav, .Yod, .Dalet],
    [.Het, .Shin, .Bet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.Shin, .Yod, .Resh]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 32 ∧ verseTotal .Hebrew v0_90 = 1626 := ⟨rfl, rfl⟩

/-- Amos 6:6 (Pym 46, 3794). -/
def v0_91 : VerseOf .Hebrew := [
    [.He, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Mem, .Zayin, .Resh, .Qof, .Yod],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Yod, .Mem, .Shin, .Het, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Het, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 46 ∧ verseTotal .Hebrew v0_91 = 3794 := ⟨rfl, rfl⟩

/-- Amos 6:7 (Pym 31, 2055). -/
def v0_92 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Ayin, .Tav, .He],
    [.Yod, .Gimel, .Lamed, .Vav],
    [.Bet, .Resh, .Alef, .Shin],
    [.Gimel, .Lamed, .Yod, .MemFinal],
    [.Vav, .Samekh, .Resh],
    [.Mem, .Resh, .Zayin, .Het],
    [.Samekh, .Resh, .Vav, .Het, .Yod, .MemFinal]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 31 ∧ verseTotal .Hebrew v0_92 = 2055 := ⟨rfl, rfl⟩

/-- Amos 6:8 (Pym 79, 5300). -/
def v0_93 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Pe, .Shin, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Mem, .Tav, .Alef, .Bet],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Tav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Alef, .Resh, .Mem, .Nun, .Tav, .Yod, .Vav],
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Vav, .He, .Samekh, .Gimel, .Resh, .Tav, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Mem, .Lamed, .Alef, .He]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 79 ∧ verseTotal .Hebrew v0_93 = 5300 := ⟨rfl, rfl⟩

/-- Amos 6:9 (Pym 31, 2544). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Tav, .Resh, .Vav],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Dalet],
    [.Vav, .Mem, .Tav, .Vav]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 31 ∧ verseTotal .Hebrew v0_94 = 2544 := ⟨rfl, rfl⟩

/-- Amos 6:10 (Pym 87, 5127). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Dalet, .Vav, .Dalet, .Vav],
    [.Vav, .Mem, .Samekh, .Resh, .Pe, .Vav],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Ayin, .Vav, .Dalet],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Pe, .Samekh],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Samekh],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .He, .Zayin, .Kaf, .Yod, .Resh],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 87 ∧ verseTotal .Hebrew v0_95 = 5127 := ⟨rfl, rfl⟩

/-- Amos 6:11 (Pym 46, 1947). -/
def v0_96 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Vav, .He],
    [.Vav, .He, .Kaf, .He],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Resh, .Samekh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.He, .Qof, .Tet, .NunFinal],
    [.Bet, .Qof, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 46 ∧ verseTotal .Hebrew v0_96 = 1947 := ⟨rfl, rfl⟩

/-- Amos 6:12 (Pym 56, 3833). -/
def v0_97 : VerseOf .Hebrew := [
    [.He, .Yod, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Bet, .Samekh, .Lamed, .Ayin],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Het, .Resh, .Vav, .Shin],
    [.Bet, .Bet, .Qof, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Pe, .Kaf, .Tav, .MemFinal],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Pe, .Resh, .Yod],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Lamed, .Lamed, .Ayin, .Nun, .He]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 56 ∧ verseTotal .Hebrew v0_97 = 3833 := ⟨rfl, rfl⟩

/-- Amos 6:13 (Pym 41, 1861). -/
def v0_98 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Het, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .Het, .Zayin, .Qof, .Nun, .Vav],
    [.Lamed, .Qof, .Het, .Nun, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Qof, .Resh, .Nun, .Yod, .MemFinal]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 41 ∧ verseTotal .Hebrew v0_98 = 1861 := ⟨rfl, rfl⟩

/-- Amos 6:14 (Pym 70, 3716). -/
def v0_99 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Lamed, .Het, .Tsadi, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Tav],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.He, .Ayin, .Resh, .Bet, .He]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 70 ∧ verseTotal .Hebrew v0_99 = 3716 := ⟨rfl, rfl⟩

/-- Amos 7:1 (Pym 56, 3370). -/
def v0_100 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.He, .Resh, .Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .He],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.Gimel, .Bet, .Yod],
    [.Bet, .Tav, .Het, .Lamed, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.He, .Lamed, .Qof, .Shin],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Qof, .Shin],
    [.Alef, .Het, .Resh],
    [.Gimel, .Zayin, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 56 ∧ verseTotal .Hebrew v0_100 = 3370 := ⟨rfl, rfl⟩

/-- Amos 7:2 (Pym 58, 2354). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Lamed, .Het],
    [.Nun, .Alef],
    [.Mem, .Yod],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Qof, .Tet, .NunFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 58 ∧ verseTotal .Hebrew v0_101 = 2354 := ⟨rfl, rfl⟩

/-- Amos 7:3 (Pym 25, 1350). -/
def v0_102 : VerseOf .Hebrew := [
    [.Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 25 ∧ verseTotal .Hebrew v0_102 = 1350 := ⟨rfl, rfl⟩

/-- Amos 7:4 (Pym 61, 3497). -/
def v0_103 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.He, .Resh, .Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .He],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Resh, .Bet],
    [.Bet, .Alef, .Shin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Tav, .He, .Vav, .MemFinal],
    [.Resh, .Bet, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Qof]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 61 ∧ verseTotal .Hebrew v0_103 = 3497 := ⟨rfl, rfl⟩

/-- Amos 7:5 (Pym 35, 1020). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Dalet, .Lamed],
    [.Nun, .Alef],
    [.Mem, .Yod],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Qof, .Tet, .NunFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 35 ∧ verseTotal .Hebrew v0_104 = 1020 := ⟨rfl, rfl⟩

/-- Amos 7:6 (Pym 34, 1474). -/
def v0_105 : VerseOf .Hebrew := [
    [.Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Gimel, .MemFinal],
    [.He, .Yod, .Alef],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 34 ∧ verseTotal .Hebrew v0_105 = 1474 := ⟨rfl, rfl⟩

/-- Amos 7:7 (Pym 35, 1288). -/
def v0_106 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.He, .Resh, .Alef, .Nun, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Het, .Vav, .Mem, .Tav],
    [.Alef, .Nun, .KafFinal],
    [.Vav, .Bet, .Yod, .Dalet, .Vav],
    [.Alef, .Nun, .KafFinal]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 35 ∧ verseTotal .Hebrew v0_106 = 1288 := ⟨rfl, rfl⟩

/-- Amos 7:8 (Pym 77, 3870). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Ayin, .Mem, .Vav, .Samekh],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .MemFinal],
    [.Alef, .Nun, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Bet, .Vav, .Resh],
    [.Lamed, .Vav]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 77 ∧ verseTotal .Hebrew v0_107 = 3870 := ⟨rfl, rfl⟩

/-- Amos 7:9 (Pym 48, 4097). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Vav],
    [.Bet, .Mem, .Vav, .Tav],
    [.Yod, .Shin, .Het, .Qof],
    [.Vav, .Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Het, .Resh, .Bet, .Vav],
    [.Vav, .Qof, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 48 ∧ verseTotal .Hebrew v0_108 = 4097 := ⟨rfl, rfl⟩

/-- Amos 7:10 (Pym 84, 5987). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Mem, .Tsadi, .Yod, .He],
    [.Kaf, .He, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Mem, .Vav, .Samekh],
    [.Bet, .Qof, .Resh, .Bet],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .He, .Kaf, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 84 ∧ verseTotal .Hebrew v0_109 = 5987 := ⟨rfl, rfl⟩

/-- Amos 7:11 (Pym 45, 2686). -/
def v0_110 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Ayin, .Mem, .Vav, .Samekh],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Mem, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .Lamed, .He],
    [.Yod, .Gimel, .Lamed, .He],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Vav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 45 ∧ verseTotal .Hebrew v0_110 = 2686 := ⟨rfl, rfl⟩

/-- Amos 7:12 (Pym 52, 2566). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Tsadi, .Yod, .He],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Vav, .Samekh],
    [.Het, .Zayin, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Resh, .Het],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Shin, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Tav, .Nun, .Bet, .Alef]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 52 ∧ verseTotal .Hebrew v0_111 = 2566 := ⟨rfl, rfl⟩

/-- Amos 7:13 (Pym 45, 2345). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .He, .Nun, .Bet, .Alef],
    [.Kaf, .Yod],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Yod, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 45 ∧ verseTotal .Hebrew v0_112 = 2345 := ⟨rfl, rfl⟩

/-- Amos 7:14 (Pym 63, 2167). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Ayin, .Mem, .Vav, .Samekh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Tsadi, .Yod, .He],
    [.Lamed, .Alef],
    [.Nun, .Bet, .Yod, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Yod, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Vav, .Qof, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Bet, .Vav, .Lamed, .Samekh],
    [.Shin, .Qof, .Mem, .Yod, .MemFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 63 ∧ verseTotal .Hebrew v0_113 = 2167 := ⟨rfl, rfl⟩

/-- Amos 7:15 (Pym 47, 1739). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 47 ∧ verseTotal .Hebrew v0_114 = 1739 := ⟨rfl, rfl⟩

/-- Amos 7:16 (Pym 49, 4361). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tet, .Yod, .PeFinal],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Het, .Qof]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 49 ∧ verseTotal .Hebrew v0_115 = 4361 := ⟨rfl, rfl⟩

/-- Amos 7:17 (Pym 96, 6509). -/
def v0_116 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Tav, .Zayin, .Nun, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Vav, .Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Bet, .Het, .Bet, .Lamed],
    [.Tav, .Het, .Lamed, .Qof],
    [.Vav, .Alef, .Tav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .He],
    [.Tet, .Mem, .Alef, .He],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .Lamed, .He],
    [.Yod, .Gimel, .Lamed, .He],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Vav]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 96 ∧ verseTotal .Hebrew v0_116 = 6509 := ⟨rfl, rfl⟩

/-- Amos 8:1 (Pym 26, 706). -/
def v0_117 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.He, .Resh, .Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Lamed, .Vav, .Bet],
    [.Qof, .Yod, .TsadiFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 26 ∧ verseTotal .Hebrew v0_117 = 706 := ⟨rfl, rfl⟩

/-- Amos 8:2 (Pym 71, 3391). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Ayin, .Mem, .Vav, .Samekh],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed, .Vav, .Bet],
    [.Qof, .Yod, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Alef],
    [.He, .Qof, .TsadiFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Bet, .Vav, .Resh],
    [.Lamed, .Vav]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 71 ∧ verseTotal .Hebrew v0_118 = 3391 := ⟨rfl, rfl⟩

/-- Amos 8:3 (Pym 55, 2493). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Shin, .Yod, .Resh, .Vav, .Tav],
    [.He, .Yod, .Kaf, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Bet],
    [.He, .Pe, .Gimel, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .KafFinal],
    [.He, .Samekh]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 55 ∧ verseTotal .Hebrew v0_119 = 2493 := ⟨rfl, rfl⟩

/-- Amos 8:4 (Pym 31, 2504). -/
def v0_120 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Zayin, .Alef, .Tav],
    [.He, .Shin, .Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Vav, .Lamed, .Shin, .Bet, .Yod, .Tav],
    [.Ayin, .Nun, .Vav, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 31 ∧ verseTotal .Hebrew v0_120 = 2504 := ⟨rfl, rfl⟩

/-- Amos 8:5 (Pym 72, 5582). -/
def v0_121 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Tav, .Yod],
    [.Yod, .Ayin, .Bet, .Resh],
    [.He, .Het, .Dalet, .Shin],
    [.Vav, .Nun, .Shin, .Bet, .Yod, .Resh, .He],
    [.Shin, .Bet, .Resh],
    [.Vav, .He, .Shin, .Bet, .Tav],
    [.Vav, .Nun, .Pe, .Tav, .Het, .He],
    [.Bet, .Resh],
    [.Lamed, .He, .Qof, .Tet, .Yod, .NunFinal],
    [.Alef, .Yod, .Pe, .He],
    [.Vav, .Lamed, .He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Shin, .Qof, .Lamed],
    [.Vav, .Lamed, .Ayin, .Vav, .Tav],
    [.Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 72 ∧ verseTotal .Hebrew v0_121 = 5582 := ⟨rfl, rfl⟩

/-- Amos 8:6 (Pym 40, 2307). -/
def v0_122 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Nun, .Vav, .Tav],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Nun, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Mem, .Pe, .Lamed],
    [.Bet, .Resh],
    [.Nun, .Shin, .Bet, .Yod, .Resh]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 40 ∧ verseTotal .Hebrew v0_122 = 2307 := ⟨rfl, rfl⟩

/-- Amos 8:7 (Pym 35, 1755). -/
def v0_123 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .MemFinal],
    [.Alef, .Shin, .Kaf, .Het],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 35 ∧ verseTotal .Hebrew v0_123 = 1755 := ⟨rfl, rfl⟩

/-- Amos 8:8 (Pym 60, 4293). -/
def v0_124 : VerseOf .Hebrew := [
    [.He, .Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Gimel, .Zayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Bet, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .He],
    [.Vav, .Ayin, .Lamed, .Tav, .He],
    [.Kaf, .Alef, .Resh],
    [.Kaf, .Lamed, .He],
    [.Vav, .Nun, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Nun, .Shin, .Qof, .He],
    [.Kaf, .Yod, .Alef, .Vav, .Resh],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 60 ∧ verseTotal .Hebrew v0_124 = 4293 := ⟨rfl, rfl⟩

/-- Amos 8:9 (Pym 57, 3034). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.He, .Shin, .Mem, .Shin],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Shin, .Kaf, .Tav, .Yod],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Vav, .Resh]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 57 ∧ verseTotal .Hebrew v0_125 = 3034 := ⟨rfl, rfl⟩

/-- Amos 8:10 (Pym 86, 5879). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Kaf, .Tav, .Yod],
    [.Het, .Gimel, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Bet, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Yod, .Resh, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Qof, .Yod, .Nun, .He],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .MemFinal],
    [.Shin, .Qof],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Qof, .Resh, .Het, .He],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .He],
    [.Kaf, .Alef, .Bet, .Lamed],
    [.Yod, .Het, .Yod, .Dalet],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Mem, .Resh]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 86 ∧ verseTotal .Hebrew v0_126 = 5879 := ⟨rfl, rfl⟩

/-- Amos 8:11 (Pym 73, 3572). -/
def v0_127 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Resh, .Ayin, .Bet],
    [.Lamed, .Lamed, .Het, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tsadi, .Mem, .Alef],
    [.Lamed, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 73 ∧ verseTotal .Hebrew v0_127 = 3572 := ⟨rfl, rfl⟩

/-- Amos 8:12 (Pym 51, 2542). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Ayin, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Mem, .Zayin, .Resh, .Het],
    [.Yod, .Shin, .Vav, .Tet, .Tet, .Vav],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 51 ∧ verseTotal .Hebrew v0_128 = 2542 := ⟨rfl, rfl⟩

/-- Amos 8:13 (Pym 38, 2864). -/
def v0_129 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Tav, .Tav, .Ayin, .Lamed, .Pe, .Nun, .He],
    [.He, .Bet, .Tav, .Vav, .Lamed, .Tav],
    [.He, .Yod, .Pe, .Vav, .Tav],
    [.Vav, .He, .Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Mem, .Alef]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 38 ∧ verseTotal .Hebrew v0_129 = 2864 := ⟨rfl, rfl⟩

/-- Amos 8:14 (Pym 59, 3481). -/
def v0_130 : VerseOf .Hebrew := [
    [.He, .Nun, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Alef, .Shin, .Mem, .Tav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Het, .Yod],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Dalet, .NunFinal],
    [.Vav, .Het, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 59 ∧ verseTotal .Hebrew v0_130 = 3481 := ⟨rfl, rfl⟩

/-- Amos 9:1 (Pym 97, 5730). -/
def v0_131 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .KafFinal],
    [.He, .Kaf, .Pe, .Tav, .Vav, .Resh],
    [.Vav, .Yod, .Resh, .Ayin, .Shin, .Vav],
    [.He, .Samekh, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Tsadi, .Ayin, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .He, .Resh, .Gimel],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Vav, .Samekh],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Samekh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Lamed, .He, .MemFinal],
    [.Pe, .Lamed, .Yod, .Tet]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 97 ∧ verseTotal .Hebrew v0_131 = 5730 := ⟨rfl, rfl⟩

/-- Amos 9:2 (Pym 43, 3155). -/
def v0_132 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Het, .Tav, .Resh, .Vav],
    [.Bet, .Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Shin, .MemFinal],
    [.Yod, .Dalet, .Yod],
    [.Tav, .Qof, .Het, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Vav, .Resh, .Yod, .Dalet, .MemFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 43 ∧ verseTotal .Hebrew v0_132 = 3155 := ⟨rfl, rfl⟩

/-- Amos 9:3 (Pym 73, 5384). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Het, .Bet, .Alef, .Vav],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Het, .Pe, .Shin],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Samekh, .Tav, .Resh, .Vav],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Qof, .Resh, .Qof, .Ayin],
    [.He, .Yod, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Nun, .Het, .Shin],
    [.Vav, .Nun, .Shin, .Kaf, .MemFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 73 ∧ verseTotal .Hebrew v0_133 = 5384 := ⟨rfl, rfl⟩

/-- Amos 9:4 (Pym 66, 3862). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Shin, .Bet, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Vav, .He, .Resh, .Gimel, .Tav, .MemFinal],
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Tet, .Vav, .Bet, .He]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 66 ∧ verseTotal .Hebrew v0_134 = 3862 := ⟨rfl, rfl⟩

/-- Amos 9:5 (Pym 69, 3802). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Nun, .Vav, .Gimel, .Ayin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Mem, .Vav, .Gimel],
    [.Vav, .Alef, .Bet, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Bet, .He],
    [.Vav, .Ayin, .Lamed, .Tav, .He],
    [.Kaf, .Yod, .Alef, .Resh],
    [.Kaf, .Lamed, .He],
    [.Vav, .Shin, .Qof, .Ayin, .He],
    [.Kaf, .Yod, .Alef, .Resh],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 69 ∧ verseTotal .Hebrew v0_135 = 3802 := ⟨rfl, rfl⟩

/-- Amos 9:6 (Pym 63, 3707). -/
def v0_136 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav, .Nun, .He],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav, .Vav],
    [.Vav, .Alef, .Gimel, .Dalet, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Samekh, .Dalet, .He],
    [.He, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Yod],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 63 ∧ verseTotal .Hebrew v0_136 = 3707 := ⟨rfl, rfl⟩

/-- Amos 9:7 (Pym 81, 6144). -/
def v0_137 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Kaf, .Bet, .Nun, .Yod],
    [.Kaf, .Shin, .Yod, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .Yod, .MemFinal],
    [.Mem, .Kaf, .Pe, .Tav, .Vav, .Resh],
    [.Vav, .Alef, .Resh, .MemFinal],
    [.Mem, .Qof, .Yod, .Resh]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 81 ∧ verseTotal .Hebrew v0_137 = 6144 := ⟨rfl, rfl⟩

/-- Amos 9:8 (Pym 80, 3990). -/
def v0_138 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.He, .Het, .Tet, .Alef, .He],
    [.Vav, .He, .Shin, .Mem, .Dalet, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Pe, .Samekh],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 80 ∧ verseTotal .Hebrew v0_138 = 3990 := ⟨rfl, rfl⟩

/-- Amos 9:9 (Pym 65, 4165). -/
def v0_139 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Vav, .He, .Nun, .Ayin, .Vav, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Nun, .Vav, .Ayin],
    [.Bet, .Kaf, .Bet, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Tsadi, .Resh, .Vav, .Resh],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 65 ∧ verseTotal .Hebrew v0_139 = 4165 := ⟨rfl, rfl⟩

/-- Amos 9:10 (Pym 46, 2894). -/
def v0_140 : VerseOf .Hebrew := [
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Mem, .Vav, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Yod],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Yod, .Shin],
    [.Vav, .Tav, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Dalet, .Yod, .Nun, .Vav],
    [.He, .Resh, .Ayin, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 46 ∧ verseTotal .Hebrew v0_140 = 2894 := ⟨rfl, rfl⟩

/-- Amos 9:11 (Pym 66, 4702). -/
def v0_141 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Samekh, .Kaf, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Nun, .Pe, .Lamed, .Tav],
    [.Vav, .Gimel, .Dalet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Resh, .Tsadi, .Yod, .He, .NunFinal],
    [.Vav, .He, .Resh, .Samekh, .Tav, .Yod, .Vav],
    [.Alef, .Qof, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Tav, .Yod, .He],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 66 ∧ verseTotal .Hebrew v0_141 = 4702 := ⟨rfl, rfl⟩

/-- Amos 9:12 (Pym 56, 4456). -/
def v0_142 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Zayin, .Alef, .Tav]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 56 ∧ verseTotal .Hebrew v0_142 = 4456 := ⟨rfl, rfl⟩

/-- Amos 9:13 (Pym 79, 4666). -/
def v0_143 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Gimel, .Shin],
    [.Het, .Vav, .Resh, .Shin],
    [.Bet, .Qof, .Tsadi, .Resh],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .KafFinal],
    [.He, .Zayin, .Resh, .Ayin],
    [.Vav, .He, .Tet, .Yod, .Pe, .Vav],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Ayin, .Samekh, .Yod, .Samekh],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Tav, .Tav, .Mem, .Vav, .Gimel, .Gimel, .Nun, .He]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 79 ∧ verseTotal .Hebrew v0_143 = 4666 := ⟨rfl, rfl⟩

/-- Amos 9:14 (Pym 77, 7306). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Vav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Nun, .Shin, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Nun, .Tet, .Ayin, .Vav],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Vav],
    [.Alef, .Tav],
    [.Yod, .Yod, .Nun, .MemFinal],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Gimel, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 77 ∧ verseTotal .Hebrew v0_144 = 7306 := ⟨rfl, rfl⟩

/-- Amos 9:15 (Pym 55, 4447). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Nun, .Tav, .Shin, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 55 ∧ verseTotal .Hebrew v0_145 = 4447 := ⟨rfl, rfl⟩
