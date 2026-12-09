/-!
# The Tapestry — Tanakh 26-Mal, part 1 of 1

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


/-- Malachi 1:1 (Pym 25, 1262). -/
def v0_0 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 25 ∧ verseTotal .Hebrew v0_0 = 1262 := ⟨rfl, rfl⟩

/-- Malachi 1:2 (Pym 62, 3697). -/
def v0_1 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Mem, .He],
    [.Alef, .He, .Bet, .Tav, .Nun, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Het],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .He, .Bet],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 62 ∧ verseTotal .Hebrew v0_1 = 3697 := ⟨rfl, rfl⟩

/-- Malachi 1:3 (Pym 43, 4941). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Yod, .Vav],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Tav, .Nun, .Vav, .Tav],
    [.Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 43 ∧ verseTotal .Hebrew v0_2 = 4941 := ⟨rfl, rfl⟩

/-- Malachi 1:4 (Pym 96, 5908). -/
def v0_3 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Resh, .Shin, .Shin, .Nun, .Vav],
    [.Vav, .Nun, .Shin, .Vav, .Bet],
    [.Vav, .Nun, .Bet, .Nun, .He],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Mem, .He],
    [.Yod, .Bet, .Nun, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .He, .Resh, .Vav, .Samekh],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Resh, .Shin, .Ayin, .He],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 96 ∧ verseTotal .Hebrew v0_3 = 5908 := ⟨rfl, rfl⟩

/-- Malachi 1:5 (Pym 43, 2791). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 43 ∧ verseTotal .Hebrew v0_4 = 2791 := ⟨rfl, rfl⟩

/-- Malachi 1:6 (Pym 100, 3836). -/
def v0_5 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Yod, .Kaf, .Bet, .Dalet],
    [.Alef, .Bet],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Bet],
    [.Alef, .Nun, .Yod],
    [.Alef, .Yod, .He],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Dalet, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Yod, .He],
    [.Mem, .Vav, .Resh, .Alef, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Vav, .Zayin, .Yod],
    [.Shin, .Mem, .Yod],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Mem, .He],
    [.Bet, .Zayin, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 100 ∧ verseTotal .Hebrew v0_5 = 3836 := ⟨rfl, rfl⟩

/-- Malachi 1:7 (Pym 56, 2359). -/
def v0_6 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Yod, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Mem, .Gimel, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Mem, .He],
    [.Gimel, .Alef, .Lamed, .Nun, .Vav, .KafFinal],
    [.Bet, .Alef, .Mem, .Resh, .Kaf, .MemFinal],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Bet, .Zayin, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 56 ∧ verseTotal .Hebrew v0_6 = 2359 := ⟨rfl, rfl⟩

/-- Malachi 1:8 (Pym 81, 5223). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Gimel, .Shin, .Vav, .NunFinal],
    [.Ayin, .Vav, .Resh],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Alef, .Yod, .NunFinal],
    [.Resh, .Ayin],
    [.Vav, .Kaf, .Yod],
    [.Tav, .Gimel, .Yod, .Shin, .Vav],
    [.Pe, .Samekh, .Het],
    [.Vav, .Het, .Lamed, .He],
    [.Alef, .Yod, .NunFinal],
    [.Resh, .Ayin],
    [.He, .Qof, .Resh, .Yod, .Bet, .He, .Vav],
    [.Nun, .Alef],
    [.Lamed, .Pe, .Het, .Tav, .KafFinal],
    [.He, .Yod, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Vav],
    [.He, .Yod, .Shin, .Alef],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 81 ∧ verseTotal .Hebrew v0_7 = 5223 := ⟨rfl, rfl⟩

/-- Malachi 1:9 (Pym 55, 3181). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Het, .Lamed, .Vav],
    [.Nun, .Alef],
    [.Pe, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Het, .Nun, .Nun, .Vav],
    [.Mem, .Yod, .Dalet, .Kaf, .MemFinal],
    [.He, .Yod, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.He, .Yod, .Shin, .Alef],
    [.Mem, .Kaf, .MemFinal],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 55 ∧ verseTotal .Hebrew v0_8 = 3181 := ⟨rfl, rfl⟩

/-- Malachi 1:10 (Pym 72, 3394). -/
def v0_9 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Gimel, .MemFinal],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Yod, .Samekh, .Gimel, .Resh],
    [.Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Yod, .Resh, .Vav],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Het, .Nun, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Yod],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Kaf, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Tsadi, .He],
    [.Mem, .Yod, .Dalet, .Kaf, .MemFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 72 ∧ verseTotal .Hebrew v0_9 = 3394 := ⟨rfl, rfl⟩

/-- Malachi 1:11 (Pym 85, 4454). -/
def v0_10 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Mem, .Bet, .Vav, .Alef, .Vav],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Shin, .Mem, .Yod],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Qof, .Tet, .Resh],
    [.Mem, .Gimel, .Shin],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Tet, .He, .Vav, .Resh, .He],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Shin, .Mem, .Yod],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 85 ∧ verseTotal .Hebrew v0_10 = 4454 := ⟨rfl, rfl⟩

/-- Malachi 1:12 (Pym 48, 2055). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Mem, .Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.Bet, .Alef, .Mem, .Resh, .Kaf, .MemFinal],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Gimel, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Nun, .Yod, .Bet, .Vav],
    [.Nun, .Bet, .Zayin, .He],
    [.Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 48 ∧ verseTotal .Hebrew v0_11 = 2055 := ⟨rfl, rfl⟩

/-- Malachi 1:13 (Pym 95, 6519). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.He, .Nun, .He],
    [.Mem, .Tav, .Lamed, .Alef, .He],
    [.Vav, .He, .Pe, .Het, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .He, .Bet, .Alef, .Tav, .MemFinal],
    [.Gimel, .Zayin, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Vav, .Lamed, .He],
    [.Vav, .He, .Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.He, .Alef, .Resh, .Tsadi, .He],
    [.Alef, .Vav, .Tav, .He],
    [.Mem, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 95 ∧ verseTotal .Hebrew v0_12 = 6519 := ⟨rfl, rfl⟩

/-- Malachi 1:14 (Pym 74, 4134). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Vav, .Resh],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Vav, .Yod, .Shin],
    [.Bet, .Ayin, .Dalet, .Resh, .Vav],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Nun, .Dalet, .Resh],
    [.Vav, .Zayin, .Bet, .Het],
    [.Mem, .Shin, .Het, .Tav],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Mem, .Yod],
    [.Nun, .Vav, .Resh, .Alef],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 74 ∧ verseTotal .Hebrew v0_13 = 4134 := ⟨rfl, rfl⟩

/-- Malachi 2:1 (Pym 24, 1271). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 24 ∧ verseTotal .Hebrew v0_14 = 1271 := ⟨rfl, rfl⟩

/-- Malachi 2:2 (Pym 102, 8396). -/
def v0_15 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Lamed, .Tav, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Alef, .Resh, .He],
    [.Vav, .Alef, .Resh, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Kaf, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Resh, .Vav, .Tav, .Yod, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .Kaf, .MemFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 102 ∧ verseTotal .Hebrew v0_15 = 8396 := ⟨rfl, rfl⟩

/-- Malachi 2:3 (Pym 52, 4200). -/
def v0_16 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Gimel, .Ayin, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .Resh, .Ayin],
    [.Vav, .Zayin, .Resh, .Yod, .Tav, .Yod],
    [.Pe, .Resh, .Shin],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Pe, .Resh, .Shin],
    [.Het, .Gimel, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 52 ∧ verseTotal .Hebrew v0_16 = 4200 := ⟨rfl, rfl⟩

/-- Malachi 2:4 (Pym 56, 4655). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Vav, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 56 ∧ verseTotal .Hebrew v0_17 = 4655 := ⟨rfl, rfl⟩

/-- Malachi 2:5 (Pym 55, 3982). -/
def v0_18 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Tav, .Vav],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav, .Nun, .MemFinal],
    [.Lamed, .Vav],
    [.Mem, .Vav, .Resh, .Alef],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Nun, .Yod],
    [.Vav, .Mem, .Pe, .Nun, .Yod],
    [.Shin, .Mem, .Yod],
    [.Nun, .Het, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 55 ∧ verseTotal .Hebrew v0_18 = 3982 := ⟨rfl, rfl⟩

/-- Malachi 2:6 (Pym 64, 5246). -/
def v0_19 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Resh, .Tav],
    [.Alef, .Mem, .Tav],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Pe, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Shin, .Pe, .Tav, .Yod, .Vav],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Bet, .Mem, .Yod, .Shin, .Vav, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .Resh, .Bet, .Yod, .MemFinal],
    [.He, .Shin, .Yod, .Bet],
    [.Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 64 ∧ verseTotal .Hebrew v0_19 = 5246 := ⟨rfl, rfl⟩

/-- Malachi 2:7 (Pym 50, 3759). -/
def v0_20 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Pe, .Tav, .Yod],
    [.Kaf, .He, .NunFinal],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Tav, .Vav, .Resh, .He],
    [.Yod, .Bet, .Qof, .Shin, .Vav],
    [.Mem, .Pe, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Vav, .Alef]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 50 ∧ verseTotal .Hebrew v0_20 = 3759 := ⟨rfl, rfl⟩

/-- Malachi 2:8 (Pym 53, 5303). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Samekh, .Resh, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.He, .Kaf, .Shin, .Lamed, .Tav, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Resh, .He],
    [.Shin, .Het, .Tav, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.He, .Lamed, .Vav, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 53 ∧ verseTotal .Hebrew v0_21 = 5303 := ⟨rfl, rfl⟩

/-- Malachi 2:9 (Pym 68, 5358). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Bet, .Zayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Pe, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Pe, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .Nun, .Kaf, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Vav, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Resh, .He]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 68 ∧ verseTotal .Hebrew v0_22 = 5358 := ⟨rfl, rfl⟩

/-- Malachi 2:10 (Pym 58, 2235). -/
def v0_23 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Bet],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Kaf, .Lamed, .Nun, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Bet, .Resh, .Alef, .Nun, .Vav],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Nun, .Bet, .Gimel, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Lamed, .Het, .Lamed, .Lamed],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 58 ∧ verseTotal .Hebrew v0_23 = 2235 := ⟨rfl, rfl⟩

/-- Malachi 2:11 (Pym 68, 4373). -/
def v0_24 : VerseOf .Hebrew := [
    [.Bet, .Gimel, .Dalet, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .He],
    [.Nun, .Ayin, .Shin, .Tav, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Lamed, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet],
    [.Vav, .Bet, .Ayin, .Lamed],
    [.Bet, .Tav],
    [.Alef, .Lamed],
    [.Nun, .Kaf, .Resh]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 68 ∧ verseTotal .Hebrew v0_24 = 4373 := ⟨rfl, rfl⟩

/-- Malachi 2:12 (Pym 54, 3619). -/
def v0_25 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .Nun, .He],
    [.Ayin, .Resh],
    [.Vav, .Ayin, .Nun, .He],
    [.Mem, .Alef, .He, .Lamed, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Mem, .Gimel, .Yod, .Shin],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 54 ∧ verseTotal .Hebrew v0_25 = 3619 := ⟨rfl, rfl⟩

/-- Malachi 2:13 (Pym 70, 5093). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Shin, .Nun, .Yod, .Tav],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Kaf, .Samekh, .Vav, .Tav],
    [.Dalet, .Mem, .Ayin, .He],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Yod],
    [.Vav, .Alef, .Nun, .Qof, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Pe, .Nun, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Mem, .Yod, .Dalet, .Kaf, .MemFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 70 ∧ verseTotal .Hebrew v0_26 = 5093 := ⟨rfl, rfl⟩

/-- Malachi 2:14 (Pym 70, 5603). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Yod, .Dalet],
    [.Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Alef, .Shin, .Tav],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Gimel, .Dalet, .Tav, .He],
    [.Bet, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Het, .Bet, .Resh, .Tav, .KafFinal],
    [.Vav, .Alef, .Shin, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 70 ∧ verseTotal .Hebrew v0_27 = 5603 := ⟨rfl, rfl⟩

/-- Malachi 2:15 (Pym 67, 4483). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Dalet],
    [.Ayin, .Shin, .He],
    [.Vav, .Shin, .Alef, .Resh],
    [.Resh, .Vav, .Het],
    [.Lamed, .Vav],
    [.Vav, .Mem, .He],
    [.He, .Alef, .Het, .Dalet],
    [.Mem, .Bet, .Qof, .Shin],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Resh, .Vav, .Het, .Kaf, .MemFinal],
    [.Vav, .Bet, .Alef, .Shin, .Tav],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Bet, .Gimel, .Dalet]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 67 ∧ verseTotal .Hebrew v0_28 = 4483 := ⟨rfl, rfl⟩

/-- Malachi 2:16 (Pym 71, 4746). -/
def v0_29 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Nun, .Alef],
    [.Shin, .Lamed, .Het],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Samekh, .He],
    [.Het, .Mem, .Samekh],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Vav, .Shin, .Vav],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Nun, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Resh, .Vav, .Het, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Bet, .Gimel, .Dalet, .Vav]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 71 ∧ verseTotal .Hebrew v0_29 = 4746 := ⟨rfl, rfl⟩

/-- Malachi 2:17 (Pym 81, 3631). -/
def v0_30 : VerseOf .Hebrew := [
    [.He, .Vav, .Gimel, .Ayin, .Tav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Mem, .He],
    [.He, .Vav, .Gimel, .Ayin, .Nun, .Vav],
    [.Bet, .Alef, .Mem, .Resh, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .He],
    [.Resh, .Ayin],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .He, .MemFinal],
    [.He, .Vav, .Alef],
    [.Het, .Pe, .TsadiFinal],
    [.Alef, .Vav],
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 81 ∧ verseTotal .Hebrew v0_30 = 3631 := ⟨rfl, rfl⟩

/-- Malachi 3:1 (Pym 94, 5950). -/
def v0_31 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Vav, .Pe, .Nun, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Pe, .Tav, .Alef, .MemFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Yod, .Kaf, .Lamed, .Vav],
    [.He, .Alef, .Dalet, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Het, .Pe, .Tsadi, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Bet, .Alef],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 94 ∧ verseTotal .Hebrew v0_31 = 5950 := ⟨rfl, rfl⟩

/-- Malachi 3:2 (Pym 55, 3046). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.Mem, .Kaf, .Lamed, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Vav, .Alef, .Vav],
    [.Vav, .Mem, .Yod],
    [.He, .Ayin, .Mem, .Dalet],
    [.Bet, .He, .Resh, .Alef, .Vav, .Tav, .Vav],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Kaf, .Alef, .Shin],
    [.Mem, .Tsadi, .Resh, .PeFinal],
    [.Vav, .Kaf, .Bet, .Resh, .Yod, .Tav],
    [.Mem, .Kaf, .Bet, .Samekh, .Yod, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 55 ∧ verseTotal .Hebrew v0_32 = 3046 := ⟨rfl, rfl⟩

/-- Malachi 3:3 (Pym 67, 3501). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Tsadi, .Resh, .PeFinal],
    [.Vav, .Mem, .Tet, .He, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Tet, .He, .Resh],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Vav, .Zayin, .Qof, .Qof],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Zayin, .He, .Bet],
    [.Vav, .Kaf, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Gimel, .Yod, .Shin, .Yod],
    [.Mem, .Nun, .Het, .He],
    [.Bet, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 67 ∧ verseTotal .Hebrew v0_33 = 3501 := ⟨rfl, rfl⟩

/-- Malachi 3:4 (Pym 47, 2721). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Bet, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Nun, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Shin, .Nun, .Yod, .MemFinal],
    [.Qof, .Dalet, .Mem, .Nun, .Yod, .Vav, .Tav]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 47 ∧ verseTotal .Hebrew v0_34 = 2721 := ⟨rfl, rfl⟩

/-- Malachi 3:5 (Pym 105, 7383). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Bet, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Mem, .He, .Resh],
    [.Bet, .Mem, .Kaf, .Shin, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Nun, .Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Vav, .Bet, .Ayin, .Shin, .Qof, .Yod],
    [.Shin, .Kaf, .Resh],
    [.Shin, .Kaf, .Yod, .Resh],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Mem, .Tet, .Yod],
    [.Gimel, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav, .Nun, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 105 ∧ verseTotal .Hebrew v0_35 = 7383 := ⟨rfl, rfl⟩

/-- Malachi 3:6 (Pym 34, 2140). -/
def v0_36 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Shin, .Nun, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef],
    [.Kaf, .Lamed, .Yod, .Tav, .MemFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 34 ∧ verseTotal .Hebrew v0_36 = 2140 := ⟨rfl, rfl⟩

/-- Malachi 3:7 (Pym 70, 5112). -/
def v0_37 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Yod, .Mem, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Samekh, .Resh, .Tav, .MemFinal],
    [.Mem, .Het, .Qof, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Vav, .Bet, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Mem, .He],
    [.Nun, .Shin, .Vav, .Bet]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 70 ∧ verseTotal .Hebrew v0_37 = 5112 := ⟨rfl, rfl⟩

/-- Malachi 3:8 (Pym 53, 3681). -/
def v0_38 : VerseOf .Hebrew := [
    [.He, .Yod, .Qof, .Bet, .Ayin],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Qof, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Mem, .He],
    [.Qof, .Bet, .Ayin, .Nun, .Vav, .KafFinal],
    [.He, .Mem, .Ayin, .Shin, .Resh],
    [.Vav, .He, .Tav, .Resh, .Vav, .Mem, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 53 ∧ verseTotal .Hebrew v0_38 = 3681 := ⟨rfl, rfl⟩

/-- Malachi 3:9 (Pym 32, 2150). -/
def v0_39 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Alef, .Resh, .He],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Alef, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Qof, .Bet, .Ayin, .Yod, .MemFinal],
    [.He, .Gimel, .Vav, .Yod],
    [.Kaf, .Lamed, .Vav]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 32 ∧ verseTotal .Hebrew v0_39 = 2150 := ⟨rfl, rfl⟩

/-- Malachi 3:10 (Pym 105, 7172). -/
def v0_40 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Ayin, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Vav, .Tsadi, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Tet, .Resh, .PeFinal],
    [.Bet, .Bet, .Yod, .Tav, .Yod],
    [.Vav, .Bet, .Het, .Nun, .Vav, .Nun, .Yod],
    [.Nun, .Alef],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Pe, .Tav, .Het],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Bet, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Yod, .Qof, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Resh, .Kaf, .He],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Yod],
    [.Dalet, .Yod]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 105 ∧ verseTotal .Hebrew v0_40 = 7172 := ⟨rfl, rfl⟩

/-- Malachi 3:11 (Pym 63, 4515). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Ayin, .Resh, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Het, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Lamed],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Gimel, .Pe, .NunFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 63 ∧ verseTotal .Hebrew v0_41 = 4515 := ⟨rfl, rfl⟩

/-- Malachi 3:12 (Pym 43, 3215). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .He, .Yod, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 43 ∧ verseTotal .Hebrew v0_42 = 3215 := ⟨rfl, rfl⟩

/-- Malachi 3:13 (Pym 38, 1948). -/
def v0_43 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Qof, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Mem, .He],
    [.Nun, .Dalet, .Bet, .Resh, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 38 ∧ verseTotal .Hebrew v0_43 = 1948 := ⟨rfl, rfl⟩

/-- Malachi 3:14 (Pym 62, 4591). -/
def v0_44 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Shin, .Vav, .Alef],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .He],
    [.Bet, .Tsadi, .Ayin],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Resh, .Nun, .Vav],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Vav],
    [.Vav, .Kaf, .Yod],
    [.He, .Lamed, .Kaf, .Nun, .Vav],
    [.Qof, .Dalet, .Resh, .Nun, .Yod, .Tav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 62 ∧ verseTotal .Hebrew v0_44 = 4591 := ⟨rfl, rfl⟩

/-- Malachi 3:15 (Pym 49, 2650). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Zayin, .Dalet, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Nun, .Bet, .Nun, .Vav],
    [.Ayin, .Shin, .Yod],
    [.Resh, .Shin, .Ayin, .He],
    [.Gimel, .MemFinal],
    [.Bet, .Het, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Tet, .Vav]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 49 ∧ verseTotal .Hebrew v0_45 = 2650 := ⟨rfl, rfl⟩

/-- Malachi 3:16 (Pym 74, 4596). -/
def v0_46 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Nun, .Dalet, .Bet, .Resh, .Vav],
    [.Yod, .Resh, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Qof, .Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Samekh, .Pe, .Resh],
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Yod, .Resh, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Het, .Shin, .Bet, .Yod],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 74 ∧ verseTotal .Hebrew v0_46 = 4596 := ⟨rfl, rfl⟩

/-- Malachi 3:17 (Pym 69, 4169). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Samekh, .Gimel, .Lamed, .He],
    [.Vav, .Het, .Mem, .Lamed, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Het, .Mem, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Vav],
    [.He, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 69 ∧ verseTotal .Hebrew v0_47 = 4169 := ⟨rfl, rfl⟩

/-- Malachi 3:18 (Pym 43, 3139). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 43 ∧ verseTotal .Hebrew v0_48 = 3139 := ⟨rfl, rfl⟩

/-- Malachi 3:19 (Pym 86, 5674). -/
def v0_49 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Alef],
    [.Bet, .Ayin, .Resh],
    [.Kaf, .Tav, .Nun, .Vav, .Resh],
    [.Vav, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Shin, .He],
    [.Resh, .Shin, .Ayin, .He],
    [.Qof, .Shin],
    [.Vav, .Lamed, .He, .Tet],
    [.Alef, .Tav, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Bet, .Alef],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Zayin, .Bet],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Resh, .Shin],
    [.Vav, .Ayin, .Nun, .PeFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 86 ∧ verseTotal .Hebrew v0_49 = 5674 := ⟨rfl, rfl⟩

/-- Malachi 3:20 (Pym 53, 4068). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Het, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .Resh, .Alef, .Yod],
    [.Shin, .Mem, .Yod],
    [.Shin, .Mem, .Shin],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Mem, .Resh, .Pe, .Alef],
    [.Bet, .Kaf, .Nun, .Pe, .Yod, .He],
    [.Vav, .Yod, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Vav, .Pe, .Shin, .Tav, .MemFinal],
    [.Kaf, .Ayin, .Gimel, .Lamed, .Yod],
    [.Mem, .Resh, .Bet, .Qof]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 53 ∧ verseTotal .Hebrew v0_50 = 4068 := ⟨rfl, rfl⟩

/-- Malachi 3:21 (Pym 58, 4922). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Samekh, .Vav, .Tav, .MemFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .Vav],
    [.Alef, .Pe, .Resh],
    [.Tav, .Het, .Tav],
    [.Kaf, .Pe, .Vav, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 58 ∧ verseTotal .Hebrew v0_51 = 4922 := ⟨rfl, rfl⟩

/-- Malachi 3:22 (Pym 51, 4646). -/
def v0_52 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 51 ∧ verseTotal .Hebrew v0_52 = 4646 := ⟨rfl, rfl⟩

/-- Malachi 3:23 (Pym 49, 1661). -/
def v0_53 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Vav, .Alef],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 49 ∧ verseTotal .Hebrew v0_53 = 1661 := ⟨rfl, rfl⟩

/-- Malachi 3:24 (Pym 52, 3191). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Lamed, .Bet],
    [.Alef, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Pe, .NunFinal],
    [.Alef, .Bet, .Vav, .Alef],
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Het, .Resh, .MemFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 52 ∧ verseTotal .Hebrew v0_54 = 3191 := ⟨rfl, rfl⟩
