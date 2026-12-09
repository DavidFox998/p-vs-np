/-!
# The Tapestry — Tanakh 24-Hag, part 1 of 1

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


/-- Haggai 1:1 (Pym 111, 6554). -/
def v0_0 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Shin, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Het, .Gimel, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Pe, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Tsadi, .Dalet, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 111 ∧ verseTotal .Hebrew v0_0 = 6554 := ⟨rfl, rfl⟩

/-- Haggai 1:2 (Pym 49, 3346). -/
def v0_1 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Tav],
    [.Bet, .Alef],
    [.Ayin, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 49 ∧ verseTotal .Hebrew v0_1 = 3346 := ⟨rfl, rfl⟩

/-- Haggai 1:3 (Pym 26, 639). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Het, .Gimel, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 26 ∧ verseTotal .Hebrew v0_2 = 639 := ⟨rfl, rfl⟩

/-- Haggai 1:4 (Pym 36, 3108). -/
def v0_3 : VerseOf .Hebrew := [
    [.He, .Ayin, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Samekh, .Pe, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Het, .Resh, .Bet]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 36 ∧ verseTotal .Hebrew v0_3 = 3108 := ⟨rfl, rfl⟩

/-- Haggai 1:5 (Pym 35, 2116). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 35 ∧ verseTotal .Hebrew v0_4 = 2116 := ⟨rfl, rfl⟩

/-- Haggai 1:6 (Pym 76, 6056). -/
def v0_5 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Ayin, .Tav, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Vav, .He, .Bet, .Alef],
    [.Mem, .Ayin, .Tet],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Shin, .Bet, .Ayin, .He],
    [.Shin, .Tav, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Shin, .Kaf, .Resh, .He],
    [.Lamed, .Bet, .Vav, .Shin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .He, .Mem, .Shin, .Tav, .Kaf, .Resh],
    [.Mem, .Shin, .Tav, .Kaf, .Resh],
    [.Alef, .Lamed],
    [.Tsadi, .Resh, .Vav, .Resh],
    [.Nun, .Qof, .Vav, .Bet]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 76 ∧ verseTotal .Hebrew v0_5 = 6056 := ⟨rfl, rfl⟩

/-- Haggai 1:7 (Pym 31, 1635). -/
def v0_6 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 31 ∧ verseTotal .Hebrew v0_6 = 1635 := ⟨rfl, rfl⟩

/-- Haggai 1:8 (Pym 41, 2021). -/
def v0_7 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Vav],
    [.He, .He, .Resh],
    [.Vav, .He, .Bet, .Alef, .Tav, .MemFinal],
    [.Ayin, .TsadiFinal],
    [.Vav, .Bet, .Nun, .Vav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Resh, .Tsadi, .He],
    [.Bet, .Vav],
    [.Vav, .Alef, .Kaf, .Bet, .Dalet],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 41 ∧ verseTotal .Hebrew v0_7 = 2021 := ⟨rfl, rfl⟩

/-- Haggai 1:9 (Pym 84, 5638). -/
def v0_8 : VerseOf .Hebrew := [
    [.Pe, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Resh, .Bet, .He],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Mem, .Ayin, .Tet],
    [.Vav, .He, .Bet, .Alef, .Tav, .MemFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Nun, .Pe, .Het, .Tav, .Yod],
    [.Bet, .Vav],
    [.Yod, .Ayin, .NunFinal],
    [.Mem, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Ayin, .NunFinal],
    [.Bet, .Yod, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Resh, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 84 ∧ verseTotal .Hebrew v0_8 = 5638 := ⟨rfl, rfl⟩

/-- Haggai 1:10 (Pym 34, 1277). -/
def v0_9 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed, .Alef, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Tet, .Lamed],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Lamed, .Alef, .He],
    [.Yod, .Bet, .Vav, .Lamed, .He]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 34 ∧ verseTotal .Hebrew v0_9 = 1277 := ⟨rfl, rfl⟩

/-- Haggai 1:11 (Pym 90, 4778). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Resh, .Alef],
    [.Het, .Resh, .Bet],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Dalet, .Gimel, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .Ayin, .Lamed],
    [.He, .Yod, .Tsadi, .He, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Gimel, .Yod, .Ayin],
    [.Kaf, .Pe, .Yod, .MemFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 90 ∧ verseTotal .Hebrew v0_10 = 4778 := ⟨rfl, rfl⟩

/-- Haggai 1:12 (Pym 116, 5566). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Tsadi, .Dalet, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Het, .Gimel, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 116 ∧ verseTotal .Hebrew v0_11 = 5566 := ⟨rfl, rfl⟩

/-- Haggai 1:13 (Pym 48, 1970). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Gimel, .Yod],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 48 ∧ verseTotal .Hebrew v0_12 = 1970 := ⟨rfl, rfl⟩

/-- Haggai 1:14 (Pym 112, 7156). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Pe, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Tsadi, .Dalet, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 112 ∧ verseTotal .Hebrew v0_13 = 7156 := ⟨rfl, rfl⟩

/-- Haggai 1:15 (Pym 41, 4063). -/
def v0_14 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Shin, .Shin, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 41 ∧ verseTotal .Hebrew v0_14 = 4063 := ⟨rfl, rfl⟩

/-- Haggai 2:1 (Pym 45, 2005). -/
def v0_15 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Het, .Gimel, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 45 ∧ verseTotal .Hebrew v0_15 = 2005 := ⟨rfl, rfl⟩

/-- Haggai 2:2 (Pym 68, 4062). -/
def v0_16 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Pe, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Tsadi, .Dalet, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 68 ∧ verseTotal .Hebrew v0_16 = 4062 := ⟨rfl, rfl⟩

/-- Haggai 2:3 (Pym 72, 4833). -/
def v0_17 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Bet, .Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Tav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Kaf, .Mem, .He, .Vav],
    [.Kaf, .Alef, .Yod, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 72 ∧ verseTotal .Hebrew v0_17 = 4833 := ⟨rfl, rfl⟩

/-- Haggai 2:4 (Pym 89, 4105). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Het, .Zayin, .Qof],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Zayin, .Qof],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Tsadi, .Dalet, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Het, .Zayin, .Qof],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 89 ∧ verseTotal .Hebrew v0_18 = 4105 := ⟨rfl, rfl⟩

/-- Haggai 2:5 (Pym 51, 5057). -/
def v0_19 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Resh, .Vav, .Het, .Yod],
    [.Ayin, .Mem, .Dalet, .Tav],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 51 ∧ verseTotal .Hebrew v0_19 = 5057 := ⟨rfl, rfl⟩

/-- Haggai 2:6 (Pym 65, 4720). -/
def v0_20 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Het, .Tav],
    [.Mem, .Ayin, .Tet],
    [.He, .Yod, .Alef],
    [.Vav, .Alef, .Nun, .Yod],
    [.Mem, .Resh, .Ayin, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Resh, .Bet, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 65 ∧ verseTotal .Hebrew v0_20 = 4720 := ⟨rfl, rfl⟩

/-- Haggai 2:7 (Pym 62, 4207). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Ayin, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Het, .Mem, .Dalet, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 62 ∧ verseTotal .Hebrew v0_21 = 4207 := ⟨rfl, rfl⟩

/-- Haggai 2:8 (Pym 25, 886). -/
def v0_22 : VerseOf .Hebrew := [
    [.Lamed, .Yod],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 25 ∧ verseTotal .Hebrew v0_22 = 886 := ⟨rfl, rfl⟩

/-- Haggai 2:9 (Pym 73, 3881). -/
def v0_23 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 73 ∧ verseTotal .Hebrew v0_23 = 3881 := ⟨rfl, rfl⟩

/-- Haggai 2:10 (Pym 56, 4421). -/
def v0_24 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Tav, .Shin, .Yod, .Ayin, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Het, .Gimel, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 56 ∧ verseTotal .Hebrew v0_24 = 4421 := ⟨rfl, rfl⟩

/-- Haggai 2:11 (Pym 35, 2586). -/
def v0_25 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Alef, .Lamed],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Tav, .Vav, .Resh, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 35 ∧ verseTotal .Hebrew v0_25 = 2586 := ⟨rfl, rfl⟩

/-- Haggai 2:12 (Pym 91, 3966). -/
def v0_26 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Yod, .Shin, .Alef],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Resh],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Kaf, .Nun, .PeFinal],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Vav, .Nun, .Gimel, .Ayin],
    [.Bet, .Kaf, .Nun, .Pe, .Vav],
    [.Alef, .Lamed],
    [.He, .Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Nun, .Zayin, .Yod, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.He, .Yod, .Yod, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.He, .Yod, .Qof, .Dalet, .Shin],
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 91 ∧ verseTotal .Hebrew v0_26 = 3966 := ⟨rfl, rfl⟩

/-- Haggai 2:13 (Pym 51, 1630). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Gimel, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Gimel, .Ayin],
    [.Tet, .Mem, .Alef],
    [.Nun, .Pe, .Shin],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.He, .Yod, .Tet, .Mem, .Alef],
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 51 ∧ verseTotal .Hebrew v0_27 = 1630 := ⟨rfl, rfl⟩

/-- Haggai 2:14 (Pym 73, 2867). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Het, .Gimel, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Kaf, .NunFinal],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .Zayin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .NunFinal],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 73 ∧ verseTotal .Hebrew v0_28 = 2867 := ⟨rfl, rfl⟩

/-- Haggai 2:15 (Pym 53, 2166). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Yod, .Mem, .Vav],
    [.Nun, .Alef],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Mem, .Tet, .Resh, .MemFinal],
    [.Shin, .Vav, .MemFinal],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 53 ∧ verseTotal .Hebrew v0_29 = 2166 := ⟨rfl, rfl⟩

/-- Haggai 2:16 (Pym 59, 5170). -/
def v0_30 : VerseOf .Hebrew := [
    [.Mem, .He, .Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Mem, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Yod, .Qof, .Bet],
    [.Lamed, .Het, .Shin, .PeFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Pe, .Vav, .Resh, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 59 ∧ verseTotal .Hebrew v0_30 = 5170 := ⟨rfl, rfl⟩

/-- Haggai 2:17 (Pym 58, 3572). -/
def v0_31 : VerseOf .Hebrew := [
    [.He, .Kaf, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Shin, .Dalet, .Pe, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Resh, .Qof, .Vav, .NunFinal],
    [.Vav, .Bet, .Bet, .Resh, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 58 ∧ verseTotal .Hebrew v0_31 = 3572 := ⟨rfl, rfl⟩

/-- Haggai 2:18 (Pym 76, 3937). -/
def v0_32 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Mem, .Vav],
    [.Nun, .Alef],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Tav, .Shin, .Yod, .Ayin, .Yod],
    [.Lamed, .Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Samekh, .Dalet],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 76 ∧ verseTotal .Hebrew v0_32 = 3937 := ⟨rfl, rfl⟩

/-- Haggai 2:19 (Pym 58, 2976). -/
def v0_33 : VerseOf .Hebrew := [
    [.He, .Ayin, .Vav, .Dalet],
    [.He, .Zayin, .Resh, .Ayin],
    [.Bet, .Mem, .Gimel, .Vav, .Resh, .He],
    [.Vav, .Ayin, .Dalet],
    [.He, .Gimel, .Pe, .NunFinal],
    [.Vav, .He, .Tav, .Alef, .Nun, .He],
    [.Vav, .He, .Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Ayin, .TsadiFinal],
    [.He, .Zayin, .Yod, .Tav],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Bet, .Resh, .KafFinal]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 58 ∧ verseTotal .Hebrew v0_33 = 2976 := ⟨rfl, rfl⟩

/-- Haggai 2:20 (Pym 40, 2594). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Het, .Gimel, .Yod],
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 40 ∧ verseTotal .Hebrew v0_34 = 2594 := ⟨rfl, rfl⟩

/-- Haggai 2:21 (Pym 44, 3482). -/
def v0_35 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Pe, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Resh, .Ayin, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 44 ∧ verseTotal .Hebrew v0_35 = 3482 := ⟨rfl, rfl⟩

/-- Haggai 2:22 (Pym 81, 4882). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Kaf, .Tav, .Yod],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .He, .Shin, .Mem, .Dalet, .Tav, .Yod],
    [.Het, .Zayin, .Qof],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Kaf, .Tav, .Yod],
    [.Mem, .Resh, .Kaf, .Bet, .He],
    [.Vav, .Resh, .Kaf, .Bet, .Yod, .He],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Resh, .Kaf, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 81 ∧ verseTotal .Hebrew v0_36 = 4882 := ⟨rfl, rfl⟩

/-- Haggai 2:23 (Pym 81, 4626). -/
def v0_37 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Qof, .Het, .KafFinal],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .KafFinal],
    [.Kaf, .Het, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .KafFinal],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 81 ∧ verseTotal .Hebrew v0_37 = 4626 := ⟨rfl, rfl⟩
