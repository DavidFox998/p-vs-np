/-!
# The Tapestry — Tanakh 27-Ps, part 5 of 7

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


/-- Psalms 96:13 (Pym 47, 2675). -/
def v4_0 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Lamed, .Shin, .Pe, .Tet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Pe, .Tet],
    [.Tav, .Bet, .Lamed],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Vav, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .Tav, .Vav]
  ]
theorem v4_0_pair : verseCount .Hebrew v4_0 = 47 ∧ verseTotal .Hebrew v4_0 = 2675 := ⟨rfl, rfl⟩

/-- Psalms 97:1 (Pym 27, 1522). -/
def v4_1 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Tav, .Gimel, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v4_1_pair : verseCount .Hebrew v4_1 = 27 ∧ verseTotal .Hebrew v4_1 = 1522 := ⟨rfl, rfl⟩

/-- Psalms 97:2 (Pym 30, 1478). -/
def v4_2 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .NunFinal],
    [.Vav, .Ayin, .Resh, .Pe, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Yod, .Vav],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.Kaf, .Samekh, .Alef, .Vav]
  ]
theorem v4_2_pair : verseCount .Hebrew v4_2 = 30 ∧ verseTotal .Hebrew v4_2 = 1478 := ⟨rfl, rfl⟩

/-- Psalms 97:3 (Pym 23, 1757). -/
def v4_3 : VerseOf .Hebrew := [
    [.Alef, .Shin],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Lamed, .He, .Tet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Tsadi, .Resh, .Yod, .Vav]
  ]
theorem v4_3_pair : verseCount .Hebrew v4_3 = 23 ∧ verseTotal .Hebrew v4_3 = 1757 := ⟨rfl, rfl⟩

/-- Psalms 97:4 (Pym 25, 2318). -/
def v4_4 : VerseOf .Hebrew := [
    [.He, .Alef, .Yod, .Resh, .Vav],
    [.Bet, .Resh, .Qof, .Yod, .Vav],
    [.Tav, .Bet, .Lamed],
    [.Resh, .Alef, .Tav, .He],
    [.Vav, .Tav, .Het, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v4_4_pair : verseCount .Hebrew v4_4 = 25 ∧ verseTotal .Hebrew v4_4 = 2318 := ⟨rfl, rfl⟩

/-- Psalms 97:5 (Pym 37, 1347). -/
def v4_5 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod, .MemFinal],
    [.Kaf, .Dalet, .Vav, .Nun, .Gimel],
    [.Nun, .Mem, .Samekh, .Vav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v4_5_pair : verseCount .Hebrew v4_5 = 37 ∧ verseTotal .Hebrew v4_5 = 1347 := ⟨rfl, rfl⟩

/-- Psalms 97:6 (Pym 30, 1089). -/
def v4_6 : VerseOf .Hebrew := [
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav]
  ]
theorem v4_6_pair : verseCount .Hebrew v4_6 = 30 ∧ verseTotal .Hebrew v4_6 = 1089 := ⟨rfl, rfl⟩

/-- Psalms 97:7 (Pym 43, 2204). -/
def v4_7 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Pe, .Samekh, .Lamed],
    [.He, .Mem, .Tav, .He, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Bet, .Alef, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v4_7_pair : verseCount .Hebrew v4_7 = 43 ∧ verseTotal .Hebrew v4_7 = 2204 := ⟨rfl, rfl⟩

/-- Psalms 97:8 (Pym 42, 2982). -/
def v4_8 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .He],
    [.Vav, .Tav, .Shin, .Mem, .Het],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Tav, .Gimel, .Lamed, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_8_pair : verseCount .Hebrew v4_8 = 42 ∧ verseTotal .Hebrew v4_8 = 2982 := ⟨rfl, rfl⟩

/-- Psalms 97:9 (Pym 39, 1915). -/
def v4_9 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Alef, .Dalet],
    [.Nun, .Ayin, .Lamed, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v4_9_pair : verseCount .Hebrew v4_9 = 39 ∧ verseTotal .Hebrew v4_9 = 1915 := ⟨rfl, rfl⟩

/-- Psalms 97:10 (Pym 41, 2999). -/
def v4_10 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Nun, .Alef, .Vav],
    [.Resh, .Ayin],
    [.Shin, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Yod, .Lamed, .MemFinal]
  ]
theorem v4_10_pair : verseCount .Hebrew v4_10 = 41 ∧ verseTotal .Hebrew v4_10 = 2999 := ⟨rfl, rfl⟩

/-- Psalms 97:11 (Pym 23, 1659). -/
def v4_11 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Resh],
    [.Zayin, .Resh, .Ayin],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Lamed, .Yod, .Shin, .Resh, .Yod],
    [.Lamed, .Bet],
    [.Shin, .Mem, .Het, .He]
  ]
theorem v4_11_pair : verseCount .Hebrew v4_11 = 23 ∧ verseTotal .Hebrew v4_11 = 1659 := ⟨rfl, rfl⟩

/-- Psalms 97:12 (Pym 28, 1330). -/
def v4_12 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Het, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Vav, .Dalet, .Vav],
    [.Lamed, .Zayin, .Kaf, .Resh],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v4_12_pair : verseCount .Hebrew v4_12 = 28 ∧ verseTotal .Hebrew v4_12 = 1330 := ⟨rfl, rfl⟩

/-- Psalms 98:1 (Pym 53, 3906). -/
def v4_13 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Yod, .Resh],
    [.Het, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Lamed, .Vav],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Zayin, .Resh, .Vav, .Ayin],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v4_13_pair : verseCount .Hebrew v4_13 = 53 ∧ verseTotal .Hebrew v4_13 = 3906 := ⟨rfl, rfl⟩

/-- Psalms 98:2 (Pym 33, 1785). -/
def v4_14 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Yod, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Gimel, .Lamed, .He],
    [.Tsadi, .Dalet, .Qof, .Tav, .Vav]
  ]
theorem v4_14_pair : verseCount .Hebrew v4_14 = 33 ∧ verseTotal .Hebrew v4_14 = 1785 := ⟨rfl, rfl⟩

/-- Psalms 98:3 (Pym 48, 3785). -/
def v4_15 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Alef, .Mem, .Vav, .Nun, .Tav, .Vav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Vav, .Ayin, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v4_15_pair : verseCount .Hebrew v4_15 = 48 ∧ verseTotal .Hebrew v4_15 = 3785 := ⟨rfl, rfl⟩

/-- Psalms 98:4 (Pym 30, 1448). -/
def v4_16 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Tsadi, .Het, .Vav],
    [.Vav, .Resh, .Nun, .Nun, .Vav],
    [.Vav, .Zayin, .Mem, .Resh, .Vav]
  ]
theorem v4_16_pair : verseCount .Hebrew v4_16 = 30 ∧ verseTotal .Hebrew v4_16 = 1448 := ⟨rfl, rfl⟩

/-- Psalms 98:5 (Pym 27, 1259). -/
def v4_17 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Nun, .Vav, .Resh],
    [.Bet, .Kaf, .Nun, .Vav, .Resh],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Zayin, .Mem, .Resh, .He]
  ]
theorem v4_17_pair : verseCount .Hebrew v4_17 = 27 ∧ verseTotal .Hebrew v4_17 = 1259 := ⟨rfl, rfl⟩

/-- Psalms 98:6 (Pym 32, 2106). -/
def v4_18 : VerseOf .Hebrew := [
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_18_pair : verseCount .Hebrew v4_18 = 32 ∧ verseTotal .Hebrew v4_18 = 2106 := ⟨rfl, rfl⟩

/-- Psalms 98:7 (Pym 22, 1225). -/
def v4_19 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.He, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Tav, .Bet, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Bet, .He]
  ]
theorem v4_19_pair : verseCount .Hebrew v4_19 = 22 ∧ verseTotal .Hebrew v4_19 = 1225 := ⟨rfl, rfl⟩

/-- Psalms 98:8 (Pym 24, 1419). -/
def v4_20 : VerseOf .Hebrew := [
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Yod, .Mem, .Het, .Alef, .Vav],
    [.Kaf, .PeFinal],
    [.Yod, .Het, .Dalet],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Nun, .Nun, .Vav]
  ]
theorem v4_20_pair : verseCount .Hebrew v4_20 = 24 ∧ verseTotal .Hebrew v4_20 = 1419 := ⟨rfl, rfl⟩

/-- Psalms 98:9 (Pym 43, 2739). -/
def v4_21 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Lamed, .Shin, .Pe, .Tet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Pe, .Tet],
    [.Tav, .Bet, .Lamed],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Vav, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v4_21_pair : verseCount .Hebrew v4_21 = 43 ∧ verseTotal .Hebrew v4_21 = 2739 := ⟨rfl, rfl⟩

/-- Psalms 99:1 (Pym 33, 1853). -/
def v4_22 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Gimel, .Zayin, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Tav, .Nun, .Vav, .Tet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v4_22_pair : verseCount .Hebrew v4_22 = 33 ∧ verseTotal .Hebrew v4_22 = 1853 := ⟨rfl, rfl⟩

/-- Psalms 99:2 (Pym 28, 800). -/
def v4_23 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Resh, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v4_23_pair : verseCount .Hebrew v4_23 = 28 ∧ verseTotal .Hebrew v4_23 = 800 := ⟨rfl, rfl⟩

/-- Psalms 99:3 (Pym 23, 1114). -/
def v4_24 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Vav],
    [.Shin, .Mem, .KafFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Nun, .Vav, .Resh, .Alef],
    [.Qof, .Dalet, .Vav, .Shin],
    [.He, .Vav, .Alef]
  ]
theorem v4_24_pair : verseCount .Hebrew v4_24 = 23 ∧ verseTotal .Hebrew v4_24 = 1114 := ⟨rfl, rfl⟩

/-- Psalms 99:4 (Pym 48, 4146). -/
def v4_25 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Zayin],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .He, .Bet],
    [.Alef, .Tav, .He],
    [.Kaf, .Vav, .Nun, .Nun, .Tav],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav]
  ]
theorem v4_25_pair : verseCount .Hebrew v4_25 = 48 ∧ verseTotal .Hebrew v4_25 = 4146 := ⟨rfl, rfl⟩

/-- Psalms 99:5 (Pym 38, 1901). -/
def v4_26 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Mem, .Mem, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .Dalet, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Qof, .Dalet, .Vav, .Shin],
    [.He, .Vav, .Alef]
  ]
theorem v4_26_pair : verseCount .Hebrew v4_26 = 38 ∧ verseTotal .Hebrew v4_26 = 1901 := ⟨rfl, rfl⟩

/-- Psalms 99:6 (Pym 47, 2338). -/
def v4_27 : VerseOf .Hebrew := [
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Bet, .Kaf, .He, .Nun, .Yod, .Vav],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .Qof, .Resh, .Alef, .Yod],
    [.Shin, .Mem, .Vav],
    [.Qof, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Ayin, .Nun, .MemFinal]
  ]
theorem v4_27_pair : verseCount .Hebrew v4_27 = 47 ∧ verseTotal .Hebrew v4_27 = 2338 := ⟨rfl, rfl⟩

/-- Psalms 99:7 (Pym 35, 2320). -/
def v4_28 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Mem, .Vav, .Dalet],
    [.Ayin, .Nun, .NunFinal],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Mem, .Resh, .Vav],
    [.Ayin, .Dalet, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Qof],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Mem, .Vav]
  ]
theorem v4_28_pair : verseCount .Hebrew v4_28 = 35 ∧ verseTotal .Hebrew v4_28 = 2320 := ⟨rfl, rfl⟩

/-- Psalms 99:8 (Pym 43, 2868). -/
def v4_29 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Ayin, .Nun, .Yod, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Shin, .Alef],
    [.He, .Yod, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Nun, .Qof, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .MemFinal]
  ]
theorem v4_29_pair : verseCount .Hebrew v4_29 = 43 ∧ verseTotal .Hebrew v4_29 = 2868 := ⟨rfl, rfl⟩

/-- Psalms 99:9 (Pym 45, 2364). -/
def v4_30 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Mem, .Mem, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .Resh],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v4_30_pair : verseCount .Hebrew v4_30 = 45 ∧ verseTotal .Hebrew v4_30 = 2364 := ⟨rfl, rfl⟩

/-- Psalms 100:1 (Pym 26, 1431). -/
def v4_31 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Tav, .Vav, .Dalet, .He],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v4_31_pair : verseCount .Hebrew v4_31 = 26 ∧ verseTotal .Hebrew v4_31 = 1431 := ⟨rfl, rfl⟩

/-- Psalms 100:2 (Pym 28, 1356). -/
def v4_32 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Bet, .Resh, .Nun, .Nun, .He]
  ]
theorem v4_32_pair : verseCount .Hebrew v4_32 = 28 ∧ verseTotal .Hebrew v4_32 = 1356 := ⟨rfl, rfl⟩

/-- Psalms 100:3 (Pym 45, 1813). -/
def v4_33 : VerseOf .Hebrew := [
    [.Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Resh, .Ayin, .Yod, .Tav, .Vav]
  ]
theorem v4_33_pair : verseCount .Hebrew v4_33 = 45 ∧ verseTotal .Hebrew v4_33 = 1813 := ⟨rfl, rfl⟩

/-- Psalms 100:4 (Pym 37, 2799). -/
def v4_34 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Vav],
    [.Shin, .Ayin, .Resh, .Yod, .Vav],
    [.Bet, .Tav, .Vav, .Dalet, .He],
    [.Het, .Tsadi, .Resh, .Tav, .Yod, .Vav],
    [.Bet, .Tav, .He, .Lamed, .He],
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Shin, .Mem, .Vav]
  ]
theorem v4_34_pair : verseCount .Hebrew v4_34 = 37 ∧ verseTotal .Hebrew v4_34 = 2799 := ⟨rfl, rfl⟩

/-- Psalms 100:5 (Pym 32, 1324). -/
def v4_35 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Dalet, .Resh],
    [.Vav, .Dalet, .Resh],
    [.Alef, .Mem, .Vav, .Nun, .Tav, .Vav]
  ]
theorem v4_35_pair : verseCount .Hebrew v4_35 = 32 ∧ verseTotal .Hebrew v4_35 = 1324 := ⟨rfl, rfl⟩

/-- Psalms 101:1 (Pym 33, 1689). -/
def v4_36 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Zayin, .Mem, .Resh, .He]
  ]
theorem v4_36_pair : verseCount .Hebrew v4_36 = 33 ∧ verseTotal .Hebrew v4_36 = 1689 := ⟨rfl, rfl⟩

/-- Psalms 101:2 (Pym 44, 3650). -/
def v4_37 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Kaf, .Yod, .Lamed, .He],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Mem, .Tav, .Yod],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Tav, .MemFinal],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Bet, .Qof, .Resh, .Bet],
    [.Bet, .Yod, .Tav, .Yod]
  ]
theorem v4_37_pair : verseCount .Hebrew v4_37 = 44 ∧ verseTotal .Hebrew v4_37 = 3650 := ⟨rfl, rfl⟩

/-- Psalms 101:3 (Pym 42, 2731). -/
def v4_38 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Tav],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Ayin, .Shin, .He],
    [.Samekh, .Tet, .Yod, .MemFinal],
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Bet, .Qof],
    [.Bet, .Yod]
  ]
theorem v4_38_pair : verseCount .Hebrew v4_38 = 42 ∧ verseTotal .Hebrew v4_38 = 2731 := ⟨rfl, rfl⟩

/-- Psalms 101:4 (Pym 21, 1296). -/
def v4_39 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Bet],
    [.Ayin, .Qof, .Shin],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Nun, .Yod],
    [.Resh, .Ayin],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Ayin]
  ]
theorem v4_39_pair : verseCount .Hebrew v4_39 = 21 ∧ verseTotal .Hebrew v4_39 = 1296 := ⟨rfl, rfl⟩

/-- Psalms 101:5 (Pym 47, 3268). -/
def v4_40 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Vav, .Shin, .Nun, .Yod],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Resh, .Ayin, .He, .Vav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Alef, .Tsadi, .Mem, .Yod, .Tav],
    [.Gimel, .Bet, .He],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Lamed, .Bet, .Bet],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed]
  ]
theorem v4_40_pair : verseCount .Hebrew v4_40 = 47 ∧ verseTotal .Hebrew v4_40 = 3268 := ⟨rfl, rfl⟩

/-- Psalms 101:6 (Pym 41, 3193). -/
def v4_41 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Nun, .Alef, .Mem, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Resh, .Tav, .Nun, .Yod]
  ]
theorem v4_41_pair : verseCount .Hebrew v4_41 = 41 ∧ verseTotal .Hebrew v4_41 = 3193 := ⟨rfl, rfl⟩

/-- Psalms 101:7 (Pym 42, 2899). -/
def v4_42 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .Qof, .Resh, .Bet],
    [.Bet, .Yod, .Tav, .Yod],
    [.Ayin, .Shin, .He],
    [.Resh, .Mem, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Qof, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod]
  ]
theorem v4_42_pair : verseCount .Hebrew v4_42 = 42 ∧ verseTotal .Hebrew v4_42 = 2899 := ⟨rfl, rfl⟩

/-- Psalms 101:8 (Pym 43, 3152). -/
def v4_43 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Qof, .Resh, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Mem, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Shin, .Ayin, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v4_43_pair : verseCount .Hebrew v4_43 = 43 ∧ verseTotal .Hebrew v4_43 = 3152 := ⟨rfl, rfl⟩

/-- Psalms 102:1 (Pym 31, 1810). -/
def v4_44 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Lamed, .He],
    [.Lamed, .Ayin, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Tet, .PeFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Shin, .Yod, .Het, .Vav]
  ]
theorem v4_44_pair : verseCount .Hebrew v4_44 = 31 ∧ verseTotal .Hebrew v4_44 = 1810 := ⟨rfl, rfl⟩

/-- Psalms 102:2 (Pym 27, 2623). -/
def v4_45 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Ayin, .He],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Tav, .Bet, .Vav, .Alef]
  ]
theorem v4_45_pair : verseCount .Hebrew v4_45 = 27 ∧ verseTotal .Hebrew v4_45 = 2623 := ⟨rfl, rfl⟩

/-- Psalms 102:3 (Pym 47, 2702). -/
def v4_46 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh],
    [.Lamed, .Yod],
    [.He, .Tet, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Qof, .Resh, .Alef],
    [.Mem, .He, .Resh],
    [.Ayin, .Nun, .Nun, .Yod]
  ]
theorem v4_46_pair : verseCount .Hebrew v4_46 = 47 ∧ verseTotal .Hebrew v4_46 = 2702 := ⟨rfl, rfl⟩

/-- Psalms 102:4 (Pym 28, 1624). -/
def v4_47 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Vav],
    [.Bet, .Ayin, .Shin, .NunFinal],
    [.Yod, .Mem, .Yod],
    [.Vav, .Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod],
    [.Kaf, .Mem, .Vav],
    [.Qof, .Dalet],
    [.Nun, .Het, .Resh, .Vav]
  ]
theorem v4_47_pair : verseCount .Hebrew v4_47 = 28 ∧ verseTotal .Hebrew v4_47 = 1624 := ⟨rfl, rfl⟩

/-- Psalms 102:5 (Pym 30, 1735). -/
def v4_48 : VerseOf .Hebrew := [
    [.He, .Vav, .Kaf, .He],
    [.Kaf, .Ayin, .Shin, .Bet],
    [.Vav, .Yod, .Bet, .Shin],
    [.Lamed, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Shin, .Kaf, .Het, .Tav, .Yod],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .Mem, .Yod]
  ]
theorem v4_48_pair : verseCount .Hebrew v4_48 = 30 ∧ verseTotal .Hebrew v4_48 = 1735 := ⟨rfl, rfl⟩

/-- Psalms 102:6 (Pym 22, 1508). -/
def v4_49 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.Alef, .Nun, .Het, .Tav, .Yod],
    [.Dalet, .Bet, .Qof, .He],
    [.Ayin, .Tsadi, .Mem, .Yod],
    [.Lamed, .Bet, .Shin, .Resh, .Yod]
  ]
theorem v4_49_pair : verseCount .Hebrew v4_49 = 22 ∧ verseTotal .Hebrew v4_49 = 1508 := ⟨rfl, rfl⟩

/-- Psalms 102:7 (Pym 27, 2398). -/
def v4_50 : VerseOf .Hebrew := [
    [.Dalet, .Mem, .Yod, .Tav, .Yod],
    [.Lamed, .Qof, .Alef, .Tav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Kaf, .Vav, .Samekh],
    [.Het, .Resh, .Bet, .Vav, .Tav]
  ]
theorem v4_50_pair : verseCount .Hebrew v4_50 = 27 ∧ verseTotal .Hebrew v4_50 = 2398 := ⟨rfl, rfl⟩

/-- Psalms 102:8 (Pym 23, 1359). -/
def v4_51 : VerseOf .Hebrew := [
    [.Shin, .Qof, .Dalet, .Tav, .Yod],
    [.Vav, .Alef, .He, .Yod, .He],
    [.Kaf, .Tsadi, .Pe, .Vav, .Resh],
    [.Bet, .Vav, .Dalet, .Dalet],
    [.Ayin, .Lamed],
    [.Gimel, .Gimel]
  ]
theorem v4_51_pair : verseCount .Hebrew v4_51 = 23 ∧ verseTotal .Hebrew v4_51 = 1359 := ⟨rfl, rfl⟩

/-- Psalms 102:9 (Pym 30, 1055). -/
def v4_52 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Het, .Resh, .Pe, .Vav, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Mem, .He, .Vav, .Lamed, .Lamed, .Yod],
    [.Bet, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Vav]
  ]
theorem v4_52_pair : verseCount .Hebrew v4_52 = 30 ∧ verseTotal .Hebrew v4_52 = 1055 := ⟨rfl, rfl⟩

/-- Psalms 102:10 (Pym 28, 1856). -/
def v4_53 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Pe, .Resh],
    [.Kaf, .Lamed, .Het, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Vav, .Shin, .Qof, .Vav, .Yod],
    [.Bet, .Bet, .Kaf, .Yod],
    [.Mem, .Samekh, .Kaf, .Tav, .Yod]
  ]
theorem v4_53_pair : verseCount .Hebrew v4_53 = 28 ∧ verseTotal .Hebrew v4_53 = 1856 := ⟨rfl, rfl⟩

/-- Psalms 102:11 (Pym 29, 2280). -/
def v4_54 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Nun, .Yod],
    [.Zayin, .Ayin, .Mem, .KafFinal],
    [.Vav, .Qof, .Tsadi, .Pe, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Alef, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .Shin, .Lamed, .Yod, .Kaf, .Nun, .Yod]
  ]
theorem v4_54_pair : verseCount .Hebrew v4_54 = 29 ∧ verseTotal .Hebrew v4_54 = 2280 := ⟨rfl, rfl⟩

/-- Psalms 102:12 (Pym 22, 1047). -/
def v4_55 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod],
    [.Kaf, .Tsadi, .Lamed],
    [.Nun, .Tet, .Vav, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Kaf, .Ayin, .Shin, .Bet],
    [.Alef, .Yod, .Bet, .Shin]
  ]
theorem v4_55_pair : verseCount .Hebrew v4_55 = 22 ∧ verseTotal .Hebrew v4_55 = 1047 := ⟨rfl, rfl⟩

/-- Psalms 102:13 (Pym 27, 2013). -/
def v4_56 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Shin, .Bet],
    [.Vav, .Zayin, .Kaf, .Resh, .KafFinal],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh]
  ]
theorem v4_56_pair : verseCount .Hebrew v4_56 = 27 ∧ verseTotal .Hebrew v4_56 = 2013 := ⟨rfl, rfl⟩

/-- Psalms 102:14 (Pym 32, 2552). -/
def v4_57 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Tav, .Resh, .Het, .MemFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tav],
    [.Lamed, .Het, .Nun, .Nun, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v4_57_pair : verseCount .Hebrew v4_57 = 32 ∧ verseTotal .Hebrew v4_57 = 2552 := ⟨rfl, rfl⟩

/-- Psalms 102:15 (Pym 29, 1787). -/
def v4_58 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Tsadi, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Pe, .Resh, .He],
    [.Yod, .Het, .Nun, .Nun, .Vav]
  ]
theorem v4_58_pair : verseCount .Hebrew v4_58 = 29 ∧ verseTotal .Hebrew v4_58 = 1787 := ⟨rfl, rfl⟩

/-- Psalms 102:16 (Pym 36, 1964). -/
def v4_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal]
  ]
theorem v4_59_pair : verseCount .Hebrew v4_59 = 36 ∧ verseTotal .Hebrew v4_59 = 1964 := ⟨rfl, rfl⟩

/-- Psalms 102:17 (Pym 23, 565). -/
def v4_60 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Nun, .Resh, .Alef, .He],
    [.Bet, .Kaf, .Bet, .Vav, .Dalet, .Vav]
  ]
theorem v4_60_pair : verseCount .Hebrew v4_60 = 23 ∧ verseTotal .Hebrew v4_60 = 565 := ⟨rfl, rfl⟩

/-- Psalms 102:18 (Pym 27, 3023). -/
def v4_61 : VerseOf .Hebrew := [
    [.Pe, .Nun, .He],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Lamed, .Tav],
    [.He, .Ayin, .Resh, .Ayin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Zayin, .He],
    [.Alef, .Tav],
    [.Tav, .Pe, .Lamed, .Tav, .MemFinal]
  ]
theorem v4_61_pair : verseCount .Hebrew v4_61 = 27 ∧ verseTotal .Hebrew v4_61 = 3023 := ⟨rfl, rfl⟩

/-- Psalms 102:19 (Pym 29, 2194). -/
def v4_62 : VerseOf .Hebrew := [
    [.Tav, .Kaf, .Tav, .Bet],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Nun, .Bet, .Resh, .Alef],
    [.Yod, .He, .Lamed, .Lamed],
    [.Yod, .He]
  ]
theorem v4_62_pair : verseCount .Hebrew v4_62 = 29 ∧ verseTotal .Hebrew v4_62 = 2194 := ⟨rfl, rfl⟩

/-- Psalms 102:20 (Pym 34, 2065). -/
def v4_63 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Shin, .Qof, .Yod, .PeFinal],
    [.Mem, .Mem, .Resh, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Bet, .Yod, .Tet]
  ]
theorem v4_63_pair : verseCount .Hebrew v4_63 = 34 ∧ verseTotal .Hebrew v4_63 = 2065 := ⟨rfl, rfl⟩

/-- Psalms 102:21 (Pym 24, 2693). -/
def v4_64 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Nun, .Qof, .Tav],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Lamed, .Pe, .Tav, .Het],
    [.Bet, .Nun, .Yod],
    [.Tav, .Mem, .Vav, .Tav, .He]
  ]
theorem v4_64_pair : verseCount .Hebrew v4_64 = 24 ∧ verseTotal .Hebrew v4_64 = 2693 := ⟨rfl, rfl⟩

/-- Psalms 102:22 (Pym 28, 2329). -/
def v4_65 : VerseOf .Hebrew := [
    [.Lamed, .Samekh, .Pe, .Resh],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .He, .Lamed, .Tav, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v4_65_pair : verseCount .Hebrew v4_65 = 28 ∧ verseTotal .Hebrew v4_65 = 2329 := ⟨rfl, rfl⟩

/-- Psalms 102:23 (Pym 30, 1462). -/
def v4_66 : VerseOf .Hebrew := [
    [.Bet, .He, .Qof, .Bet, .TsadiFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_66_pair : verseCount .Hebrew v4_66 = 30 ∧ verseTotal .Hebrew v4_66 = 1462 := ⟨rfl, rfl⟩

/-- Psalms 102:24 (Pym 16, 835). -/
def v4_67 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Kaf, .Het, .Vav],
    [.Qof, .Tsadi, .Resh],
    [.Yod, .Mem, .Yod]
  ]
theorem v4_67_pair : verseCount .Hebrew v4_67 = 16 ∧ verseTotal .Hebrew v4_67 = 835 := ⟨rfl, rfl⟩

/-- Psalms 102:25 (Pym 35, 2301). -/
def v4_68 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Lamed, .Nun, .Yod],
    [.Bet, .Het, .Tsadi, .Yod],
    [.Yod, .Mem, .Yod],
    [.Bet, .Dalet, .Vav, .Resh],
    [.Dalet, .Vav, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v4_68_pair : verseCount .Hebrew v4_68 = 35 ∧ verseTotal .Hebrew v4_68 = 2301 := ⟨rfl, rfl⟩

/-- Psalms 102:26 (Pym 26, 1835). -/
def v4_69 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Samekh, .Dalet, .Tav],
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v4_69_pair : verseCount .Hebrew v4_69 = 26 ∧ verseTotal .Hebrew v4_69 = 1835 := ⟨rfl, rfl⟩

/-- Psalms 102:27 (Pym 45, 2238). -/
def v4_70 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Vav, .Kaf, .Lamed, .MemFinal],
    [.Kaf, .Bet, .Gimel, .Dalet],
    [.Yod, .Bet, .Lamed, .Vav],
    [.Kaf, .Lamed, .Bet, .Vav, .Shin],
    [.Tav, .Het, .Lamed, .Yod, .Pe, .MemFinal],
    [.Vav, .Yod, .Het, .Lamed, .Pe, .Vav]
  ]
theorem v4_70_pair : verseCount .Hebrew v4_70 = 45 ∧ verseTotal .Hebrew v4_70 = 2238 := ⟨rfl, rfl⟩

/-- Psalms 102:28 (Pym 20, 1703). -/
def v4_71 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Mem, .Vav]
  ]
theorem v4_71_pair : verseCount .Hebrew v4_71 = 20 ∧ verseTotal .Hebrew v4_71 = 1703 := ⟨rfl, rfl⟩

/-- Psalms 102:29 (Pym 28, 1159). -/
def v4_72 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Yod, .Shin, .Kaf, .Vav, .Nun, .Vav],
    [.Vav, .Zayin, .Resh, .Ayin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .Kaf, .Vav, .NunFinal]
  ]
theorem v4_72_pair : verseCount .Hebrew v4_72 = 28 ∧ verseTotal .Hebrew v4_72 = 1159 := ⟨rfl, rfl⟩

/-- Psalms 103:1 (Pym 33, 2662). -/
def v4_73 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Resh, .Kaf, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Qof, .Resh, .Bet, .Yod],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v4_73_pair : verseCount .Hebrew v4_73 = 33 ∧ verseTotal .Hebrew v4_73 = 2662 := ⟨rfl, rfl⟩

/-- Psalms 103:2 (Pym 30, 2019). -/
def v4_74 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Kaf, .Het, .Yod],
    [.Kaf, .Lamed],
    [.Gimel, .Mem, .Vav, .Lamed, .Yod, .Vav]
  ]
theorem v4_74_pair : verseCount .Hebrew v4_74 = 30 ∧ verseTotal .Hebrew v4_74 = 2019 := ⟨rfl, rfl⟩

/-- Psalms 103:3 (Pym 26, 1184). -/
def v4_75 : VerseOf .Hebrew := [
    [.He, .Samekh, .Lamed, .Het],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Vav, .Nun, .Kaf, .Yod],
    [.He, .Resh, .Pe, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Tav, .Het, .Lamed, .Alef, .Yod, .Kaf, .Yod]
  ]
theorem v4_75_pair : verseCount .Hebrew v4_75 = 26 ∧ verseTotal .Hebrew v4_75 = 1184 := ⟨rfl, rfl⟩

/-- Psalms 103:4 (Pym 30, 1581). -/
def v4_76 : VerseOf .Hebrew := [
    [.He, .Gimel, .Vav, .Alef, .Lamed],
    [.Mem, .Shin, .Het, .Tav],
    [.Het, .Yod, .Yod, .Kaf, .Yod],
    [.He, .Mem, .Ayin, .Tet, .Resh, .Kaf, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Resh, .Het, .Mem, .Yod, .MemFinal]
  ]
theorem v4_76_pair : verseCount .Hebrew v4_76 = 30 ∧ verseTotal .Hebrew v4_76 = 1581 := ⟨rfl, rfl⟩

/-- Psalms 103:5 (Pym 30, 2598). -/
def v4_77 : VerseOf .Hebrew := [
    [.He, .Mem, .Shin, .Bet, .Yod, .Ayin],
    [.Bet, .Tet, .Vav, .Bet],
    [.Ayin, .Dalet, .Yod, .KafFinal],
    [.Tav, .Tav, .Het, .Dalet, .Shin],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .Kaf, .Yod]
  ]
theorem v4_77_pair : verseCount .Hebrew v4_77 = 30 ∧ verseTotal .Hebrew v4_77 = 2598 := ⟨rfl, rfl⟩

/-- Psalms 103:6 (Pym 28, 2092). -/
def v4_78 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Tsadi, .Dalet, .Qof, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Shin, .Vav, .Qof, .Yod, .MemFinal]
  ]
theorem v4_78_pair : verseCount .Hebrew v4_78 = 28 ∧ verseTotal .Hebrew v4_78 = 2092 := ⟨rfl, rfl⟩

/-- Psalms 103:7 (Pym 31, 1910). -/
def v4_79 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Yod, .Ayin],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Lamed, .Mem, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v4_79_pair : verseCount .Hebrew v4_79 = 31 ∧ verseTotal .Hebrew v4_79 = 1910 := ⟨rfl, rfl⟩

/-- Psalms 103:8 (Pym 26, 1032). -/
def v4_80 : VerseOf .Hebrew := [
    [.Resh, .Het, .Vav, .MemFinal],
    [.Vav, .Het, .Nun, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Het, .Samekh, .Dalet]
  ]
theorem v4_80_pair : verseCount .Hebrew v4_80 = 26 ∧ verseTotal .Hebrew v4_80 = 1032 := ⟨rfl, rfl⟩

/-- Psalms 103:9 (Pym 22, 869). -/
def v4_81 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Yod, .Resh, .Yod, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Tet, .Vav, .Resh]
  ]
theorem v4_81_pair : verseCount .Hebrew v4_81 = 22 ∧ verseTotal .Hebrew v4_81 = 869 := ⟨rfl, rfl⟩

/-- Psalms 103:10 (Pym 34, 1484). -/
def v4_82 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Kaf, .Het, .Tet, .Alef, .Yod, .Nun, .Vav],
    [.Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Ayin, .Vav, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Gimel, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v4_82_pair : verseCount .Hebrew v4_82 = 34 ∧ verseTotal .Hebrew v4_82 = 1484 := ⟨rfl, rfl⟩

/-- Psalms 103:11 (Pym 30, 1456). -/
def v4_83 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Gimel, .Bet, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Bet, .Resh],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Alef, .Yod, .Vav]
  ]
theorem v4_83_pair : verseCount .Hebrew v4_83 = 30 ∧ verseTotal .Hebrew v4_83 = 1456 := ⟨rfl, rfl⟩

/-- Psalms 103:12 (Pym 30, 2311). -/
def v4_84 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Het, .Qof],
    [.Mem, .Zayin, .Resh, .Het],
    [.Mem, .Mem, .Ayin, .Resh, .Bet],
    [.He, .Resh, .Het, .Yod, .Qof],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Tav],
    [.Pe, .Shin, .Ayin, .Yod, .Nun, .Vav]
  ]
theorem v4_84_pair : verseCount .Hebrew v4_84 = 30 ∧ verseTotal .Hebrew v4_84 = 2311 := ⟨rfl, rfl⟩

/-- Psalms 103:13 (Pym 26, 1074). -/
def v4_85 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Het, .MemFinal],
    [.Alef, .Bet],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Resh, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Alef, .Yod, .Vav]
  ]
theorem v4_85_pair : verseCount .Hebrew v4_85 = 26 ∧ verseTotal .Hebrew v4_85 = 1074 := ⟨rfl, rfl⟩

/-- Psalms 103:14 (Pym 27, 1210). -/
def v4_86 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Yod, .Tsadi, .Resh, .Nun, .Vav],
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .Pe, .Resh],
    [.Alef, .Nun, .Het, .Nun, .Vav]
  ]
theorem v4_86_pair : verseCount .Hebrew v4_86 = 27 ∧ verseTotal .Hebrew v4_86 = 1210 := ⟨rfl, rfl⟩

/-- Psalms 103:15 (Pym 27, 1545). -/
def v4_87 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Vav, .Shin],
    [.Kaf, .Het, .Tsadi, .Yod, .Resh],
    [.Yod, .Mem, .Yod, .Vav],
    [.Kaf, .Tsadi, .Yod, .TsadiFinal],
    [.He, .Shin, .Dalet, .He],
    [.Kaf, .NunFinal],
    [.Yod, .Tsadi, .Yod, .TsadiFinal]
  ]
theorem v4_87_pair : verseCount .Hebrew v4_87 = 27 ∧ verseTotal .Hebrew v4_87 = 1545 := ⟨rfl, rfl⟩

/-- Psalms 103:16 (Pym 34, 1257). -/
def v4_88 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.Ayin, .Bet, .Resh, .He],
    [.Bet, .Vav],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Yod, .Resh, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v4_88_pair : verseCount .Hebrew v4_88 = 34 ∧ verseTotal .Hebrew v4_88 = 1257 := ⟨rfl, rfl⟩

/-- Psalms 103:17 (Pym 41, 1643). -/
def v4_89 : VerseOf .Hebrew := [
    [.Vav, .Het, .Samekh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Alef, .Yod, .Vav],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v4_89_pair : verseCount .Hebrew v4_89 = 41 ∧ verseTotal .Hebrew v4_89 = 1643 := ⟨rfl, rfl⟩

/-- Psalms 103:18 (Pym 27, 2517). -/
def v4_90 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Resh, .Yod],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Vav, .Lamed, .Zayin, .Kaf, .Resh, .Yod],
    [.Pe, .Qof, .Dalet, .Yod, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav, .MemFinal]
  ]
theorem v4_90_pair : verseCount .Hebrew v4_90 = 27 ∧ verseTotal .Hebrew v4_90 = 2517 := ⟨rfl, rfl⟩

/-- Psalms 103:19 (Pym 31, 1525). -/
def v4_91 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Lamed, .He]
  ]
theorem v4_91_pair : verseCount .Hebrew v4_91 = 31 ∧ verseTotal .Hebrew v4_91 = 1525 := ⟨rfl, rfl⟩

/-- Psalms 103:20 (Pym 39, 1986). -/
def v4_92 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .Vav],
    [.Gimel, .Bet, .Resh, .Yod],
    [.Kaf, .Het],
    [.Ayin, .Shin, .Yod],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .Vav]
  ]
theorem v4_92_pair : verseCount .Hebrew v4_92 = 39 ∧ verseTotal .Hebrew v4_92 = 1986 := ⟨rfl, rfl⟩

/-- Psalms 103:21 (Pym 29, 2101). -/
def v4_93 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .Yod, .Vav],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .Vav],
    [.Ayin, .Shin, .Yod],
    [.Resh, .Tsadi, .Vav, .Nun, .Vav]
  ]
theorem v4_93_pair : verseCount .Hebrew v4_93 = 29 ∧ verseTotal .Hebrew v4_93 = 2101 := ⟨rfl, rfl⟩

/-- Psalms 103:22 (Pym 43, 3283). -/
def v4_94 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Qof, .Mem, .Vav, .Tav],
    [.Mem, .Mem, .Shin, .Lamed, .Tav, .Vav],
    [.Bet, .Resh, .Kaf, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_94_pair : verseCount .Hebrew v4_94 = 43 ∧ verseTotal .Hebrew v4_94 = 3283 := ⟨rfl, rfl⟩

/-- Psalms 104:1 (Pym 40, 2615). -/
def v4_95 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Gimel, .Dalet, .Lamed, .Tav],
    [.Mem, .Alef, .Dalet],
    [.He, .Vav, .Dalet],
    [.Vav, .He, .Dalet, .Resh],
    [.Lamed, .Bet, .Shin, .Tav]
  ]
theorem v4_95_pair : verseCount .Hebrew v4_95 = 40 ∧ verseTotal .Hebrew v4_95 = 2615 := ⟨rfl, rfl⟩

/-- Psalms 104:2 (Pym 25, 1461). -/
def v4_96 : VerseOf .Hebrew := [
    [.Ayin, .Tet, .He],
    [.Alef, .Vav, .Resh],
    [.Kaf, .Shin, .Lamed, .Mem, .He],
    [.Nun, .Vav, .Tet, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod, .Resh, .Yod, .Ayin, .He]
  ]
theorem v4_96_pair : verseCount .Hebrew v4_96 = 25 ∧ verseTotal .Hebrew v4_96 = 1461 := ⟨rfl, rfl⟩

/-- Psalms 104:3 (Pym 42, 2249). -/
def v4_97 : VerseOf .Hebrew := [
    [.He, .Mem, .Qof, .Resh, .He],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.He, .Shin, .MemFinal],
    [.Ayin, .Bet, .Yod, .MemFinal],
    [.Resh, .Kaf, .Vav, .Bet, .Vav],
    [.He, .Mem, .He, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod],
    [.Resh, .Vav, .Het]
  ]
theorem v4_97_pair : verseCount .Hebrew v4_97 = 42 ∧ verseTotal .Hebrew v4_97 = 2249 := ⟨rfl, rfl⟩

/-- Psalms 104:4 (Pym 25, 2403). -/
def v4_98 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .Vav],
    [.Resh, .Vav, .Het, .Vav, .Tav],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .Vav],
    [.Alef, .Shin],
    [.Lamed, .He, .Tet]
  ]
theorem v4_98_pair : verseCount .Hebrew v4_98 = 25 ∧ verseTotal .Hebrew v4_98 = 2403 := ⟨rfl, rfl⟩

/-- Psalms 104:5 (Pym 27, 1309). -/
def v4_99 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Mem, .Kaf, .Vav, .Nun, .Yod, .He],
    [.Bet, .Lamed],
    [.Tav, .Mem, .Vav, .Tet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v4_99_pair : verseCount .Hebrew v4_99 = 27 ∧ verseTotal .Hebrew v4_99 = 1309 := ⟨rfl, rfl⟩

/-- Psalms 104:6 (Pym 28, 1880). -/
def v4_100 : VerseOf .Hebrew := [
    [.Tav, .He, .Vav, .MemFinal],
    [.Kaf, .Lamed, .Bet, .Vav, .Shin],
    [.Kaf, .Samekh, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v4_100_pair : verseCount .Hebrew v4_100 = 28 ∧ verseTotal .Hebrew v4_100 = 1880 := ⟨rfl, rfl⟩

/-- Psalms 104:7 (Pym 28, 1682). -/
def v4_101 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.Gimel, .Ayin, .Resh, .Tav, .KafFinal],
    [.Yod, .Nun, .Vav, .Samekh, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.Qof, .Vav, .Lamed],
    [.Resh, .Ayin, .Mem, .KafFinal],
    [.Yod, .Het, .Pe, .Zayin, .Vav, .NunFinal]
  ]
theorem v4_101_pair : verseCount .Hebrew v4_101 = 28 ∧ verseTotal .Hebrew v4_101 = 1682 := ⟨rfl, rfl⟩

/-- Psalms 104:8 (Pym 32, 1947). -/
def v4_102 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Lamed, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Bet, .Qof, .Ayin, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Zayin, .He],
    [.Yod, .Samekh, .Dalet, .Tav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v4_102_pair : verseCount .Hebrew v4_102 = 32 ∧ verseTotal .Hebrew v4_102 = 1947 := ⟨rfl, rfl⟩

/-- Psalms 104:9 (Pym 32, 2369). -/
def v4_103 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Shin, .Mem, .Tav],
    [.Bet, .Lamed],
    [.Yod, .Ayin, .Bet, .Resh, .Vav, .NunFinal],
    [.Bet, .Lamed],
    [.Yod, .Shin, .Vav, .Bet, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v4_103_pair : verseCount .Hebrew v4_103 = 32 ∧ verseTotal .Hebrew v4_103 = 2369 := ⟨rfl, rfl⟩

/-- Psalms 104:10 (Pym 30, 1181). -/
def v4_104 : VerseOf .Hebrew := [
    [.He, .Mem, .Shin, .Lamed, .Het],
    [.Mem, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .He, .Lamed, .Kaf, .Vav, .NunFinal]
  ]
theorem v4_104_pair : verseCount .Hebrew v4_104 = 30 ∧ verseTotal .Hebrew v4_104 = 1181 := ⟨rfl, rfl⟩

/-- Psalms 104:11 (Pym 27, 2224). -/
def v4_105 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Qof, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav, .Vav],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Shin, .Bet, .Resh, .Vav],
    [.Pe, .Resh, .Alef, .Yod, .MemFinal],
    [.Tsadi, .Mem, .Alef, .MemFinal]
  ]
theorem v4_105_pair : verseCount .Hebrew v4_105 = 27 ∧ verseTotal .Hebrew v4_105 = 2224 := ⟨rfl, rfl⟩

/-- Psalms 104:12 (Pym 34, 1997). -/
def v4_106 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Kaf, .Vav, .NunFinal],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Ayin, .Pe, .Alef, .Yod, .MemFinal],
    [.Yod, .Tav, .Nun, .Vav],
    [.Qof, .Vav, .Lamed]
  ]
theorem v4_106_pair : verseCount .Hebrew v4_106 = 34 ∧ verseTotal .Hebrew v4_106 = 1997 := ⟨rfl, rfl⟩

/-- Psalms 104:13 (Pym 33, 3110). -/
def v4_107 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Qof, .He],
    [.He, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.Mem, .Pe, .Resh, .Yod],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Tav, .Shin, .Bet, .Ayin],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v4_107_pair : verseCount .Hebrew v4_107 = 33 ∧ verseTotal .Hebrew v4_107 = 3110 := ⟨rfl, rfl⟩

/-- Psalms 104:14 (Pym 42, 2118). -/
def v4_108 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Mem, .Yod, .Het],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Lamed, .Bet, .He, .Mem, .He],
    [.Vav, .Ayin, .Shin, .Bet],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Lamed, .Het, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v4_108_pair : verseCount .Hebrew v4_108 = 42 ∧ verseTotal .Hebrew v4_108 = 2118 := ⟨rfl, rfl⟩

/-- Psalms 104:15 (Pym 44, 2224). -/
def v4_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Lamed, .Bet, .Bet],
    [.Alef, .Nun, .Vav, .Shin],
    [.Lamed, .He, .Tsadi, .He, .Yod, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .NunFinal],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Lamed, .Bet, .Bet],
    [.Alef, .Nun, .Vav, .Shin],
    [.Yod, .Samekh, .Ayin, .Dalet]
  ]
theorem v4_109_pair : verseCount .Hebrew v4_109 = 44 ∧ verseTotal .Hebrew v4_109 = 2224 := ⟨rfl, rfl⟩

/-- Psalms 104:16 (Pym 27, 1570). -/
def v4_110 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Ayin, .Tsadi, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .Zayin, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .Ayin]
  ]
theorem v4_110_pair : verseCount .Hebrew v4_110 = 27 ∧ verseTotal .Hebrew v4_110 = 1570 := ⟨rfl, rfl⟩

/-- Psalms 104:17 (Pym 30, 2539). -/
def v4_111 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Tsadi, .Pe, .Resh, .Yod, .MemFinal],
    [.Yod, .Qof, .Nun, .Nun, .Vav],
    [.Het, .Samekh, .Yod, .Dalet, .He],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav, .He]
  ]
theorem v4_111_pair : verseCount .Hebrew v4_111 = 30 ∧ verseTotal .Hebrew v4_111 = 2539 := ⟨rfl, rfl⟩

/-- Psalms 104:18 (Pym 31, 1343). -/
def v4_112 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod, .MemFinal],
    [.He, .Gimel, .Bet, .He, .Yod, .MemFinal],
    [.Lamed, .Yod, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Mem, .Het, .Samekh, .He],
    [.Lamed, .Shin, .Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v4_112_pair : verseCount .Hebrew v4_112 = 31 ∧ verseTotal .Hebrew v4_112 = 1343 := ⟨rfl, rfl⟩

/-- Psalms 104:19 (Pym 24, 1572). -/
def v4_113 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Yod, .Resh, .Het],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Shin, .Mem, .Shin],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .Bet, .Vav, .Alef, .Vav]
  ]
theorem v4_113_pair : verseCount .Hebrew v4_113 = 24 ∧ verseTotal .Hebrew v4_113 = 1572 := ⟨rfl, rfl⟩

/-- Psalms 104:20 (Pym 29, 3236). -/
def v4_114 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Tav],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Yod, .Lamed, .He],
    [.Bet, .Vav],
    [.Tav, .Resh, .Mem, .Shin],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav, .Vav],
    [.Yod, .Ayin, .Resh]
  ]
theorem v4_114_pair : verseCount .Hebrew v4_114 = 29 ∧ verseTotal .Hebrew v4_114 = 3236 := ⟨rfl, rfl⟩

/-- Psalms 104:21 (Pym 28, 1638). -/
def v4_115 : VerseOf .Hebrew := [
    [.He, .Kaf, .Pe, .Yod, .Resh, .Yod, .MemFinal],
    [.Shin, .Alef, .Gimel, .Yod, .MemFinal],
    [.Lamed, .Tet, .Resh, .PeFinal],
    [.Vav, .Lamed, .Bet, .Qof, .Shin],
    [.Mem, .Alef, .Lamed],
    [.Alef, .Kaf, .Lamed, .MemFinal]
  ]
theorem v4_115_pair : verseCount .Hebrew v4_115 = 28 ∧ verseTotal .Hebrew v4_115 = 1638 := ⟨rfl, rfl⟩

/-- Psalms 104:22 (Pym 29, 2468). -/
def v4_116 : VerseOf .Hebrew := [
    [.Tav, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin],
    [.Yod, .Alef, .Samekh, .Pe, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Ayin, .Vav, .Nun, .Tav, .MemFinal],
    [.Yod, .Resh, .Bet, .Tsadi, .Vav, .NunFinal]
  ]
theorem v4_116_pair : verseCount .Hebrew v4_116 = 29 ∧ verseTotal .Hebrew v4_116 = 2468 := ⟨rfl, rfl⟩

/-- Psalms 104:23 (Pym 24, 1236). -/
def v4_117 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Pe, .Ayin, .Lamed, .Vav],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Tav, .Vav],
    [.Ayin, .Dalet, .Yod],
    [.Ayin, .Resh, .Bet]
  ]
theorem v4_117_pair : verseCount .Hebrew v4_117 = 24 ∧ verseTotal .Hebrew v4_117 = 1236 := ⟨rfl, rfl⟩

/-- Psalms 104:24 (Pym 39, 2266). -/
def v4_118 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Resh, .Bet, .Vav],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Lamed, .Alef, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Qof, .Nun, .Yod, .Nun, .KafFinal]
  ]
theorem v4_118_pair : verseCount .Hebrew v4_118 = 39 ∧ verseTotal .Hebrew v4_118 = 2266 := ⟨rfl, rfl⟩

/-- Psalms 104:25 (Pym 46, 3259). -/
def v4_119 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.He, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Resh, .Het, .Bet],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Resh, .Mem, .Shin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Het, .Yod, .Vav, .Tav],
    [.Qof, .Tet, .Nun, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav]
  ]
theorem v4_119_pair : verseCount .Hebrew v4_119 = 46 ∧ verseTotal .Hebrew v4_119 = 3259 := ⟨rfl, rfl⟩

/-- Psalms 104:26 (Pym 30, 2582). -/
def v4_120 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Yod, .He, .Lamed, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Vav, .Yod, .Tav, .NunFinal],
    [.Zayin, .He],
    [.Yod, .Tsadi, .Resh, .Tav],
    [.Lamed, .Shin, .Het, .Qof],
    [.Bet, .Vav]
  ]
theorem v4_120_pair : verseCount .Hebrew v4_120 = 30 ∧ verseTotal .Hebrew v4_120 = 2582 := ⟨rfl, rfl⟩

/-- Psalms 104:27 (Pym 24, 2118). -/
def v4_121 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Shin, .Bet, .Resh, .Vav, .NunFinal],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Kaf, .Lamed, .MemFinal],
    [.Bet, .Ayin, .Tav, .Vav]
  ]
theorem v4_121_pair : verseCount .Hebrew v4_121 = 24 ∧ verseTotal .Hebrew v4_121 = 2118 := ⟨rfl, rfl⟩

/-- Psalms 104:28 (Pym 28, 2507). -/
def v4_122 : VerseOf .Hebrew := [
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Lamed, .Qof, .Tet, .Vav, .NunFinal],
    [.Tav, .Pe, .Tav, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Yod, .Shin, .Bet, .Ayin, .Vav, .NunFinal],
    [.Tet, .Vav, .Bet]
  ]
theorem v4_122_pair : verseCount .Hebrew v4_122 = 28 ∧ verseTotal .Hebrew v4_122 = 2507 := ⟨rfl, rfl⟩

/-- Psalms 104:29 (Pym 41, 3073). -/
def v4_123 : VerseOf .Hebrew := [
    [.Tav, .Samekh, .Tav, .Yod, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .Bet, .He, .Lamed, .Vav, .NunFinal],
    [.Tav, .Samekh, .PeFinal],
    [.Resh, .Vav, .Het, .MemFinal],
    [.Yod, .Gimel, .Vav, .Ayin, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Pe, .Resh, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet, .Vav, .NunFinal]
  ]
theorem v4_123_pair : verseCount .Hebrew v4_123 = 41 ∧ verseTotal .Hebrew v4_123 = 3073 := ⟨rfl, rfl⟩

/-- Psalms 104:30 (Pym 26, 2149). -/
def v4_124 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Lamed, .Het],
    [.Resh, .Vav, .Het, .KafFinal],
    [.Yod, .Bet, .Resh, .Alef, .Vav, .NunFinal],
    [.Vav, .Tav, .Het, .Dalet, .Shin],
    [.Pe, .Nun, .Yod],
    [.Alef, .Dalet, .Mem, .He]
  ]
theorem v4_124_pair : verseCount .Hebrew v4_124 = 26 ∧ verseTotal .Hebrew v4_124 = 2149 := ⟨rfl, rfl⟩

/-- Psalms 104:31 (Pym 30, 1071). -/
def v4_125 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Ayin, .Shin, .Yod, .Vav]
  ]
theorem v4_125_pair : verseCount .Hebrew v4_125 = 30 ∧ verseTotal .Hebrew v4_125 = 1071 := ⟨rfl, rfl⟩

/-- Psalms 104:32 (Pym 28, 1849). -/
def v4_126 : VerseOf .Hebrew := [
    [.He, .Mem, .Bet, .Yod, .Tet],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Resh, .Ayin, .Dalet],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Nun, .Vav]
  ]
theorem v4_126_pair : verseCount .Hebrew v4_126 = 28 ∧ verseTotal .Hebrew v4_126 = 1849 := ⟨rfl, rfl⟩

/-- Psalms 104:33 (Pym 29, 1023). -/
def v4_127 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Het, .Yod, .Yod],
    [.Alef, .Zayin, .Mem, .Resh, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Bet, .Ayin, .Vav, .Dalet, .Yod]
  ]
theorem v4_127_pair : verseCount .Hebrew v4_127 = 29 ∧ verseTotal .Hebrew v4_127 = 1023 := ⟨rfl, rfl⟩

/-- Psalms 104:34 (Pym 25, 1184). -/
def v4_128 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Resh, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Yod, .Het, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Shin, .Mem, .Het],
    [.Bet, .Yod, .He, .Vav, .He]
  ]
theorem v4_128_pair : verseCount .Hebrew v4_128 = 25 ∧ verseTotal .Hebrew v4_128 = 1184 := ⟨rfl, rfl⟩

/-- Psalms 104:35 (Pym 48, 2902). -/
def v4_129 : VerseOf .Hebrew := [
    [.Yod, .Tav, .Mem, .Vav],
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Bet, .Resh, .Kaf, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v4_129_pair : verseCount .Hebrew v4_129 = 48 ∧ verseTotal .Hebrew v4_129 = 2902 := ⟨rfl, rfl⟩

/-- Psalms 105:1 (Pym 36, 1557). -/
def v4_130 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Alef, .Vav],
    [.Bet, .Shin, .Mem, .Vav],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Vav],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v4_130_pair : verseCount .Hebrew v4_130 = 36 ∧ verseTotal .Hebrew v4_130 = 1557 := ⟨rfl, rfl⟩

/-- Psalms 105:2 (Pym 27, 1800). -/
def v4_131 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Yod, .Het, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v4_131_pair : verseCount .Hebrew v4_131 = 27 ∧ verseTotal .Hebrew v4_131 = 1800 := ⟨rfl, rfl⟩

/-- Psalms 105:3 (Pym 28, 2096). -/
def v4_132 : VerseOf .Hebrew := [
    [.He, .Tav, .He, .Lamed, .Lamed, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Yod, .Shin, .Mem, .Het],
    [.Lamed, .Bet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_132_pair : verseCount .Hebrew v4_132 = 28 ∧ verseTotal .Hebrew v4_132 = 2096 := ⟨rfl, rfl⟩

/-- Psalms 105:4 (Pym 24, 1633). -/
def v4_133 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Shin, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Zayin, .Vav],
    [.Bet, .Qof, .Shin, .Vav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v4_133_pair : verseCount .Hebrew v4_133 = 24 ∧ verseTotal .Hebrew v4_133 = 1633 := ⟨rfl, rfl⟩

/-- Psalms 105:5 (Pym 32, 2769). -/
def v4_134 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Pe, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Pe, .Yod, .Vav]
  ]
theorem v4_134_pair : verseCount .Hebrew v4_134 = 32 ∧ verseTotal .Hebrew v4_134 = 2769 := ⟨rfl, rfl⟩

/-- Psalms 105:6 (Pym 25, 1087). -/
def v4_135 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Het, .Yod, .Resh, .Yod, .Vav]
  ]
theorem v4_135_pair : verseCount .Hebrew v4_135 = 25 ∧ verseTotal .Hebrew v4_135 = 1087 := ⟨rfl, rfl⟩

/-- Psalms 105:7 (Pym 26, 933). -/
def v4_136 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .Vav]
  ]
theorem v4_136_pair : verseCount .Hebrew v4_136 = 26 ∧ verseTotal .Hebrew v4_136 = 933 := ⟨rfl, rfl⟩

/-- Psalms 105:8 (Pym 26, 1679). -/
def v4_137 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Tsadi, .Vav, .He],
    [.Lamed, .Alef, .Lamed, .PeFinal],
    [.Dalet, .Vav, .Resh]
  ]
theorem v4_137_pair : verseCount .Hebrew v4_137 = 26 ∧ verseTotal .Hebrew v4_137 = 1679 := ⟨rfl, rfl⟩

/-- Psalms 105:9 (Pym 25, 3008). -/
def v4_138 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav, .Ayin, .Tav, .Vav],
    [.Lamed, .Yod, .Shin, .Het, .Qof]
  ]
theorem v4_138_pair : verseCount .Hebrew v4_138 = 25 ∧ verseTotal .Hebrew v4_138 = 3008 := ⟨rfl, rfl⟩

/-- Psalms 105:10 (Pym 29, 1824). -/
def v4_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Het, .Qof],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v4_139_pair : verseCount .Hebrew v4_139 = 29 ∧ verseTotal .Hebrew v4_139 = 1824 := ⟨rfl, rfl⟩

/-- Psalms 105:11 (Pym 27, 2242). -/
def v4_140 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Het, .Bet, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Kaf, .MemFinal]
  ]
theorem v4_140_pair : verseCount .Hebrew v4_140 = 27 ∧ verseTotal .Hebrew v4_140 = 2242 := ⟨rfl, rfl⟩

/-- Psalms 105:12 (Pym 24, 1698). -/
def v4_141 : VerseOf .Hebrew := [
    [.Bet, .He, .Yod, .Vav, .Tav, .MemFinal],
    [.Mem, .Tav, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Vav, .Gimel, .Resh, .Yod, .MemFinal],
    [.Bet, .He]
  ]
theorem v4_141_pair : verseCount .Hebrew v4_141 = 24 ∧ verseTotal .Hebrew v4_141 = 1698 := ⟨rfl, rfl⟩

/-- Psalms 105:13 (Pym 29, 1111). -/
def v4_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Mem, .Gimel, .Vav, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Mem, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Resh]
  ]
theorem v4_142_pair : verseCount .Hebrew v4_142 = 29 ∧ verseTotal .Hebrew v4_142 = 1111 := ⟨rfl, rfl⟩

/-- Psalms 105:14 (Pym 29, 1034). -/
def v4_143 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Nun, .Yod, .Het],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Qof, .MemFinal],
    [.Vav, .Yod, .Vav, .Kaf, .Het],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal]
  ]
theorem v4_143_pair : verseCount .Hebrew v4_143 = 29 ∧ verseTotal .Hebrew v4_143 = 1034 := ⟨rfl, rfl⟩

/-- Psalms 105:15 (Pym 25, 1696). -/
def v4_144 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Ayin, .Vav],
    [.Bet, .Mem, .Shin, .Yod, .Het, .Yod],
    [.Vav, .Lamed, .Nun, .Bet, .Yod, .Alef, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Ayin, .Vav]
  ]
theorem v4_144_pair : verseCount .Hebrew v4_144 = 25 ∧ verseTotal .Hebrew v4_144 = 1696 := ⟨rfl, rfl⟩

/-- Psalms 105:16 (Pym 25, 1669). -/
def v4_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Resh, .Ayin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Lamed],
    [.Mem, .Tet, .He],
    [.Lamed, .Het, .MemFinal],
    [.Shin, .Bet, .Resh]
  ]
theorem v4_145_pair : verseCount .Hebrew v4_145 = 25 ∧ verseTotal .Hebrew v4_145 = 1669 := ⟨rfl, rfl⟩

/-- Psalms 105:17 (Pym 24, 1436). -/
def v4_146 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Nun, .Mem, .Kaf, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v4_146_pair : verseCount .Hebrew v4_146 = 24 ∧ verseTotal .Hebrew v4_146 = 1436 := ⟨rfl, rfl⟩

/-- Psalms 105:18 (Pym 23, 1112). -/
def v4_147 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Vav],
    [.Bet, .Kaf, .Bet, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Bet, .Alef, .He],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v4_147_pair : verseCount .Hebrew v4_147 = 23 ∧ verseTotal .Hebrew v4_147 = 1112 := ⟨rfl, rfl⟩

/-- Psalms 105:19 (Pym 24, 2207). -/
def v4_148 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Ayin, .Tav],
    [.Bet, .Alef],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Resh, .Pe, .Tav, .He, .Vav]
  ]
theorem v4_148_pair : verseCount .Hebrew v4_148 = 24 ∧ verseTotal .Hebrew v4_148 = 2207 := ⟨rfl, rfl⟩

/-- Psalms 105:20 (Pym 27, 2110). -/
def v4_149 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tav, .Yod, .Resh, .He, .Vav],
    [.Mem, .Shin, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Tav, .Het, .He, .Vav]
  ]
theorem v4_149_pair : verseCount .Hebrew v4_149 = 27 ∧ verseTotal .Hebrew v4_149 = 2110 := ⟨rfl, rfl⟩

/-- Psalms 105:21 (Pym 24, 1499). -/
def v4_150 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Vav],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Qof, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v4_150_pair : verseCount .Hebrew v4_150 = 24 ∧ verseTotal .Hebrew v4_150 = 1499 := ⟨rfl, rfl⟩

/-- Psalms 105:22 (Pym 23, 1502). -/
def v4_151 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Samekh, .Resh],
    [.Shin, .Resh, .Yod, .Vav],
    [.Bet, .Nun, .Pe, .Shin, .Vav],
    [.Vav, .Zayin, .Qof, .Nun, .Yod, .Vav],
    [.Yod, .Het, .Kaf, .MemFinal]
  ]
theorem v4_151_pair : verseCount .Hebrew v4_151 = 23 ∧ verseTotal .Hebrew v4_151 = 1502 := ⟨rfl, rfl⟩

/-- Psalms 105:23 (Pym 27, 1672). -/
def v4_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Gimel, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .MemFinal]
  ]
theorem v4_152_pair : verseCount .Hebrew v4_152 = 27 ∧ verseTotal .Hebrew v4_152 = 1672 := ⟨rfl, rfl⟩

/-- Psalms 105:24 (Pym 24, 1431). -/
def v4_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Ayin, .Tsadi, .Mem, .He, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .Vav]
  ]
theorem v4_153_pair : verseCount .Hebrew v4_153 = 24 ∧ verseTotal .Hebrew v4_153 = 1431 := ⟨rfl, rfl⟩

/-- Psalms 105:25 (Pym 25, 1303). -/
def v4_154 : VerseOf .Hebrew := [
    [.He, .Pe, .KafFinal],
    [.Lamed, .Bet, .MemFinal],
    [.Lamed, .Shin, .Nun, .Alef],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .He, .Tav, .Nun, .Kaf, .Lamed],
    [.Bet, .Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v4_154_pair : verseCount .Hebrew v4_154 = 25 ∧ verseTotal .Hebrew v4_154 = 1303 := ⟨rfl, rfl⟩

/-- Psalms 105:26 (Pym 22, 1740). -/
def v4_155 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh],
    [.Bet, .Vav]
  ]
theorem v4_155_pair : verseCount .Hebrew v4_155 = 22 ∧ verseTotal .Hebrew v4_155 = 1740 := ⟨rfl, rfl⟩

/-- Psalms 105:27 (Pym 27, 2344). -/
def v4_156 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Vav],
    [.Bet, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Tav, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Pe, .Tav, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .MemFinal]
  ]
theorem v4_156_pair : verseCount .Hebrew v4_156 = 27 ∧ verseTotal .Hebrew v4_156 = 2344 := ⟨rfl, rfl⟩

/-- Psalms 105:28 (Pym 24, 1912). -/
def v4_157 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Yod, .Het, .Shin, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Vav, .Vav]
  ]
theorem v4_157_pair : verseCount .Hebrew v4_157 = 24 ∧ verseTotal .Hebrew v4_157 = 1912 := ⟨rfl, rfl⟩

/-- Psalms 105:29 (Pym 24, 2029). -/
def v4_158 : VerseOf .Hebrew := [
    [.He, .Pe, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Yod, .Mem, .Yod, .He, .MemFinal],
    [.Lamed, .Dalet, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Gimel, .Tav, .MemFinal]
  ]
theorem v4_158_pair : verseCount .Hebrew v4_158 = 24 ∧ verseTotal .Hebrew v4_158 = 2029 := ⟨rfl, rfl⟩

/-- Psalms 105:30 (Pym 25, 1784). -/
def v4_159 : VerseOf .Hebrew := [
    [.Shin, .Resh, .TsadiFinal],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Het, .Dalet, .Resh, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal]
  ]
theorem v4_159_pair : verseCount .Hebrew v4_159 = 25 ∧ verseTotal .Hebrew v4_159 = 1784 := ⟨rfl, rfl⟩

/-- Psalms 105:31 (Pym 22, 785). -/
def v4_160 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Resh, .Bet],
    [.Kaf, .Nun, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal]
  ]
theorem v4_160_pair : verseCount .Hebrew v4_160 = 22 ∧ verseTotal .Hebrew v4_160 = 785 := ⟨rfl, rfl⟩

/-- Psalms 105:32 (Pym 24, 2181). -/
def v4_161 : VerseOf .Hebrew := [
    [.Nun, .Tav, .NunFinal],
    [.Gimel, .Shin, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .Resh, .Dalet],
    [.Alef, .Shin],
    [.Lamed, .He, .Bet, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal]
  ]
theorem v4_161_pair : verseCount .Hebrew v4_161 = 24 ∧ verseTotal .Hebrew v4_161 = 2181 := ⟨rfl, rfl⟩

/-- Psalms 105:33 (Pym 25, 1865). -/
def v4_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Gimel, .Pe, .Nun, .MemFinal],
    [.Vav, .Tav, .Alef, .Nun, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Resh],
    [.Ayin, .TsadiFinal],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal]
  ]
theorem v4_162_pair : verseCount .Hebrew v4_162 = 25 ∧ verseTotal .Hebrew v4_162 = 1865 := ⟨rfl, rfl⟩

/-- Psalms 105:34 (Pym 23, 1061). -/
def v4_163 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Resh, .Bet, .He],
    [.Vav, .Yod, .Lamed, .Qof],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v4_163_pair : verseCount .Hebrew v4_163 = 23 ∧ verseTotal .Hebrew v4_163 = 1061 := ⟨rfl, rfl⟩

/-- Psalms 105:35 (Pym 28, 1664). -/
def v4_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Pe, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal]
  ]
theorem v4_164_pair : verseCount .Hebrew v4_164 = 28 ∧ verseTotal .Hebrew v4_164 = 1664 := ⟨rfl, rfl⟩

/-- Psalms 105:36 (Pym 26, 1735). -/
def v4_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Vav, .Nun, .MemFinal]
  ]
theorem v4_165_pair : verseCount .Hebrew v4_165 = 26 ∧ verseTotal .Hebrew v4_165 = 1735 := ⟨rfl, rfl⟩

/-- Psalms 105:37 (Pym 29, 1097). -/
def v4_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .Shin, .Bet, .Tet, .Yod, .Vav],
    [.Kaf, .Vav, .Shin, .Lamed]
  ]
theorem v4_166_pair : verseCount .Hebrew v4_166 = 29 ∧ verseTotal .Hebrew v4_166 = 1097 := ⟨rfl, rfl⟩

/-- Psalms 105:38 (Pym 27, 1738). -/
def v4_167 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Het],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Lamed],
    [.Pe, .Het, .Dalet, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v4_167_pair : verseCount .Hebrew v4_167 = 27 ∧ verseTotal .Hebrew v4_167 = 1738 := ⟨rfl, rfl⟩

/-- Psalms 105:39 (Pym 22, 1528). -/
def v4_168 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Shin],
    [.Ayin, .Nun, .NunFinal],
    [.Lamed, .Mem, .Samekh, .KafFinal],
    [.Vav, .Alef, .Shin],
    [.Lamed, .He, .Alef, .Yod, .Resh],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v4_168_pair : verseCount .Hebrew v4_168 = 22 ∧ verseTotal .Hebrew v4_168 = 1528 := ⟨rfl, rfl⟩

/-- Psalms 105:40 (Pym 24, 1592). -/
def v4_169 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Lamed, .Vav],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .Ayin, .MemFinal]
  ]
theorem v4_169_pair : verseCount .Hebrew v4_169 = 24 ∧ verseTotal .Hebrew v4_169 = 1592 := ⟨rfl, rfl⟩

/-- Psalms 105:41 (Pym 27, 1735). -/
def v4_170 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het],
    [.Tsadi, .Vav, .Resh],
    [.Vav, .Yod, .Zayin, .Vav, .Bet, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Tsadi, .Yod, .Vav, .Tav],
    [.Nun, .He, .Resh]
  ]
theorem v4_170_pair : verseCount .Hebrew v4_170 = 27 ∧ verseTotal .Hebrew v4_170 = 1735 := ⟨rfl, rfl⟩

/-- Psalms 105:42 (Pym 25, 2005). -/
def v4_171 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v4_171_pair : verseCount .Hebrew v4_171 = 25 ∧ verseTotal .Hebrew v4_171 = 2005 := ⟨rfl, rfl⟩

/-- Psalms 105:43 (Pym 25, 1781). -/
def v4_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Ayin, .Mem, .Vav],
    [.Bet, .Shin, .Shin, .Vav, .NunFinal],
    [.Bet, .Resh, .Nun, .He],
    [.Alef, .Tav],
    [.Bet, .Het, .Yod, .Resh, .Yod, .Vav]
  ]
theorem v4_172_pair : verseCount .Hebrew v4_172 = 25 ∧ verseTotal .Hebrew v4_172 = 1781 := ⟨rfl, rfl⟩

/-- Psalms 105:44 (Pym 30, 2090). -/
def v4_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .Lamed],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Yod, .Yod, .Resh, .Shin, .Vav]
  ]
theorem v4_173_pair : verseCount .Hebrew v4_173 = 30 ∧ verseTotal .Hebrew v4_173 = 2090 := ⟨rfl, rfl⟩

/-- Psalms 105:45 (Pym 32, 2430). -/
def v4_174 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Het, .Qof, .Yod, .Vav],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .Yod, .Vav],
    [.Yod, .Nun, .Tsadi, .Resh, .Vav],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v4_174_pair : verseCount .Hebrew v4_174 = 32 ∧ verseTotal .Hebrew v4_174 = 2430 := ⟨rfl, rfl⟩

/-- Psalms 106:1 (Pym 31, 494). -/
def v4_175 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v4_175_pair : verseCount .Hebrew v4_175 = 31 ∧ verseTotal .Hebrew v4_175 = 494 := ⟨rfl, rfl⟩

/-- Psalms 106:2 (Pym 28, 2124). -/
def v4_176 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Mem, .Lamed, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Mem, .Yod, .Ayin],
    [.Kaf, .Lamed],
    [.Tav, .He, .Lamed, .Tav, .Vav]
  ]
theorem v4_176_pair : verseCount .Hebrew v4_176 = 28 ∧ verseTotal .Hebrew v4_176 = 2124 := ⟨rfl, rfl⟩

/-- Psalms 106:3 (Pym 24, 2586). -/
def v4_177 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Shin, .He],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav]
  ]
theorem v4_177_pair : verseCount .Hebrew v4_177 = 24 ∧ verseTotal .Hebrew v4_177 = 2586 := ⟨rfl, rfl⟩

/-- Psalms 106:4 (Pym 29, 1843). -/
def v4_178 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Pe, .Qof, .Dalet, .Nun, .Yod],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal]
  ]
theorem v4_178_pair : verseCount .Hebrew v4_178 = 29 ∧ verseTotal .Hebrew v4_178 = 1843 := ⟨rfl, rfl⟩

/-- Psalms 106:5 (Pym 42, 3591). -/
def v4_179 : VerseOf .Hebrew := [
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Tet, .Vav, .Bet, .Tav],
    [.Bet, .Het, .Yod, .Resh, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Het],
    [.Bet, .Shin, .Mem, .Het, .Tav],
    [.Gimel, .Vav, .Yod, .KafFinal],
    [.Lamed, .He, .Tav, .He, .Lamed, .Lamed],
    [.Ayin, .MemFinal],
    [.Nun, .Het, .Lamed, .Tav, .KafFinal]
  ]
theorem v4_179_pair : verseCount .Hebrew v4_179 = 42 ∧ verseTotal .Hebrew v4_179 = 3591 := ⟨rfl, rfl⟩

/-- Psalms 106:6 (Pym 26, 1437). -/
def v4_180 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.He, .Ayin, .Vav, .Yod, .Nun, .Vav],
    [.He, .Resh, .Shin, .Ayin, .Nun, .Vav]
  ]
theorem v4_180_pair : verseCount .Hebrew v4_180 = 26 ∧ verseTotal .Hebrew v4_180 = 1437 := ⟨rfl, rfl⟩

/-- Psalms 106:7 (Pym 59, 3435). -/
def v4_181 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Shin, .Kaf, .Yod, .Lamed, .Vav],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Alef, .Tav],
    [.Resh, .Bet],
    [.Het, .Samekh, .Dalet, .Yod, .KafFinal],
    [.Vav, .Yod, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .MemFinal],
    [.Bet, .Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal]
  ]
theorem v4_181_pair : verseCount .Hebrew v4_181 = 59 ∧ verseTotal .Hebrew v4_181 = 3435 := ⟨rfl, rfl⟩

/-- Psalms 106:8 (Pym 28, 2121). -/
def v4_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .Vav],
    [.Lamed, .He, .Vav, .Dalet, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .Vav]
  ]
theorem v4_182_pair : verseCount .Hebrew v4_182 = 28 ∧ verseTotal .Hebrew v4_182 = 2121 := ⟨rfl, rfl⟩

/-- Psalms 106:9 (Pym 34, 1954). -/
def v4_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Ayin, .Resh],
    [.Bet, .Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Vav, .Yod, .Het, .Resh, .Bet],
    [.Vav, .Yod, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Tav, .He, .Mem, .Vav, .Tav],
    [.Kaf, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v4_183_pair : verseCount .Hebrew v4_183 = 34 ∧ verseTotal .Hebrew v4_183 = 1954 := ⟨rfl, rfl⟩

/-- Psalms 106:10 (Pym 27, 1016). -/
def v4_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Shin, .Vav, .Nun, .Alef],
    [.Vav, .Yod, .Gimel, .Alef, .Lamed, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v4_184_pair : verseCount .Hebrew v4_184 = 27 ∧ verseTotal .Hebrew v4_184 = 1016 := ⟨rfl, rfl⟩

/-- Psalms 106:11 (Pym 25, 1322). -/
def v4_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Samekh, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Tav, .Resh]
  ]
theorem v4_185_pair : verseCount .Hebrew v4_185 = 25 ∧ verseTotal .Hebrew v4_185 = 1322 := ⟨rfl, rfl⟩

/-- Psalms 106:12 (Pym 23, 1714). -/
def v4_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Yod, .Shin, .Yod, .Resh, .Vav],
    [.Tav, .He, .Lamed, .Tav, .Vav]
  ]
theorem v4_186_pair : verseCount .Hebrew v4_186 = 23 ∧ verseTotal .Hebrew v4_186 = 1714 := ⟨rfl, rfl⟩

/-- Psalms 106:13 (Pym 23, 1672). -/
def v4_187 : VerseOf .Hebrew := [
    [.Mem, .He, .Resh, .Vav],
    [.Shin, .Kaf, .Het, .Vav],
    [.Mem, .Ayin, .Shin, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Het, .Kaf, .Vav],
    [.Lamed, .Ayin, .Tsadi, .Tav, .Vav]
  ]
theorem v4_187_pair : verseCount .Hebrew v4_187 = 23 ∧ verseTotal .Hebrew v4_187 = 1672 := ⟨rfl, rfl⟩

/-- Psalms 106:14 (Pym 29, 1670). -/
def v4_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Alef, .Vav, .Vav],
    [.Tav, .Alef, .Vav, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Shin, .Yod, .Mem, .Vav, .NunFinal]
  ]
theorem v4_188_pair : verseCount .Hebrew v4_188 = 29 ∧ verseTotal .Hebrew v4_188 = 1670 := ⟨rfl, rfl⟩

/-- Psalms 106:15 (Pym 26, 2401). -/
def v4_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Alef, .Lamed, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Resh, .Zayin, .Vav, .NunFinal],
    [.Bet, .Nun, .Pe, .Shin, .MemFinal]
  ]
theorem v4_189_pair : verseCount .Hebrew v4_189 = 26 ∧ verseTotal .Hebrew v4_189 = 2401 := ⟨rfl, rfl⟩

/-- Psalms 106:16 (Pym 28, 1375). -/
def v4_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Nun, .Alef, .Vav],
    [.Lamed, .Mem, .Shin, .He],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_190_pair : verseCount .Hebrew v4_190 = 28 ∧ verseTotal .Hebrew v4_190 = 1375 := ⟨rfl, rfl⟩

/-- Psalms 106:17 (Pym 29, 3454). -/
def v4_191 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Tav, .Het],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Bet, .Lamed, .Ayin],
    [.Dalet, .Tav, .NunFinal],
    [.Vav, .Tav, .Kaf, .Samekh],
    [.Ayin, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Alef, .Bet, .Yod, .Resh, .MemFinal]
  ]
theorem v4_191_pair : verseCount .Hebrew v4_191 = 29 ∧ verseTotal .Hebrew v4_191 = 3454 := ⟨rfl, rfl⟩

/-- Psalms 106:18 (Pym 25, 2601). -/
def v4_192 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Ayin, .Resh],
    [.Alef, .Shin],
    [.Bet, .Ayin, .Dalet, .Tav, .MemFinal],
    [.Lamed, .He, .Bet, .He],
    [.Tav, .Lamed, .He, .Tet],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v4_192_pair : verseCount .Hebrew v4_192 = 25 ∧ verseTotal .Hebrew v4_192 = 2601 := ⟨rfl, rfl⟩

/-- Psalms 106:19 (Pym 23, 1592). -/
def v4_193 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Shin, .Vav],
    [.Ayin, .Gimel, .Lamed],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Mem, .Samekh, .Kaf, .He]
  ]
theorem v4_193_pair : verseCount .Hebrew v4_193 = 23 ∧ verseTotal .Hebrew v4_193 = 1592 := ⟨rfl, rfl⟩

/-- Psalms 106:20 (Pym 28, 2538). -/
def v4_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet, .MemFinal],
    [.Bet, .Tav, .Bet, .Nun, .Yod, .Tav],
    [.Shin, .Vav, .Resh],
    [.Alef, .Kaf, .Lamed],
    [.Ayin, .Shin, .Bet]
  ]
theorem v4_194_pair : verseCount .Hebrew v4_194 = 28 ∧ verseTotal .Hebrew v4_194 = 2538 := ⟨rfl, rfl⟩

/-- Psalms 106:21 (Pym 26, 2031). -/
def v4_195 : VerseOf .Hebrew := [
    [.Shin, .Kaf, .Het, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v4_195_pair : verseCount .Hebrew v4_195 = 26 ∧ verseTotal .Hebrew v4_195 = 2031 := ⟨rfl, rfl⟩

/-- Psalms 106:22 (Pym 25, 1867). -/
def v4_196 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .MemFinal],
    [.Nun, .Vav, .Resh, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal]
  ]
theorem v4_196_pair : verseCount .Hebrew v4_196 = 25 ∧ verseTotal .Hebrew v4_196 = 1867 := ⟨rfl, rfl⟩

/-- Psalms 106:23 (Pym 51, 3559). -/
def v4_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Mem, .Shin, .He],
    [.Bet, .Het, .Yod, .Resh, .Vav],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Pe, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Het, .Mem, .Tav, .Vav],
    [.Mem, .He, .Shin, .Het, .Yod, .Tav]
  ]
theorem v4_197_pair : verseCount .Hebrew v4_197 = 51 ∧ verseTotal .Hebrew v4_197 = 3559 := ⟨rfl, rfl⟩

/-- Psalms 106:24 (Pym 27, 858). -/
def v4_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .Samekh, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Dalet, .He],
    [.Lamed, .Alef],
    [.He, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh, .Vav]
  ]
theorem v4_198_pair : verseCount .Hebrew v4_198 = 27 ∧ verseTotal .Hebrew v4_198 = 858 := ⟨rfl, rfl⟩

/-- Psalms 106:25 (Pym 27, 979). -/
def v4_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Gimel, .Nun, .Vav],
    [.Bet, .Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_199_pair : verseCount .Hebrew v4_199 = 27 ∧ verseTotal .Hebrew v4_199 = 979 := ⟨rfl, rfl⟩

/-- Psalms 106:26 (Pym 24, 1262). -/
def v4_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Yod, .Dalet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .He, .Pe, .Yod, .Lamed],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v4_200_pair : verseCount .Hebrew v4_200 = 24 ∧ verseTotal .Hebrew v4_200 = 1262 := ⟨rfl, rfl⟩

/-- Psalms 106:27 (Pym 28, 1927). -/
def v4_201 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .He, .Pe, .Yod, .Lamed],
    [.Zayin, .Resh, .Ayin, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Zayin, .Resh, .Vav, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v4_201_pair : verseCount .Hebrew v4_201 = 28 ∧ verseTotal .Hebrew v4_201 = 1927 := ⟨rfl, rfl⟩

/-- Psalms 106:28 (Pym 28, 1234). -/
def v4_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Mem, .Dalet, .Vav],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Zayin, .Bet, .Het, .Yod],
    [.Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v4_202_pair : verseCount .Hebrew v4_202 = 28 ∧ verseTotal .Hebrew v4_202 = 1234 := ⟨rfl, rfl⟩

/-- Psalms 106:29 (Pym 26, 1355). -/
def v4_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Ayin, .Yod, .Samekh, .Vav],
    [.Bet, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Tav, .Pe, .Resh, .TsadiFinal],
    [.Bet, .MemFinal],
    [.Mem, .Gimel, .Pe, .He]
  ]
theorem v4_203_pair : verseCount .Hebrew v4_203 = 26 ∧ verseTotal .Hebrew v4_203 = 1355 := ⟨rfl, rfl⟩

/-- Psalms 106:30 (Pym 25, 1393). -/
def v4_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Vav, .Yod, .Pe, .Lamed, .Lamed],
    [.Vav, .Tav, .Ayin, .Tsadi, .Resh],
    [.He, .Mem, .Gimel, .Pe, .He]
  ]
theorem v4_204_pair : verseCount .Hebrew v4_204 = 25 ∧ verseTotal .Hebrew v4_204 = 1393 := ⟨rfl, rfl⟩

/-- Psalms 106:31 (Pym 24, 1645). -/
def v4_205 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Shin, .Bet],
    [.Lamed, .Vav],
    [.Lamed, .Tsadi, .Dalet, .Qof, .He],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v4_205_pair : verseCount .Hebrew v4_205 = 24 ∧ verseTotal .Hebrew v4_205 = 1645 := ⟨rfl, rfl⟩

/-- Psalms 106:32 (Pym 30, 1690). -/
def v4_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tsadi, .Yod, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .He],
    [.Vav, .Yod, .Resh, .Ayin],
    [.Lamed, .Mem, .Shin, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh, .MemFinal]
  ]
theorem v4_206_pair : verseCount .Hebrew v4_206 = 30 ∧ verseTotal .Hebrew v4_206 = 1690 := ⟨rfl, rfl⟩

/-- Psalms 106:33 (Pym 23, 1728). -/
def v4_207 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het, .Vav],
    [.Vav, .Yod, .Bet, .Tet, .Alef],
    [.Bet, .Shin, .Pe, .Tav, .Yod, .Vav]
  ]
theorem v4_207_pair : verseCount .Hebrew v4_207 = 23 ∧ verseTotal .Hebrew v4_207 = 1728 := ⟨rfl, rfl⟩

/-- Psalms 106:34 (Pym 28, 1805). -/
def v4_208 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Shin, .Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal]
  ]
theorem v4_208_pair : verseCount .Hebrew v4_208 = 28 ∧ verseTotal .Hebrew v4_208 = 1805 := ⟨rfl, rfl⟩

/-- Psalms 106:35 (Pym 24, 1316). -/
def v4_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Ayin, .Resh, .Bet, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Mem, .Dalet, .Vav],
    [.Mem, .Ayin, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v4_209_pair : verseCount .Hebrew v4_209 = 24 ∧ verseTotal .Hebrew v4_209 = 1316 := ⟨rfl, rfl⟩

/-- Psalms 106:36 (Pym 27, 1304). -/
def v4_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Vav, .Qof, .Shin]
  ]
theorem v4_210_pair : verseCount .Hebrew v4_210 = 27 ∧ verseTotal .Hebrew v4_210 = 1304 := ⟨rfl, rfl⟩

/-- Psalms 106:37 (Pym 28, 1851). -/
def v4_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v4_211_pair : verseCount .Hebrew v4_211 = 28 ∧ verseTotal .Hebrew v4_211 = 1851 := ⟨rfl, rfl⟩

/-- Psalms 106:38 (Pym 56, 3148). -/
def v4_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .Kaf, .Vav],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Dalet, .MemFinal],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Bet, .Het, .Vav],
    [.Lamed, .Ayin, .Tsadi, .Bet, .Yod],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Tav, .Het, .Nun, .PeFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Dalet, .Mem, .Yod, .MemFinal]
  ]
theorem v4_212_pair : verseCount .Hebrew v4_212 = 56 ∧ verseTotal .Hebrew v4_212 = 3148 := ⟨rfl, rfl⟩

/-- Psalms 106:39 (Pym 26, 845). -/
def v4_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .Mem, .Alef, .Vav],
    [.Bet, .Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Zayin, .Nun, .Vav],
    [.Bet, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v4_213_pair : verseCount .Hebrew v4_213 = 26 ∧ verseTotal .Hebrew v4_213 = 845 := ⟨rfl, rfl⟩

/-- Psalms 106:40 (Pym 26, 1832). -/
def v4_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Tav, .Ayin, .Bet],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v4_214_pair : verseCount .Hebrew v4_214 = 26 ∧ verseTotal .Hebrew v4_214 = 1832 := ⟨rfl, rfl⟩

/-- Psalms 106:41 (Pym 27, 1426). -/
def v4_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Shin, .Lamed, .Vav],
    [.Bet, .He, .MemFinal],
    [.Shin, .Nun, .Alef, .Yod, .He, .MemFinal]
  ]
theorem v4_215_pair : verseCount .Hebrew v4_215 = 27 ∧ verseTotal .Hebrew v4_215 = 1426 := ⟨rfl, rfl⟩

/-- Psalms 106:42 (Pym 26, 1288). -/
def v4_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Het, .Tsadi, .Vav, .MemFinal],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Kaf, .Nun, .Ayin, .Vav],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet, .MemFinal]
  ]
theorem v4_216_pair : verseCount .Hebrew v4_216 = 26 ∧ verseTotal .Hebrew v4_216 = 1288 := ⟨rfl, rfl⟩

/-- Psalms 106:43 (Pym 37, 2192). -/
def v4_217 : VerseOf .Hebrew := [
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Vav, .Tav],
    [.Yod, .Tsadi, .Yod, .Lamed, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Yod, .Mem, .Resh, .Vav],
    [.Bet, .Ayin, .Tsadi, .Tav, .MemFinal],
    [.Vav, .Yod, .Mem, .Kaf, .Vav],
    [.Bet, .Ayin, .Vav, .Nun, .MemFinal]
  ]
theorem v4_217_pair : verseCount .Hebrew v4_217 = 37 ∧ verseTotal .Hebrew v4_217 = 2192 := ⟨rfl, rfl⟩

/-- Psalms 106:44 (Pym 21, 2093). -/
def v4_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Resh, .Nun, .Tav, .MemFinal]
  ]
theorem v4_218_pair : verseCount .Hebrew v4_218 = 21 ∧ verseTotal .Hebrew v4_218 = 2093 := ⟨rfl, rfl⟩

/-- Psalms 106:45 (Pym 25, 1350). -/
def v4_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Kaf, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Kaf, .Resh, .Bet],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v4_219_pair : verseCount .Hebrew v4_219 = 25 ∧ verseTotal .Hebrew v4_219 = 1350 := ⟨rfl, rfl⟩

/-- Psalms 106:46 (Pym 26, 1824). -/
def v4_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Shin, .Vav, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v4_220_pair : verseCount .Hebrew v4_220 = 26 ∧ verseTotal .Hebrew v4_220 = 1824 := ⟨rfl, rfl⟩

/-- Psalms 106:47 (Pym 54, 3824). -/
def v4_221 : VerseOf .Hebrew := [
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Qof, .Bet, .Tsadi, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Dalet, .Vav, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Lamed, .He, .Shin, .Tav, .Bet, .Het],
    [.Bet, .Tav, .He, .Lamed, .Tav, .KafFinal]
  ]
theorem v4_221_pair : verseCount .Hebrew v4_221 = 54 ∧ verseTotal .Hebrew v4_221 = 3824 := ⟨rfl, rfl⟩

/-- Psalms 106:48 (Pym 50, 1902). -/
def v4_222 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v4_222_pair : verseCount .Hebrew v4_222 = 50 ∧ verseTotal .Hebrew v4_222 = 1902 := ⟨rfl, rfl⟩

/-- Psalms 107:1 (Pym 24, 402). -/
def v4_223 : VerseOf .Hebrew := [
    [.He, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v4_223_pair : verseCount .Hebrew v4_223 = 24 ∧ verseTotal .Hebrew v4_223 = 402 := ⟨rfl, rfl⟩

/-- Psalms 107:2 (Pym 26, 1252). -/
def v4_224 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Gimel, .Alef, .Vav, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Alef, .Lamed, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Tsadi, .Resh]
  ]
theorem v4_224_pair : verseCount .Hebrew v4_224 = 26 ∧ verseTotal .Hebrew v4_224 = 1252 := ⟨rfl, rfl⟩

/-- Psalms 107:3 (Pym 31, 1990). -/
def v4_225 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Qof, .Bet, .Tsadi, .MemFinal],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Vav, .Mem, .Mem, .Ayin, .Resh, .Bet],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v4_225_pair : verseCount .Hebrew v4_225 = 31 ∧ verseTotal .Hebrew v4_225 = 1990 := ⟨rfl, rfl⟩

/-- Psalms 107:4 (Pym 31, 2162). -/
def v4_226 : VerseOf .Hebrew := [
    [.Tav, .Ayin, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Shin, .Yod, .Mem, .Vav, .NunFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Vav, .Shin, .Bet],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav]
  ]
theorem v4_226_pair : verseCount .Hebrew v4_226 = 31 ∧ verseTotal .Hebrew v4_226 = 2162 := ⟨rfl, rfl⟩

/-- Psalms 107:5 (Pym 24, 2022). -/
def v4_227 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .Bet, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Tsadi, .Mem, .Alef, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Tav, .Tav, .Ayin, .Tet, .PeFinal]
  ]
theorem v4_227_pair : verseCount .Hebrew v4_227 = 24 ∧ verseTotal .Hebrew v4_227 = 2022 := ⟨rfl, rfl⟩

/-- Psalms 107:6 (Pym 33, 1623). -/
def v4_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Vav, .Qof, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Tsadi, .Yod, .Lamed, .MemFinal]
  ]
theorem v4_228_pair : verseCount .Hebrew v4_228 = 33 ∧ verseTotal .Hebrew v4_228 = 1623 := ⟨rfl, rfl⟩

/-- Psalms 107:7 (Pym 28, 2170). -/
def v4_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Yod, .Shin, .Resh, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Vav, .Shin, .Bet]
  ]
theorem v4_229_pair : verseCount .Hebrew v4_229 = 28 ∧ verseTotal .Hebrew v4_229 = 2170 := ⟨rfl, rfl⟩

/-- Psalms 107:8 (Pym 29, 886). -/
def v4_230 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v4_230_pair : verseCount .Hebrew v4_230 = 29 ∧ verseTotal .Hebrew v4_230 = 886 := ⟨rfl, rfl⟩

/-- Psalms 107:9 (Pym 28, 2153). -/
def v4_231 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Shin, .Bet, .Yod, .Ayin],
    [.Nun, .Pe, .Shin],
    [.Shin, .Qof, .Qof, .He],
    [.Vav, .Nun, .Pe, .Shin],
    [.Resh, .Ayin, .Bet, .He],
    [.Mem, .Lamed, .Alef],
    [.Tet, .Vav, .Bet]
  ]
theorem v4_231_pair : verseCount .Hebrew v4_231 = 28 ∧ verseTotal .Hebrew v4_231 = 2153 := ⟨rfl, rfl⟩

/-- Psalms 107:10 (Pym 26, 1878). -/
def v4_232 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Alef, .Samekh, .Yod, .Resh, .Yod],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Bet, .Resh, .Zayin, .Lamed]
  ]
theorem v4_232_pair : verseCount .Hebrew v4_232 = 26 ∧ verseTotal .Hebrew v4_232 = 1878 := ⟨rfl, rfl⟩

/-- Psalms 107:11 (Pym 25, 1442). -/
def v4_233 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Mem, .Resh, .Vav],
    [.Alef, .Mem, .Resh, .Yod],
    [.Alef, .Lamed],
    [.Vav, .Ayin, .Tsadi, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Nun, .Alef, .Tsadi, .Vav]
  ]
theorem v4_233_pair : verseCount .Hebrew v4_233 = 25 ∧ verseTotal .Hebrew v4_233 = 1442 := ⟨rfl, rfl⟩

/-- Psalms 107:12 (Pym 23, 1070). -/
def v4_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Nun, .Ayin],
    [.Bet, .Ayin, .Mem, .Lamed],
    [.Lamed, .Bet, .MemFinal],
    [.Kaf, .Shin, .Lamed, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Zayin, .Resh]
  ]
theorem v4_234_pair : verseCount .Hebrew v4_234 = 23 ∧ verseTotal .Hebrew v4_234 = 1070 := ⟨rfl, rfl⟩

/-- Psalms 107:13 (Pym 33, 1790). -/
def v4_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Qof, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Shin, .Yod, .Ayin, .MemFinal]
  ]
theorem v4_235_pair : verseCount .Hebrew v4_235 = 33 ∧ verseTotal .Hebrew v4_235 = 1790 := ⟨rfl, rfl⟩

/-- Psalms 107:14 (Pym 30, 2430). -/
def v4_236 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Mem, .Het, .Shin, .KafFinal],
    [.Vav, .Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Mem, .Vav, .Samekh, .Resh, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Nun, .Tav, .Qof]
  ]
theorem v4_236_pair : verseCount .Hebrew v4_236 = 30 ∧ verseTotal .Hebrew v4_236 = 2430 := ⟨rfl, rfl⟩

/-- Psalms 107:15 (Pym 29, 886). -/
def v4_237 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v4_237_pair : verseCount .Hebrew v4_237 = 29 ∧ verseTotal .Hebrew v4_237 = 886 := ⟨rfl, rfl⟩

/-- Psalms 107:16 (Pym 27, 2682). -/
def v4_238 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Bet, .Resh],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Gimel, .Dalet, .Ayin]
  ]
theorem v4_238_pair : verseCount .Hebrew v4_238 = 27 ∧ verseTotal .Hebrew v4_238 = 2682 := ⟨rfl, rfl⟩

/-- Psalms 107:17 (Pym 27, 2004). -/
def v4_239 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod, .MemFinal],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Pe, .Shin, .Ayin, .MemFinal],
    [.Vav, .Mem, .Ayin, .Vav, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Tav, .Ayin, .Nun, .Vav]
  ]
theorem v4_239_pair : verseCount .Hebrew v4_239 = 27 ∧ verseTotal .Hebrew v4_239 = 2004 := ⟨rfl, rfl⟩

/-- Psalms 107:18 (Pym 28, 2648). -/
def v4_240 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed],
    [.Tav, .Tav, .Ayin, .Bet],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Ayin, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v4_240_pair : verseCount .Hebrew v4_240 = 28 ∧ verseTotal .Hebrew v4_240 = 2648 := ⟨rfl, rfl⟩

/-- Psalms 107:19 (Pym 33, 1790). -/
def v4_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Qof, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Shin, .Yod, .Ayin, .MemFinal]
  ]
theorem v4_241_pair : verseCount .Hebrew v4_241 = 33 ∧ verseTotal .Hebrew v4_241 = 1790 := ⟨rfl, rfl⟩

/-- Psalms 107:20 (Pym 27, 2196). -/
def v4_242 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Resh, .Pe, .Alef, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Tet],
    [.Mem, .Shin, .Het, .Yod, .Tav, .Vav, .Tav, .MemFinal]
  ]
theorem v4_242_pair : verseCount .Hebrew v4_242 = 27 ∧ verseTotal .Hebrew v4_242 = 2196 := ⟨rfl, rfl⟩

/-- Psalms 107:21 (Pym 29, 886). -/
def v4_243 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v4_243_pair : verseCount .Hebrew v4_243 = 29 ∧ verseTotal .Hebrew v4_243 = 886 := ⟨rfl, rfl⟩

/-- Psalms 107:22 (Pym 29, 1526). -/
def v4_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Zayin, .Bet, .Het, .Yod],
    [.Tav, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Mem, .Ayin, .Shin, .Yod, .Vav],
    [.Bet, .Resh, .Nun, .He]
  ]
theorem v4_244_pair : verseCount .Hebrew v4_244 = 29 ∧ verseTotal .Hebrew v4_244 = 1526 := ⟨rfl, rfl⟩

/-- Psalms 107:23 (Pym 30, 1574). -/
def v4_245 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.He, .Yod, .MemFinal],
    [.Bet, .Alef, .Nun, .Yod, .Vav, .Tav],
    [.Ayin, .Shin, .Yod],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v4_245_pair : verseCount .Hebrew v4_245 = 30 ∧ verseTotal .Hebrew v4_245 = 1574 := ⟨rfl, rfl⟩

/-- Psalms 107:24 (Pym 29, 1465). -/
def v4_246 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Resh, .Alef, .Vav],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav],
    [.Bet, .Mem, .Tsadi, .Vav, .Lamed, .He]
  ]
theorem v4_246_pair : verseCount .Hebrew v4_246 = 29 ∧ verseTotal .Hebrew v4_246 = 1465 := ⟨rfl, rfl⟩

/-- Psalms 107:25 (Pym 27, 1677). -/
def v4_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Resh, .Vav, .Het],
    [.Samekh, .Ayin, .Resh, .He],
    [.Vav, .Tav, .Resh, .Vav, .Mem, .MemFinal],
    [.Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v4_247_pair : verseCount .Hebrew v4_247 = 27 ∧ verseTotal .Hebrew v4_247 = 1677 := ⟨rfl, rfl⟩

/-- Psalms 107:26 (Pym 32, 3182). -/
def v4_248 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Tav, .He, .Vav, .Mem, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Bet, .Resh, .Ayin, .He],
    [.Tav, .Tav, .Mem, .Vav, .Gimel, .Gimel]
  ]
theorem v4_248_pair : verseCount .Hebrew v4_248 = 32 ∧ verseTotal .Hebrew v4_248 = 3182 := ⟨rfl, rfl⟩

/-- Psalms 107:27 (Pym 29, 2193). -/
def v4_249 : VerseOf .Hebrew := [
    [.Yod, .Het, .Vav, .Gimel, .Vav],
    [.Vav, .Yod, .Nun, .Vav, .Ayin, .Vav],
    [.Kaf, .Shin, .Kaf, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Kaf, .Mem, .Tav, .MemFinal],
    [.Tav, .Tav, .Bet, .Lamed, .Ayin]
  ]
theorem v4_249_pair : verseCount .Hebrew v4_249 = 29 ∧ verseTotal .Hebrew v4_249 = 2193 := ⟨rfl, rfl⟩

/-- Psalms 107:28 (Pym 34, 1600). -/
def v4_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Mem, .Mem, .Tsadi, .Vav, .Qof, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef, .MemFinal]
  ]
theorem v4_250_pair : verseCount .Hebrew v4_250 = 34 ∧ verseTotal .Hebrew v4_250 = 1600 := ⟨rfl, rfl⟩

/-- Psalms 107:29 (Pym 22, 1022). -/
def v4_251 : VerseOf .Hebrew := [
    [.Yod, .Qof, .MemFinal],
    [.Samekh, .Ayin, .Resh, .He],
    [.Lamed, .Dalet, .Mem, .Mem, .He],
    [.Vav, .Yod, .Het, .Shin, .Vav],
    [.Gimel, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v4_251_pair : verseCount .Hebrew v4_251 = 22 ∧ verseTotal .Hebrew v4_251 = 1022 := ⟨rfl, rfl⟩

/-- Psalms 107:30 (Pym 28, 1640). -/
def v4_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Tav, .Qof, .Vav],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .Zayin],
    [.Het, .Pe, .Tsadi, .MemFinal]
  ]
theorem v4_252_pair : verseCount .Hebrew v4_252 = 28 ∧ verseTotal .Hebrew v4_252 = 1640 := ⟨rfl, rfl⟩

/-- Psalms 107:31 (Pym 29, 886). -/
def v4_253 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v4_253_pair : verseCount .Hebrew v4_253 = 29 ∧ verseTotal .Hebrew v4_253 = 886 := ⟨rfl, rfl⟩

/-- Psalms 107:32 (Pym 32, 1215). -/
def v4_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Mem, .Mem, .Vav, .He, .Vav],
    [.Bet, .Qof, .He, .Lamed],
    [.Ayin, .MemFinal],
    [.Vav, .Bet, .Mem, .Vav, .Shin, .Bet],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Lamed, .Lamed, .Vav, .He, .Vav]
  ]
theorem v4_254_pair : verseCount .Hebrew v4_254 = 32 ∧ verseTotal .Hebrew v4_254 = 1215 := ⟨rfl, rfl⟩

/-- Psalms 107:33 (Pym 27, 1741). -/
def v4_255 : VerseOf .Hebrew := [
    [.Yod, .Shin, .MemFinal],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Lamed, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Mem, .Tsadi, .Alef, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Mem, .Alef, .Vav, .NunFinal]
  ]
theorem v4_255_pair : verseCount .Hebrew v4_255 = 27 ∧ verseTotal .Hebrew v4_255 = 1741 := ⟨rfl, rfl⟩

/-- Psalms 107:34 (Pym 21, 1733). -/
def v4_256 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Resh, .Yod],
    [.Lamed, .Mem, .Lamed, .Het, .He],
    [.Mem, .Resh, .Ayin, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .He]
  ]
theorem v4_256_pair : verseCount .Hebrew v4_256 = 21 ∧ verseTotal .Hebrew v4_256 = 1733 := ⟨rfl, rfl⟩

/-- Psalms 107:35 (Pym 29, 1423). -/
def v4_257 : VerseOf .Hebrew := [
    [.Yod, .Shin, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Gimel, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Yod, .He],
    [.Lamed, .Mem, .Tsadi, .Alef, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v4_257_pair : verseCount .Hebrew v4_257 = 29 ∧ verseTotal .Hebrew v4_257 = 1423 := ⟨rfl, rfl⟩

/-- Psalms 107:36 (Pym 26, 1762). -/
def v4_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Resh, .Ayin, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav, .Nun, .Nun, .Vav],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Vav, .Shin, .Bet]
  ]
theorem v4_258_pair : verseCount .Hebrew v4_258 = 26 ∧ verseTotal .Hebrew v4_258 = 1762 := ⟨rfl, rfl⟩

/-- Psalms 107:37 (Pym 33, 2516). -/
def v4_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Resh, .Ayin, .Vav],
    [.Shin, .Dalet, .Vav, .Tav],
    [.Vav, .Yod, .Tet, .Ayin, .Vav],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Pe, .Resh, .Yod],
    [.Tav, .Bet, .Vav, .Alef, .He]
  ]
theorem v4_259_pair : verseCount .Hebrew v4_259 = 33 ∧ verseTotal .Hebrew v4_259 = 2516 := ⟨rfl, rfl⟩

/-- Psalms 107:38 (Pym 27, 1210). -/
def v4_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Bet, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Bet, .He, .Mem, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Ayin, .Yod, .Tet]
  ]
theorem v4_260_pair : verseCount .Hebrew v4_260 = 27 ∧ verseTotal .Hebrew v4_260 = 1210 := ⟨rfl, rfl⟩

/-- Psalms 107:39 (Pym 23, 1221). -/
def v4_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Ayin, .Tet, .Vav],
    [.Vav, .Yod, .Shin, .Het, .Vav],
    [.Mem, .Ayin, .Tsadi, .Resh],
    [.Resh, .Ayin, .He],
    [.Vav, .Yod, .Gimel, .Vav, .NunFinal]
  ]
theorem v4_261_pair : verseCount .Hebrew v4_261 = 23 ∧ verseTotal .Hebrew v4_261 = 1221 := ⟨rfl, rfl⟩

/-- Psalms 107:40 (Pym 28, 1825). -/
def v4_262 : VerseOf .Hebrew := [
    [.Shin, .Pe, .KafFinal],
    [.Bet, .Vav, .Zayin],
    [.Ayin, .Lamed],
    [.Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Ayin, .MemFinal],
    [.Bet, .Tav, .He, .Vav],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .KafFinal]
  ]
theorem v4_262_pair : verseCount .Hebrew v4_262 = 28 ∧ verseTotal .Hebrew v4_262 = 1825 := ⟨rfl, rfl⟩

/-- Psalms 107:41 (Pym 29, 1917). -/
def v4_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Gimel, .Bet],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav]
  ]
theorem v4_263_pair : verseCount .Hebrew v4_263 = 29 ∧ verseTotal .Hebrew v4_263 = 1917 := ⟨rfl, rfl⟩

/-- Psalms 107:42 (Pym 29, 1684). -/
def v4_264 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Vav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Vav, .Lamed, .He],
    [.Qof, .Pe, .Tsadi, .He],
    [.Pe, .Yod, .He]
  ]
theorem v4_264_pair : verseCount .Hebrew v4_264 = 29 ∧ verseTotal .Hebrew v4_264 = 1684 := ⟨rfl, rfl⟩

/-- Psalms 107:43 (Pym 29, 1348). -/
def v4_265 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Resh],
    [.Alef, .Lamed, .He],
    [.Vav, .Yod, .Tav, .Bet, .Vav, .Nun, .Nun, .Vav],
    [.Het, .Samekh, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_265_pair : verseCount .Hebrew v4_265 = 29 ∧ verseTotal .Hebrew v4_265 = 1348 := ⟨rfl, rfl⟩

/-- Psalms 108:1 (Pym 12, 847). -/
def v4_266 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v4_266_pair : verseCount .Hebrew v4_266 = 12 ∧ verseTotal .Hebrew v4_266 = 847 := ⟨rfl, rfl⟩

/-- Psalms 108:2 (Pym 30, 1152). -/
def v4_267 : VerseOf .Hebrew := [
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Vav, .Alef, .Zayin, .Mem, .Resh, .He],
    [.Alef, .PeFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod]
  ]
theorem v4_267_pair : verseCount .Hebrew v4_267 = 30 ∧ verseTotal .Hebrew v4_267 = 1152 := ⟨rfl, rfl⟩

/-- Psalms 108:3 (Pym 21, 1444). -/
def v4_268 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .He],
    [.He, .Nun, .Bet, .Lamed],
    [.Vav, .Kaf, .Nun, .Vav, .Resh],
    [.Alef, .Ayin, .Yod, .Resh, .He],
    [.Shin, .Het, .Resh]
  ]
theorem v4_268_pair : verseCount .Hebrew v4_268 = 21 ∧ verseTotal .Hebrew v4_268 = 1444 := ⟨rfl, rfl⟩

/-- Psalms 108:4 (Pym 25, 616). -/
def v4_269 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Zayin, .Mem, .Resh, .KafFinal],
    [.Bet, .Lamed],
    [.Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v4_269_pair : verseCount .Hebrew v4_269 = 25 ∧ verseTotal .Hebrew v4_269 = 616 := ⟨rfl, rfl⟩

/-- Psalms 108:5 (Pym 29, 1694). -/
def v4_270 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v4_270_pair : verseCount .Hebrew v4_270 = 29 ∧ verseTotal .Hebrew v4_270 = 1694 := ⟨rfl, rfl⟩

/-- Psalms 108:6 (Pym 29, 1331). -/
def v4_271 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Mem, .He],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal]
  ]
theorem v4_271_pair : verseCount .Hebrew v4_271 = 29 ∧ verseTotal .Hebrew v4_271 = 1331 := ⟨rfl, rfl⟩

/-- Psalms 108:7 (Pym 32, 1154). -/
def v4_272 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Het, .Lamed, .Tsadi, .Vav, .NunFinal],
    [.Yod, .Dalet, .Yod, .Dalet, .Yod, .KafFinal],
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Vav, .Ayin, .Nun, .Nun, .Yod]
  ]
theorem v4_272_pair : verseCount .Hebrew v4_272 = 32 ∧ verseTotal .Hebrew v4_272 = 1154 := ⟨rfl, rfl⟩

/-- Psalms 108:8 (Pym 38, 2072). -/
def v4_273 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Qof, .Dalet, .Shin, .Vav],
    [.Alef, .Ayin, .Lamed, .Zayin, .He],
    [.Alef, .Het, .Lamed, .Qof, .He],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Mem, .Qof],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Alef, .Mem, .Dalet, .Dalet]
  ]
theorem v4_273_pair : verseCount .Hebrew v4_273 = 38 ∧ verseTotal .Hebrew v4_273 = 2072 := ⟨rfl, rfl⟩

/-- Psalms 108:9 (Pym 36, 1841). -/
def v4_274 : VerseOf .Hebrew := [
    [.Lamed, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Resh, .Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Het, .Qof, .Qof, .Yod]
  ]
theorem v4_274_pair : verseCount .Hebrew v4_274 = 36 ∧ verseTotal .Hebrew v4_274 = 1841 := ⟨rfl, rfl⟩

/-- Psalms 108:10 (Pym 39, 2966). -/
def v4_275 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Alef, .Bet],
    [.Samekh, .Yod, .Resh],
    [.Resh, .Het, .Tsadi, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Alef, .Shin, .Lamed, .Yod, .KafFinal],
    [.Nun, .Ayin, .Lamed, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Pe, .Lamed, .Shin, .Tav],
    [.Alef, .Tav, .Resh, .Vav, .Ayin, .Ayin]
  ]
theorem v4_275_pair : verseCount .Hebrew v4_275 = 39 ∧ verseTotal .Hebrew v4_275 = 2966 := ⟨rfl, rfl⟩

/-- Psalms 108:11 (Pym 26, 1057). -/
def v4_276 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Bet, .Lamed, .Nun, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Mem, .Yod],
    [.Nun, .Het, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v4_276_pair : verseCount .Hebrew v4_276 = 26 ∧ verseTotal .Hebrew v4_276 = 1057 := ⟨rfl, rfl⟩

/-- Psalms 108:12 (Pym 33, 1818). -/
def v4_277 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Nun, .Het, .Tav, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Bet, .Alef, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v4_277_pair : verseCount .Hebrew v4_277 = 33 ∧ verseTotal .Hebrew v4_277 = 1818 := ⟨rfl, rfl⟩

/-- Psalms 108:13 (Pym 25, 2639). -/
def v4_278 : VerseOf .Hebrew := [
    [.He, .Bet, .He],
    [.Lamed, .Nun, .Vav],
    [.Ayin, .Zayin, .Resh, .Tav],
    [.Mem, .Tsadi, .Resh],
    [.Vav, .Shin, .Vav, .Alef],
    [.Tav, .Shin, .Vav, .Ayin, .Tav],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v4_278_pair : verseCount .Hebrew v4_278 = 25 ∧ verseTotal .Hebrew v4_278 = 2639 := ⟨rfl, rfl⟩

/-- Psalms 108:14 (Pym 26, 1013). -/
def v4_279 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Ayin, .Shin, .He],
    [.Het, .Yod, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Bet, .Vav, .Samekh],
    [.Tsadi, .Resh, .Yod, .Nun, .Vav]
  ]
theorem v4_279_pair : verseCount .Hebrew v4_279 = 26 ∧ verseTotal .Hebrew v4_279 = 1013 := ⟨rfl, rfl⟩

/-- Psalms 109:1 (Pym 29, 2385). -/
def v4_280 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Alef, .Lamed, .He, .Yod],
    [.Tav, .He, .Lamed, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Het, .Resh, .Shin]
  ]
theorem v4_280_pair : verseCount .Hebrew v4_280 = 29 ∧ verseTotal .Hebrew v4_280 = 2385 := ⟨rfl, rfl⟩

/-- Psalms 109:2 (Pym 35, 3284). -/
def v4_281 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Pe, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Pe, .Yod],
    [.Mem, .Resh, .Mem, .He],
    [.Ayin, .Lamed, .Yod],
    [.Pe, .Tav, .Het, .Vav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Yod],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Shin, .Qof, .Resh]
  ]
theorem v4_281_pair : verseCount .Hebrew v4_281 = 35 ∧ verseTotal .Hebrew v4_281 = 3284 := ⟨rfl, rfl⟩

/-- Psalms 109:3 (Pym 26, 966). -/
def v4_282 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Nun, .Alef, .He],
    [.Samekh, .Bet, .Bet, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav, .Nun, .Yod],
    [.Het, .Nun, .MemFinal]
  ]
theorem v4_282_pair : verseCount .Hebrew v4_282 = 26 ∧ verseTotal .Hebrew v4_282 = 966 := ⟨rfl, rfl⟩

/-- Psalms 109:4 (Pym 23, 2243). -/
def v4_283 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Yod, .Shin, .Tet, .Nun, .Vav, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Tav, .Pe, .Lamed, .He]
  ]
theorem v4_283_pair : verseCount .Hebrew v4_283 = 23 ∧ verseTotal .Hebrew v4_283 = 2243 := ⟨rfl, rfl⟩

/-- Psalms 109:5 (Pym 32, 3175). -/
def v4_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Ayin, .He],
    [.Tav, .Het, .Tav],
    [.Tet, .Vav, .Bet, .He],
    [.Vav, .Shin, .Nun, .Alef, .He],
    [.Tav, .Het, .Tav],
    [.Alef, .He, .Bet, .Tav, .Yod]
  ]
theorem v4_284_pair : verseCount .Hebrew v4_284 = 32 ∧ verseTotal .Hebrew v4_284 = 3175 := ⟨rfl, rfl⟩

/-- Psalms 109:6 (Pym 26, 1580). -/
def v4_285 : VerseOf .Hebrew := [
    [.He, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Shin, .Tet, .NunFinal],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v4_285_pair : verseCount .Hebrew v4_285 = 26 ∧ verseTotal .Hebrew v4_285 = 1580 := ⟨rfl, rfl⟩

/-- Psalms 109:7 (Pym 27, 2468). -/
def v4_286 : VerseOf .Hebrew := [
    [.Bet, .He, .Shin, .Pe, .Tet, .Vav],
    [.Yod, .Tsadi, .Alef],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Tav, .Pe, .Lamed, .Tav, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Het, .Tet, .Alef, .He]
  ]
theorem v4_286_pair : verseCount .Hebrew v4_286 = 27 ∧ verseTotal .Hebrew v4_286 = 2468 := ⟨rfl, rfl⟩

/-- Psalms 109:8 (Pym 24, 1183). -/
def v4_287 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod, .Vav],
    [.Yod, .Mem, .Yod, .Vav],
    [.Mem, .Ayin, .Tet, .Yod, .MemFinal],
    [.Pe, .Qof, .Dalet, .Tav, .Vav],
    [.Yod, .Qof, .Het],
    [.Alef, .Het, .Resh]
  ]
theorem v4_287_pair : verseCount .Hebrew v4_287 = 24 ∧ verseTotal .Hebrew v4_287 = 1183 := ⟨rfl, rfl⟩

/-- Psalms 109:9 (Pym 24, 1444). -/
def v4_288 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Yod, .Tav, .Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Alef, .Lamed, .Mem, .Nun, .He]
  ]
theorem v4_288_pair : verseCount .Hebrew v4_288 = 24 ∧ verseTotal .Hebrew v4_288 = 1444 := ⟨rfl, rfl⟩

/-- Psalms 109:10 (Pym 32, 1912). -/
def v4_289 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Vav, .Ayin],
    [.Yod, .Nun, .Vav, .Ayin, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Shin, .Alef, .Lamed, .Vav],
    [.Vav, .Dalet, .Resh, .Shin, .Vav],
    [.Mem, .Het, .Resh, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v4_289_pair : verseCount .Hebrew v4_289 = 32 ∧ verseTotal .Hebrew v4_289 = 1912 := ⟨rfl, rfl⟩

/-- Psalms 109:11 (Pym 30, 1825). -/
def v4_290 : VerseOf .Hebrew := [
    [.Yod, .Nun, .Qof, .Shin],
    [.Nun, .Vav, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Zayin, .Vav],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Yod, .Gimel, .Yod, .Ayin, .Vav]
  ]
theorem v4_290_pair : verseCount .Hebrew v4_290 = 30 ∧ verseTotal .Hebrew v4_290 = 1825 := ⟨rfl, rfl⟩

/-- Psalms 109:12 (Pym 30, 1202). -/
def v4_291 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Mem, .Shin, .KafFinal],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Yod, .He, .Yod],
    [.Het, .Vav, .Nun, .NunFinal],
    [.Lamed, .Yod, .Tav, .Vav, .Mem, .Yod, .Vav]
  ]
theorem v4_291_pair : verseCount .Hebrew v4_291 = 30 ∧ verseTotal .Hebrew v4_291 = 1202 := ⟨rfl, rfl⟩

/-- Psalms 109:13 (Pym 28, 2174). -/
def v4_292 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Tav, .Vav],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Bet, .Dalet, .Vav, .Resh],
    [.Alef, .Het, .Resh],
    [.Yod, .Mem, .Het],
    [.Shin, .Mem, .MemFinal]
  ]
theorem v4_292_pair : verseCount .Hebrew v4_292 = 28 ∧ verseTotal .Hebrew v4_292 = 2174 := ⟨rfl, rfl⟩

/-- Psalms 109:14 (Pym 31, 1789). -/
def v4_293 : VerseOf .Hebrew := [
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Het]
  ]
theorem v4_293_pair : verseCount .Hebrew v4_293 = 31 ∧ verseTotal .Hebrew v4_293 = 1789 := ⟨rfl, rfl⟩

/-- Psalms 109:15 (Pym 28, 1802). -/
def v4_294 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod, .Vav],
    [.Nun, .Gimel, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Zayin, .Kaf, .Resh, .MemFinal]
  ]
theorem v4_294_pair : verseCount .Hebrew v4_294 = 28 ∧ verseTotal .Hebrew v4_294 = 1802 := ⟨rfl, rfl⟩

/-- Psalms 109:16 (Pym 48, 3545). -/
def v4_295 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Vav, .Nun, .Kaf, .Alef, .He],
    [.Lamed, .Bet, .Bet],
    [.Lamed, .Mem, .Vav, .Tav, .Tav]
  ]
theorem v4_295_pair : verseCount .Hebrew v4_295 = 48 ∧ verseTotal .Hebrew v4_295 = 3545 := ⟨rfl, rfl⟩

/-- Psalms 109:17 (Pym 36, 1909). -/
def v4_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .He, .Bet],
    [.Qof, .Lamed, .Lamed, .He],
    [.Vav, .Tav, .Bet, .Vav, .Alef, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Bet, .Resh, .Kaf, .He],
    [.Vav, .Tav, .Resh, .Het, .Qof],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v4_296_pair : verseCount .Hebrew v4_296 = 36 ∧ verseTotal .Hebrew v4_296 = 1909 := ⟨rfl, rfl⟩

/-- Psalms 109:18 (Pym 39, 2452). -/
def v4_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Qof, .Lamed, .Lamed, .He],
    [.Kaf, .Mem, .Dalet, .Vav],
    [.Vav, .Tav, .Bet, .Alef],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Kaf, .Shin, .Mem, .NunFinal],
    [.Bet, .Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v4_297_pair : verseCount .Hebrew v4_297 = 39 ∧ verseTotal .Hebrew v4_297 = 2452 := ⟨rfl, rfl⟩

/-- Psalms 109:19 (Pym 27, 1345). -/
def v4_298 : VerseOf .Hebrew := [
    [.Tav, .He, .Yod],
    [.Lamed, .Vav],
    [.Kaf, .Bet, .Gimel, .Dalet],
    [.Yod, .Ayin, .Tet, .He],
    [.Vav, .Lamed, .Mem, .Zayin, .Het],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Het, .Gimel, .Resh, .He]
  ]
theorem v4_298_pair : verseCount .Hebrew v4_298 = 27 ∧ verseTotal .Hebrew v4_298 = 1345 := ⟨rfl, rfl⟩

/-- Psalms 109:20 (Pym 33, 2901). -/
def v4_299 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Shin, .Tet, .Nun, .Yod],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Resh, .Ayin],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v4_299_pair : verseCount .Hebrew v4_299 = 33 ∧ verseTotal .Hebrew v4_299 = 2901 := ⟨rfl, rfl⟩

/-- Psalms 109:21 (Pym 40, 2173). -/
def v4_300 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod]
  ]
theorem v4_300_pair : verseCount .Hebrew v4_300 = 40 ∧ verseTotal .Hebrew v4_300 = 2173 := ⟨rfl, rfl⟩

/-- Psalms 109:22 (Pym 27, 746). -/
def v4_301 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Het, .Lamed, .Lamed],
    [.Bet, .Qof, .Resh, .Bet, .Yod]
  ]
theorem v4_301_pair : verseCount .Hebrew v4_301 = 27 ∧ verseTotal .Hebrew v4_301 = 746 := ⟨rfl, rfl⟩

/-- Psalms 109:23 (Pym 26, 2154). -/
def v4_302 : VerseOf .Hebrew := [
    [.Kaf, .Tsadi, .Lamed],
    [.Kaf, .Nun, .Tet, .Vav, .Tav, .Vav],
    [.Nun, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Nun, .Nun, .Ayin, .Resh, .Tav, .Yod],
    [.Kaf, .Alef, .Resh, .Bet, .He]
  ]
theorem v4_302_pair : verseCount .Hebrew v4_302 = 26 ∧ verseTotal .Hebrew v4_302 = 2154 := ⟨rfl, rfl⟩

/-- Psalms 109:24 (Pym 24, 2040). -/
def v4_303 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Yod],
    [.Kaf, .Shin, .Lamed, .Vav],
    [.Mem, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Bet, .Shin, .Resh, .Yod],
    [.Kaf, .Het, .Shin],
    [.Mem, .Shin, .Mem, .NunFinal]
  ]
theorem v4_303_pair : verseCount .Hebrew v4_303 = 24 ∧ verseTotal .Hebrew v4_303 = 2040 := ⟨rfl, rfl⟩

/-- Psalms 109:25 (Pym 32, 1884). -/
def v4_304 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Het, .Resh, .Pe, .He],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Resh, .Alef, .Vav, .Nun, .Yod],
    [.Yod, .Nun, .Yod, .Ayin, .Vav, .NunFinal],
    [.Resh, .Alef, .Shin, .MemFinal]
  ]
theorem v4_304_pair : verseCount .Hebrew v4_304 = 32 ∧ verseTotal .Hebrew v4_304 = 1884 := ⟨rfl, rfl⟩

/-- Psalms 109:26 (Pym 25, 972). -/
def v4_305 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Resh, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Kaf, .Het, .Samekh, .Dalet, .KafFinal]
  ]
theorem v4_305_pair : verseCount .Hebrew v4_305 = 25 ∧ verseTotal .Hebrew v4_305 = 972 := ⟨rfl, rfl⟩

/-- Psalms 109:27 (Pym 25, 1785). -/
def v4_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .KafFinal],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .Yod, .Tav, .He]
  ]
theorem v4_306_pair : verseCount .Hebrew v4_306 = 25 ∧ verseTotal .Hebrew v4_306 = 1785 := ⟨rfl, rfl⟩

/-- Psalms 109:28 (Pym 33, 2190). -/
def v4_307 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Lamed, .Lamed, .Vav],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Bet, .Resh, .KafFinal],
    [.Qof, .Mem, .Vav],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Shin, .Mem, .Het]
  ]
theorem v4_307_pair : verseCount .Hebrew v4_307 = 33 ∧ verseTotal .Hebrew v4_307 = 2190 := ⟨rfl, rfl⟩

/-- Psalms 109:29 (Pym 28, 1831). -/
def v4_308 : VerseOf .Hebrew := [
    [.Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Shin, .Vav, .Tet, .Nun, .Yod],
    [.Kaf, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Ayin, .Tet, .Vav],
    [.Kaf, .Mem, .Ayin, .Yod, .Lamed],
    [.Bet, .Shin, .Tav, .MemFinal]
  ]
theorem v4_308_pair : verseCount .Hebrew v4_308 = 28 ∧ verseTotal .Hebrew v4_308 = 1831 := ⟨rfl, rfl⟩

/-- Psalms 109:30 (Pym 29, 987). -/
def v4_309 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Pe, .Yod],
    [.Vav, .Bet, .Tav, .Vav, .KafFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .He, .Lamed, .Lamed, .Nun, .Vav]
  ]
theorem v4_309_pair : verseCount .Hebrew v4_309 = 29 ∧ verseTotal .Hebrew v4_309 = 987 := ⟨rfl, rfl⟩

/-- Psalms 109:31 (Pym 31, 1659). -/
def v4_310 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Yod, .Mem, .Yod, .NunFinal],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v4_310_pair : verseCount .Hebrew v4_310 = 31 ∧ verseTotal .Hebrew v4_310 = 1659 := ⟨rfl, rfl⟩

/-- Psalms 110:1 (Pym 49, 2171). -/
def v4_311 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Bet],
    [.Lamed, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Yod, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.He, .Dalet, .MemFinal],
    [.Lamed, .Resh, .Gimel, .Lamed, .Yod, .KafFinal]
  ]
theorem v4_311_pair : verseCount .Hebrew v4_311 = 49 ∧ verseTotal .Hebrew v4_311 = 2171 := ⟨rfl, rfl⟩

/-- Psalms 110:2 (Pym 31, 1277). -/
def v4_312 : VerseOf .Hebrew := [
    [.Mem, .Tet, .He],
    [.Ayin, .Zayin, .KafFinal],
    [.Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Resh, .Dalet, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal]
  ]
theorem v4_312_pair : verseCount .Hebrew v4_312 = 31 ∧ verseTotal .Hebrew v4_312 = 1277 := ⟨rfl, rfl⟩

/-- Psalms 110:3 (Pym 41, 2736). -/
def v4_313 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .KafFinal],
    [.Nun, .Dalet, .Bet, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Het, .Yod, .Lamed, .KafFinal],
    [.Bet, .He, .Dalet, .Resh, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Mem, .Resh, .Het, .MemFinal],
    [.Mem, .Shin, .Het, .Resh],
    [.Lamed, .KafFinal],
    [.Tet, .Lamed],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod, .KafFinal]
  ]
theorem v4_313_pair : verseCount .Hebrew v4_313 = 41 ∧ verseTotal .Hebrew v4_313 = 2736 := ⟨rfl, rfl⟩

/-- Psalms 110:4 (Pym 40, 2260). -/
def v4_314 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Nun, .Het, .MemFinal],
    [.Alef, .Tav, .He],
    [.Kaf, .He, .NunFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Tsadi, .Dalet, .Qof]
  ]
theorem v4_314_pair : verseCount .Hebrew v4_314 = 40 ∧ verseTotal .Hebrew v4_314 = 2260 := ⟨rfl, rfl⟩

/-- Psalms 110:5 (Pym 26, 718). -/
def v4_315 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Mem, .Het, .TsadiFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Pe, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal]
  ]
theorem v4_315_pair : verseCount .Hebrew v4_315 = 26 ∧ verseTotal .Hebrew v4_315 = 718 := ⟨rfl, rfl⟩

/-- Psalms 110:6 (Pym 31, 1868). -/
def v4_316 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef],
    [.Gimel, .Vav, .Yod, .Vav, .Tav],
    [.Mem, .Het, .TsadiFinal],
    [.Resh, .Alef, .Shin],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Bet, .He]
  ]
theorem v4_316_pair : verseCount .Hebrew v4_316 = 31 ∧ verseTotal .Hebrew v4_316 = 1868 := ⟨rfl, rfl⟩

/-- Psalms 110:7 (Pym 23, 2000). -/
def v4_317 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Het, .Lamed],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Yod, .Shin, .Tav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Resh, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin]
  ]
theorem v4_317_pair : verseCount .Hebrew v4_317 = 23 ∧ verseTotal .Hebrew v4_317 = 2000 := ⟨rfl, rfl⟩

/-- Psalms 111:1 (Pym 33, 931). -/
def v4_318 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.Alef, .Vav, .Dalet, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet],
    [.Bet, .Samekh, .Vav, .Dalet],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet, .He]
  ]
theorem v4_318_pair : verseCount .Hebrew v4_318 = 33 ∧ verseTotal .Hebrew v4_318 = 931 := ⟨rfl, rfl⟩

/-- Psalms 111:2 (Pym 28, 1406). -/
def v4_319 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .Yod, .He, .MemFinal]
  ]
theorem v4_319_pair : verseCount .Hebrew v4_319 = 28 ∧ verseTotal .Hebrew v4_319 = 1406 := ⟨rfl, rfl⟩

/-- Psalms 111:3 (Pym 24, 1640). -/
def v4_320 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet],
    [.Vav, .He, .Dalet, .Resh],
    [.Pe, .Ayin, .Lamed, .Vav],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Ayin, .Mem, .Dalet, .Tav],
    [.Lamed, .Ayin, .Dalet]
  ]
theorem v4_320_pair : verseCount .Hebrew v4_320 = 24 ∧ verseTotal .Hebrew v4_320 = 1640 := ⟨rfl, rfl⟩

/-- Psalms 111:4 (Pym 27, 1609). -/
def v4_321 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Nun, .Pe, .Lamed, .Alef, .Tav, .Yod, .Vav],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Het, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_321_pair : verseCount .Hebrew v4_321 = 27 ∧ verseTotal .Hebrew v4_321 = 1609 := ⟨rfl, rfl⟩

/-- Psalms 111:5 (Pym 26, 2077). -/
def v4_322 : VerseOf .Hebrew := [
    [.Tet, .Resh, .PeFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod, .Resh, .Alef, .Yod, .Vav],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav, .Vav]
  ]
theorem v4_322_pair : verseCount .Hebrew v4_322 = 26 ∧ verseTotal .Hebrew v4_322 = 2077 := ⟨rfl, rfl⟩

/-- Psalms 111:6 (Pym 29, 2074). -/
def v4_323 : VerseOf .Hebrew := [
    [.Kaf, .Het],
    [.Mem, .Ayin, .Shin, .Yod, .Vav],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Het, .Lamed, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v4_323_pair : verseCount .Hebrew v4_323 = 29 ∧ verseTotal .Hebrew v4_323 = 2074 := ⟨rfl, rfl⟩

/-- Psalms 111:7 (Pym 30, 1773). -/
def v4_324 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Shin, .Yod],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Alef, .Mem, .Tav],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Nun, .Alef, .Mem, .Nun, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .Vav]
  ]
theorem v4_324_pair : verseCount .Hebrew v4_324 = 30 ∧ verseTotal .Hebrew v4_324 = 1773 := ⟨rfl, rfl⟩

/-- Psalms 111:8 (Pym 27, 1841). -/
def v4_325 : VerseOf .Hebrew := [
    [.Samekh, .Mem, .Vav, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Dalet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Shin, .Vav, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .Tav],
    [.Vav, .Yod, .Shin, .Resh]
  ]
theorem v4_325_pair : verseCount .Hebrew v4_325 = 27 ∧ verseTotal .Hebrew v4_325 = 1841 := ⟨rfl, rfl⟩

/-- Psalms 111:9 (Pym 36, 2888). -/
def v4_326 : VerseOf .Hebrew := [
    [.Pe, .Dalet, .Vav, .Tav],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.Tsadi, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Vav, .Nun, .Vav, .Resh, .Alef],
    [.Shin, .Mem, .Vav]
  ]
theorem v4_326_pair : verseCount .Hebrew v4_326 = 36 ∧ verseTotal .Hebrew v4_326 = 2888 := ⟨rfl, rfl⟩

/-- Psalms 111:10 (Pym 43, 3952). -/
def v4_327 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Kaf, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Tav, .He, .Lamed, .Tav, .Vav],
    [.Ayin, .Mem, .Dalet, .Tav],
    [.Lamed, .Ayin, .Dalet]
  ]
theorem v4_327_pair : verseCount .Hebrew v4_327 = 43 ∧ verseTotal .Hebrew v4_327 = 3952 := ⟨rfl, rfl⟩

/-- Psalms 112:1 (Pym 35, 2323). -/
def v4_328 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Yod, .Shin],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Het, .Pe, .TsadiFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v4_328_pair : verseCount .Hebrew v4_328 = 35 ∧ verseTotal .Hebrew v4_328 = 2323 := ⟨rfl, rfl⟩

/-- Psalms 112:2 (Pym 28, 1819). -/
def v4_329 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Yod, .He],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Dalet, .Vav, .Resh],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Bet, .Resh, .KafFinal]
  ]
theorem v4_329_pair : verseCount .Hebrew v4_329 = 28 ∧ verseTotal .Hebrew v4_329 = 1819 := ⟨rfl, rfl⟩

/-- Psalms 112:3 (Pym 25, 2281). -/
def v4_330 : VerseOf .Hebrew := [
    [.He, .Vav, .NunFinal],
    [.Vav, .Ayin, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Ayin, .Mem, .Dalet, .Tav],
    [.Lamed, .Ayin, .Dalet]
  ]
theorem v4_330_pair : verseCount .Hebrew v4_330 = 25 ∧ verseTotal .Hebrew v4_330 = 2281 := ⟨rfl, rfl⟩

/-- Psalms 112:4 (Pym 30, 1926). -/
def v4_331 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Het],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Alef, .Vav, .Resh],
    [.Lamed, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Het, .Vav, .MemFinal],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v4_331_pair : verseCount .Hebrew v4_331 = 30 ∧ verseTotal .Hebrew v4_331 = 1926 := ⟨rfl, rfl⟩

/-- Psalms 112:5 (Pym 30, 1292). -/
def v4_332 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Alef, .Yod, .Shin],
    [.Het, .Vav, .Nun, .NunFinal],
    [.Vav, .Mem, .Lamed, .Vav, .He],
    [.Yod, .Kaf, .Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Bet, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v4_332_pair : verseCount .Hebrew v4_332 = 30 ∧ verseTotal .Hebrew v4_332 = 1292 := ⟨rfl, rfl⟩

/-- Psalms 112:6 (Pym 29, 939). -/
def v4_333 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tet],
    [.Lamed, .Zayin, .Kaf, .Resh],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v4_333_pair : verseCount .Hebrew v4_333 = 29 ∧ verseTotal .Hebrew v4_333 = 939 := ⟨rfl, rfl⟩

/-- Psalms 112:7 (Pym 30, 1199). -/
def v4_334 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Mem, .Vav, .Ayin, .He],
    [.Resh, .Ayin, .He],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Resh, .Alef],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Bet, .Vav],
    [.Bet, .Tet, .Het],
    [.Bet, .Yod, .He, .Vav, .He]
  ]
theorem v4_334_pair : verseCount .Hebrew v4_334 = 30 ∧ verseTotal .Hebrew v4_334 = 1199 := ⟨rfl, rfl⟩

/-- Psalms 112:8 (Pym 27, 1515). -/
def v4_335 : VerseOf .Hebrew := [
    [.Samekh, .Mem, .Vav, .KafFinal],
    [.Lamed, .Bet, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Resh, .Alef],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Alef, .He],
    [.Bet, .Tsadi, .Resh, .Yod, .Vav]
  ]
theorem v4_335_pair : verseCount .Hebrew v4_335 = 27 ∧ verseTotal .Hebrew v4_335 = 1515 := ⟨rfl, rfl⟩

/-- Psalms 112:9 (Pym 39, 3190). -/
def v4_336 : VerseOf .Hebrew := [
    [.Pe, .Zayin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Ayin, .Mem, .Dalet, .Tav],
    [.Lamed, .Ayin, .Dalet],
    [.Qof, .Resh, .Nun, .Vav],
    [.Tav, .Resh, .Vav, .MemFinal],
    [.Bet, .Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v4_336_pair : verseCount .Hebrew v4_336 = 39 ∧ verseTotal .Hebrew v4_336 = 3190 := ⟨rfl, rfl⟩

/-- Psalms 112:10 (Pym 36, 3616). -/
def v4_337 : VerseOf .Hebrew := [
    [.Resh, .Shin, .Ayin],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Kaf, .Ayin, .Samekh],
    [.Shin, .Nun, .Yod, .Vav],
    [.Yod, .Het, .Resh, .Qof],
    [.Vav, .Nun, .Mem, .Samekh],
    [.Tav, .Alef, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Alef, .Bet, .Dalet]
  ]
theorem v4_337_pair : verseCount .Hebrew v4_337 = 36 ∧ verseTotal .Hebrew v4_337 = 3616 := ⟨rfl, rfl⟩

/-- Psalms 113:1 (Pym 30, 1107). -/
def v4_338 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_338_pair : verseCount .Hebrew v4_338 = 30 ∧ verseTotal .Hebrew v4_338 = 1107 := ⟨rfl, rfl⟩

/-- Psalms 113:2 (Pym 24, 1394). -/
def v4_339 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Resh, .KafFinal],
    [.Mem, .Ayin, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v4_339_pair : verseCount .Hebrew v4_339 = 24 ∧ verseTotal .Hebrew v4_339 = 1394 := ⟨rfl, rfl⟩

/-- Psalms 113:3 (Pym 25, 1535). -/
def v4_340 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin],
    [.Ayin, .Dalet],
    [.Mem, .Bet, .Vav, .Alef, .Vav],
    [.Mem, .He, .Lamed, .Lamed],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v4_340_pair : verseCount .Hebrew v4_340 = 25 ∧ verseTotal .Hebrew v4_340 = 1535 := ⟨rfl, rfl⟩

/-- Psalms 113:4 (Pym 26, 1008). -/
def v4_341 : VerseOf .Hebrew := [
    [.Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav]
  ]
theorem v4_341_pair : verseCount .Hebrew v4_341 = 26 ∧ verseTotal .Hebrew v4_341 = 1008 := ⟨rfl, rfl⟩

/-- Psalms 113:5 (Pym 24, 1005). -/
def v4_342 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Kaf, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Mem, .Gimel, .Bet, .Yod, .He, .Yod],
    [.Lamed, .Shin, .Bet, .Tav]
  ]
theorem v4_342_pair : verseCount .Hebrew v4_342 = 24 ∧ verseTotal .Hebrew v4_342 = 1005 := ⟨rfl, rfl⟩

/-- Psalms 113:6 (Pym 22, 1803). -/
def v4_343 : VerseOf .Hebrew := [
    [.He, .Mem, .Shin, .Pe, .Yod, .Lamed, .Yod],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v4_343_pair : verseCount .Hebrew v4_343 = 22 ∧ verseTotal .Hebrew v4_343 = 1803 := ⟨rfl, rfl⟩

/-- Psalms 113:7 (Pym 25, 1774). -/
def v4_344 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Yod, .Mem, .Yod],
    [.Mem, .Ayin, .Pe, .Resh],
    [.Dalet, .Lamed],
    [.Mem, .Alef, .Shin, .Pe, .Tav],
    [.Yod, .Resh, .Yod, .MemFinal],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal]
  ]
theorem v4_344_pair : verseCount .Hebrew v4_344 = 25 ∧ verseTotal .Hebrew v4_344 = 1774 := ⟨rfl, rfl⟩

/-- Psalms 113:8 (Pym 25, 891). -/
def v4_345 : VerseOf .Hebrew := [
    [.Lamed, .He, .Vav, .Shin, .Yod, .Bet, .Yod],
    [.Ayin, .MemFinal],
    [.Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Nun, .Dalet, .Yod, .Bet, .Yod],
    [.Ayin, .Mem, .Vav]
  ]
theorem v4_345_pair : verseCount .Hebrew v4_345 = 25 ∧ verseTotal .Hebrew v4_345 = 891 := ⟨rfl, rfl⟩

/-- Psalms 113:9 (Pym 31, 2142). -/
def v4_346 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Shin, .Yod, .Bet, .Yod],
    [.Ayin, .Qof, .Resh, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .MemFinal],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Het, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v4_346_pair : verseCount .Hebrew v4_346 = 31 ∧ verseTotal .Hebrew v4_346 = 2142 := ⟨rfl, rfl⟩

/-- Psalms 114:1 (Pym 28, 2305). -/
def v4_347 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Zayin]
  ]
theorem v4_347_pair : verseCount .Hebrew v4_347 = 28 ∧ verseTotal .Hebrew v4_347 = 2305 := ⟨rfl, rfl⟩

/-- Psalms 114:2 (Pym 27, 2263). -/
def v4_348 : VerseOf .Hebrew := [
    [.He, .Yod, .Tav, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Qof, .Dalet, .Shin, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Shin, .Lamed, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v4_348_pair : verseCount .Hebrew v4_348 = 27 ∧ verseTotal .Hebrew v4_348 = 2263 := ⟨rfl, rfl⟩

/-- Psalms 114:3 (Pym 23, 973). -/
def v4_349 : VerseOf .Hebrew := [
    [.He, .Yod, .MemFinal],
    [.Resh, .Alef, .He],
    [.Vav, .Yod, .Nun, .Samekh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Samekh, .Bet],
    [.Lamed, .Alef, .Het, .Vav, .Resh]
  ]
theorem v4_349_pair : verseCount .Hebrew v4_349 = 23 ∧ verseTotal .Hebrew v4_349 = 973 := ⟨rfl, rfl⟩

/-- Psalms 114:4 (Pym 27, 1385). -/
def v4_350 : VerseOf .Hebrew := [
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Resh, .Qof, .Dalet, .Vav],
    [.Kaf, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Kaf, .Bet, .Nun, .Yod],
    [.Tsadi, .Alef, .NunFinal]
  ]
theorem v4_350_pair : verseCount .Hebrew v4_350 = 27 ∧ verseTotal .Hebrew v4_350 = 1385 := ⟨rfl, rfl⟩

/-- Psalms 114:5 (Pym 26, 1672). -/
def v4_351 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Nun, .Vav, .Samekh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Tav, .Samekh, .Bet],
    [.Lamed, .Alef, .Het, .Vav, .Resh]
  ]
theorem v4_351_pair : verseCount .Hebrew v4_351 = 26 ∧ verseTotal .Hebrew v4_351 = 1672 := ⟨rfl, rfl⟩

/-- Psalms 114:6 (Pym 28, 1785). -/
def v4_352 : VerseOf .Hebrew := [
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Tav, .Resh, .Qof, .Dalet, .Vav],
    [.Kaf, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Kaf, .Bet, .Nun, .Yod],
    [.Tsadi, .Alef, .NunFinal]
  ]
theorem v4_352_pair : verseCount .Hebrew v4_352 = 28 ∧ verseTotal .Hebrew v4_352 = 1785 := ⟨rfl, rfl⟩

/-- Psalms 114:7 (Pym 29, 1050). -/
def v4_353 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Het, .Vav, .Lamed, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .Vav, .He],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v4_353_pair : verseCount .Hebrew v4_353 = 29 ∧ verseTotal .Hebrew v4_353 = 1050 := ⟨rfl, rfl⟩

/-- Psalms 114:8 (Pym 29, 1239). -/
def v4_354 : VerseOf .Hebrew := [
    [.He, .He, .Pe, .Kaf, .Yod],
    [.He, .Tsadi, .Vav, .Resh],
    [.Alef, .Gimel, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Lamed, .Mem, .Yod, .Shin],
    [.Lamed, .Mem, .Ayin, .Yod, .Nun, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v4_354_pair : verseCount .Hebrew v4_354 = 29 ∧ verseTotal .Hebrew v4_354 = 1239 := ⟨rfl, rfl⟩

/-- Psalms 115:1 (Pym 38, 1915). -/
def v4_355 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Shin, .Mem, .KafFinal],
    [.Tav, .NunFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v4_355_pair : verseCount .Hebrew v4_355 = 38 ∧ verseTotal .Hebrew v4_355 = 1915 := ⟨rfl, rfl⟩

/-- Psalms 115:2 (Pym 24, 554). -/
def v4_356 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Yod, .He],
    [.Nun, .Alef],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v4_356_pair : verseCount .Hebrew v4_356 = 24 ∧ verseTotal .Hebrew v4_356 = 554 := ⟨rfl, rfl⟩

/-- Psalms 115:3 (Pym 23, 1604). -/
def v4_357 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .TsadiFinal],
    [.Ayin, .Shin, .He]
  ]
theorem v4_357_pair : verseCount .Hebrew v4_357 = 23 ∧ verseTotal .Hebrew v4_357 = 1604 := ⟨rfl, rfl⟩

/-- Psalms 115:4 (Pym 23, 881). -/
def v4_358 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .Bet, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v4_358_pair : verseCount .Hebrew v4_358 = 23 ∧ verseTotal .Hebrew v4_358 = 881 := ⟨rfl, rfl⟩

/-- Psalms 115:5 (Pym 28, 928). -/
def v4_359 : VerseOf .Hebrew := [
    [.Pe, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav]
  ]
theorem v4_359_pair : verseCount .Hebrew v4_359 = 28 ∧ verseTotal .Hebrew v4_359 = 928 := ⟨rfl, rfl⟩

/-- Psalms 115:6 (Pym 30, 1123). -/
def v4_360 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .PeFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Yod, .Het, .Vav, .NunFinal]
  ]
theorem v4_360_pair : verseCount .Hebrew v4_360 = 30 ∧ verseTotal .Hebrew v4_360 = 1123 := ⟨rfl, rfl⟩

/-- Psalms 115:7 (Pym 40, 1274). -/
def v4_361 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Shin, .Vav, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Lamed, .Kaf, .Vav],
    [.Lamed, .Alef],
    [.Yod, .He, .Gimel, .Vav],
    [.Bet, .Gimel, .Resh, .Vav, .Nun, .MemFinal]
  ]
theorem v4_361_pair : verseCount .Hebrew v4_361 = 40 ∧ verseTotal .Hebrew v4_361 = 1274 := ⟨rfl, rfl⟩

/-- Psalms 115:8 (Pym 25, 1184). -/
def v4_362 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Vav, .He, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tet, .Het],
    [.Bet, .He, .MemFinal]
  ]
theorem v4_362_pair : verseCount .Hebrew v4_362 = 25 ∧ verseTotal .Hebrew v4_362 = 1184 := ⟨rfl, rfl⟩

/-- Psalms 115:9 (Pym 25, 1056). -/
def v4_363 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tet, .Het],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Resh, .MemFinal],
    [.Vav, .Mem, .Gimel, .Nun, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v4_363_pair : verseCount .Hebrew v4_363 = 25 ∧ verseTotal .Hebrew v4_363 = 1056 := ⟨rfl, rfl⟩

/-- Psalms 115:10 (Pym 28, 1189). -/
def v4_364 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Tet, .Het, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Resh, .MemFinal],
    [.Vav, .Mem, .Gimel, .Nun, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v4_364_pair : verseCount .Hebrew v4_364 = 28 ∧ verseTotal .Hebrew v4_364 = 1189 := ⟨rfl, rfl⟩

/-- Psalms 115:11 (Pym 29, 768). -/
def v4_365 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tet, .Het, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Resh, .MemFinal],
    [.Vav, .Mem, .Gimel, .Nun, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v4_365_pair : verseCount .Hebrew v4_365 = 29 ∧ verseTotal .Hebrew v4_365 = 768 := ⟨rfl, rfl⟩

/-- Psalms 115:12 (Pym 40, 3428). -/
def v4_366 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh, .Nun, .Vav],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .He, .Resh, .NunFinal]
  ]
theorem v4_366_pair : verseCount .Hebrew v4_366 = 40 ∧ verseTotal .Hebrew v4_366 = 3428 := ⟨rfl, rfl⟩

/-- Psalms 115:13 (Pym 26, 895). -/
def v4_367 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Yod, .Resh, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Qof, .Tet, .Nun, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v4_367_pair : verseCount .Hebrew v4_367 = 26 ∧ verseTotal .Hebrew v4_367 = 895 := ⟨rfl, rfl⟩

/-- Psalms 115:14 (Pym 25, 744). -/
def v4_368 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v4_368_pair : verseCount .Hebrew v4_368 = 25 ∧ verseTotal .Hebrew v4_368 = 744 := ⟨rfl, rfl⟩

/-- Psalms 115:15 (Pym 25, 1837). -/
def v4_369 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .Kaf, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal]
  ]
theorem v4_369_pair : verseCount .Hebrew v4_369 = 25 ∧ verseTotal .Hebrew v4_369 = 1837 := ⟨rfl, rfl⟩

/-- Psalms 115:16 (Pym 29, 1780). -/
def v4_370 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v4_370_pair : verseCount .Hebrew v4_370 = 29 ∧ verseTotal .Hebrew v4_370 = 1780 := ⟨rfl, rfl⟩

/-- Psalms 115:17 (Pym 27, 988). -/
def v4_371 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Mem, .Tav, .Yod, .MemFinal],
    [.Yod, .He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Lamed],
    [.Yod, .Resh, .Dalet, .Yod],
    [.Dalet, .Vav, .Mem, .He]
  ]
theorem v4_371_pair : verseCount .Hebrew v4_371 = 27 ∧ verseTotal .Hebrew v4_371 = 988 := ⟨rfl, rfl⟩

/-- Psalms 115:18 (Pym 29, 1235). -/
def v4_372 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Bet, .Resh, .KafFinal],
    [.Yod, .He],
    [.Mem, .Ayin, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v4_372_pair : verseCount .Hebrew v4_372 = 29 ∧ verseTotal .Hebrew v4_372 = 1235 := ⟨rfl, rfl⟩

/-- Psalms 116:1 (Pym 27, 1965). -/
def v4_373 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod]
  ]
theorem v4_373_pair : verseCount .Hebrew v4_373 = 27 ∧ verseTotal .Hebrew v4_373 = 1965 := ⟨rfl, rfl⟩

/-- Psalms 116:2 (Pym 20, 523). -/
def v4_374 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Tet, .He],
    [.Alef, .Zayin, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Alef, .Qof, .Resh, .Alef]
  ]
theorem v4_374_pair : verseCount .Hebrew v4_374 = 20 ∧ verseTotal .Hebrew v4_374 = 523 := ⟨rfl, rfl⟩

/-- Psalms 116:3 (Pym 40, 2105). -/
def v4_375 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Pe, .Vav, .Nun, .Yod],
    [.Het, .Bet, .Lamed, .Yod],
    [.Mem, .Vav, .Tav],
    [.Vav, .Mem, .Tsadi, .Resh, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Tsadi, .Alef, .Vav, .Nun, .Yod],
    [.Tsadi, .Resh, .He],
    [.Vav, .Yod, .Gimel, .Vav, .NunFinal],
    [.Alef, .Mem, .Tsadi, .Alef]
  ]
theorem v4_375_pair : verseCount .Hebrew v4_375 = 40 ∧ verseTotal .Hebrew v4_375 = 2105 := ⟨rfl, rfl⟩

/-- Psalms 116:4 (Pym 27, 1282). -/
def v4_376 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Qof, .Resh, .Alef],
    [.Alef, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Tet, .He],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v4_376_pair : verseCount .Hebrew v4_376 = 27 ∧ verseTotal .Hebrew v4_376 = 1282 := ⟨rfl, rfl⟩

/-- Psalms 116:5 (Pym 24, 746). -/
def v4_377 : VerseOf .Hebrew := [
    [.Het, .Nun, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Mem, .Resh, .Het, .MemFinal]
  ]
theorem v4_377_pair : verseCount .Hebrew v4_377 = 24 ∧ verseTotal .Hebrew v4_377 = 746 := ⟨rfl, rfl⟩

/-- Psalms 116:6 (Pym 26, 1994). -/
def v4_378 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Pe, .Tav, .Alef, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Lamed, .Vav, .Tav, .Yod],
    [.Vav, .Lamed, .Yod],
    [.Yod, .He, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v4_378_pair : verseCount .Hebrew v4_378 = 26 ∧ verseTotal .Hebrew v4_378 = 1994 := ⟨rfl, rfl⟩

/-- Psalms 116:7 (Pym 30, 1201). -/
def v4_379 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Mem, .Nun, .Vav, .Het, .Yod, .Kaf, .Yod],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod, .Kaf, .Yod]
  ]
theorem v4_379_pair : verseCount .Hebrew v4_379 = 30 ∧ verseTotal .Hebrew v4_379 = 1201 := ⟨rfl, rfl⟩

/-- Psalms 116:8 (Pym 36, 2940). -/
def v4_380 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Lamed, .Tsadi, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Mem, .Vav, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Mem, .NunFinal],
    [.Dalet, .Mem, .Ayin, .He],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Mem, .Dalet, .Het, .Yod]
  ]
theorem v4_380_pair : verseCount .Hebrew v4_380 = 36 ∧ verseTotal .Hebrew v4_380 = 2940 := ⟨rfl, rfl⟩

/-- Psalms 116:9 (Pym 24, 1424). -/
def v4_381 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.He, .Het, .Yod, .Yod, .MemFinal]
  ]
theorem v4_381_pair : verseCount .Hebrew v4_381 = 24 ∧ verseTotal .Hebrew v4_381 = 1424 := ⟨rfl, rfl⟩

/-- Psalms 116:10 (Pym 23, 1389). -/
def v4_382 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Nun, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Nun, .Yod, .Tav, .Yod],
    [.Mem, .Alef, .Dalet]
  ]
theorem v4_382_pair : verseCount .Hebrew v4_382 = 23 ∧ verseTotal .Hebrew v4_382 = 1389 := ⟨rfl, rfl⟩

/-- Psalms 116:11 (Pym 22, 948). -/
def v4_383 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Bet, .Het, .Pe, .Zayin, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Kaf, .Zayin, .Bet]
  ]
theorem v4_383_pair : verseCount .Hebrew v4_383 = 22 ∧ verseTotal .Hebrew v4_383 = 948 := ⟨rfl, rfl⟩

/-- Psalms 116:12 (Pym 24, 1074). -/
def v4_384 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .Shin, .Yod, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Tav, .Gimel, .Mem, .Vav, .Lamed, .Vav, .He, .Yod],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v4_384_pair : verseCount .Hebrew v4_384 = 24 ∧ verseTotal .Hebrew v4_384 = 1074 := ⟨rfl, rfl⟩

/-- Psalms 116:13 (Pym 24, 1856). -/
def v4_385 : VerseOf .Hebrew := [
    [.Kaf, .Vav, .Samekh],
    [.Yod, .Shin, .Vav, .Ayin, .Vav, .Tav],
    [.Alef, .Shin, .Alef],
    [.Vav, .Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Qof, .Resh, .Alef]
  ]
theorem v4_385_pair : verseCount .Hebrew v4_385 = 24 ∧ verseTotal .Hebrew v4_385 = 1856 := ⟨rfl, rfl⟩

/-- Psalms 116:14 (Pym 25, 1000). -/
def v4_386 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Resh, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Lamed, .MemFinal],
    [.Nun, .Gimel, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v4_386_pair : verseCount .Hebrew v4_386 = 25 ∧ verseTotal .Hebrew v4_386 = 1000 := ⟨rfl, rfl⟩

/-- Psalms 116:15 (Pym 24, 1062). -/
def v4_387 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Vav, .Tav, .He],
    [.Lamed, .Het, .Samekh, .Yod, .Dalet, .Yod, .Vav]
  ]
theorem v4_387_pair : verseCount .Hebrew v4_387 = 24 ∧ verseTotal .Hebrew v4_387 = 1062 := ⟨rfl, rfl⟩

/-- Psalms 116:16 (Pym 39, 2173). -/
def v4_388 : VerseOf .Hebrew := [
    [.Alef, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Pe, .Tav, .Het, .Tav],
    [.Lamed, .Mem, .Vav, .Samekh, .Resh, .Yod]
  ]
theorem v4_388_pair : verseCount .Hebrew v4_388 = 39 ∧ verseTotal .Hebrew v4_388 = 2173 := ⟨rfl, rfl⟩

/-- Psalms 116:17 (Pym 25, 1176). -/
def v4_389 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Alef, .Zayin, .Bet, .Het],
    [.Zayin, .Bet, .Het],
    [.Tav, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Qof, .Resh, .Alef]
  ]
theorem v4_389_pair : verseCount .Hebrew v4_389 = 25 ∧ verseTotal .Hebrew v4_389 = 1176 := ⟨rfl, rfl⟩

/-- Psalms 116:18 (Pym 25, 1000). -/
def v4_390 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Resh, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Lamed, .MemFinal],
    [.Nun, .Gimel, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v4_390_pair : verseCount .Hebrew v4_390 = 25 ∧ verseTotal .Hebrew v4_390 = 1000 := ⟨rfl, rfl⟩

/-- Psalms 116:19 (Pym 31, 2274). -/
def v4_391 : VerseOf .Hebrew := [
    [.Bet, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v4_391_pair : verseCount .Hebrew v4_391 = 31 ∧ verseTotal .Hebrew v4_391 = 2274 := ⟨rfl, rfl⟩

/-- Psalms 117:1 (Pym 29, 1080). -/
def v4_392 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Shin, .Bet, .Het, .Vav, .He, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v4_392_pair : verseCount .Hebrew v4_392 = 29 ∧ verseTotal .Hebrew v4_392 = 1080 := ⟨rfl, rfl⟩

/-- Psalms 117:2 (Pym 33, 1214). -/
def v4_393 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Alef, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v4_393_pair : verseCount .Hebrew v4_393 = 33 ∧ verseTotal .Hebrew v4_393 = 1214 := ⟨rfl, rfl⟩

/-- Psalms 118:1 (Pym 25, 408). -/
def v4_394 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v4_394_pair : verseCount .Hebrew v4_394 = 25 ∧ verseTotal .Hebrew v4_394 = 408 := ⟨rfl, rfl⟩

/-- Psalms 118:2 (Pym 22, 1127). -/
def v4_395 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Mem, .Resh],
    [.Nun, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v4_395_pair : verseCount .Hebrew v4_395 = 22 ∧ verseTotal .Hebrew v4_395 = 1127 := ⟨rfl, rfl⟩

/-- Psalms 118:3 (Pym 25, 1260). -/
def v4_396 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v4_396_pair : verseCount .Hebrew v4_396 = 25 ∧ verseTotal .Hebrew v4_396 = 1260 := ⟨rfl, rfl⟩

/-- Psalms 118:4 (Pym 26, 839). -/
def v4_397 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Alef],
    [.Yod, .Resh, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v4_397_pair : verseCount .Hebrew v4_397 = 26 ∧ verseTotal .Hebrew v4_397 = 839 := ⟨rfl, rfl⟩

/-- Psalms 118:5 (Pym 24, 1598). -/
def v4_398 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Mem, .Tsadi, .Resh],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Yod, .He],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Bet, .Mem, .Resh, .Het, .Bet],
    [.Yod, .He]
  ]
theorem v4_398_pair : verseCount .Hebrew v4_398 = 24 ∧ verseTotal .Hebrew v4_398 = 1598 := ⟨rfl, rfl⟩

/-- Psalms 118:6 (Pym 23, 824). -/
def v4_399 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Resh, .Alef],
    [.Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v4_399_pair : verseCount .Hebrew v4_399 = 23 ∧ verseTotal .Hebrew v4_399 = 824 := ⟨rfl, rfl⟩
