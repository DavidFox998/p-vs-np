/-!
# The Tapestry — Tanakh 27-Ps, part 3 of 7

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


/-- Psalms 51:21 (Pym 39, 1645). -/
def v2_0 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Het, .Pe, .TsadiFinal],
    [.Zayin, .Bet, .Het, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Kaf, .Lamed, .Yod, .Lamed],
    [.Alef, .Zayin],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .KafFinal],
    [.Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 39 ∧ verseTotal .Hebrew v2_0 = 1645 := ⟨rfl, rfl⟩

/-- Psalms 52:1 (Pym 14, 662). -/
def v2_1 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 14 ∧ verseTotal .Hebrew v2_1 = 662 := ⟨rfl, rfl⟩

/-- Psalms 52:2 (Pym 45, 1337). -/
def v2_2 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Vav, .Alef],
    [.Dalet, .Vav, .Alef, .Gimel],
    [.He, .Alef, .Dalet, .Mem, .Yod],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 45 ∧ verseTotal .Hebrew v2_2 = 1337 := ⟨rfl, rfl⟩

/-- Psalms 52:3 (Pym 27, 1617). -/
def v2_3 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Tav, .He, .Lamed, .Lamed],
    [.Bet, .Resh, .Ayin, .He],
    [.He, .Gimel, .Bet, .Vav, .Resh],
    [.Het, .Samekh, .Dalet],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 27 ∧ verseTotal .Hebrew v2_3 = 1617 := ⟨rfl, rfl⟩

/-- Psalms 52:4 (Pym 28, 3232). -/
def v2_4 : VerseOf .Hebrew := [
    [.He, .Vav, .Vav, .Tav],
    [.Tav, .Het, .Shin, .Bet],
    [.Lamed, .Shin, .Vav, .Nun, .KafFinal],
    [.Kaf, .Tav, .Ayin, .Resh],
    [.Mem, .Lamed, .Tet, .Shin],
    [.Ayin, .Shin, .He],
    [.Resh, .Mem, .Yod, .He]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 28 ∧ verseTotal .Hebrew v2_4 = 3232 := ⟨rfl, rfl⟩

/-- Psalms 52:5 (Pym 23, 1870). -/
def v2_5 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet, .Tav],
    [.Resh, .Ayin],
    [.Mem, .Tet, .Vav, .Bet],
    [.Shin, .Qof, .Resh],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .Dalet, .Qof],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 23 ∧ verseTotal .Hebrew v2_5 = 1870 := ⟨rfl, rfl⟩

/-- Psalms 52:6 (Pym 21, 1447). -/
def v2_6 : VerseOf .Hebrew := [
    [.Alef, .He, .Bet, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Lamed, .Ayin],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 21 ∧ verseTotal .Hebrew v2_6 = 1447 := ⟨rfl, rfl⟩

/-- Psalms 52:7 (Pym 41, 2710). -/
def v2_7 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Tav, .Tsadi, .KafFinal],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Yod, .Het, .Tav, .KafFinal],
    [.Vav, .Yod, .Samekh, .Het, .KafFinal],
    [.Mem, .Alef, .He, .Lamed],
    [.Vav, .Shin, .Resh, .Shin, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 41 ∧ verseTotal .Hebrew v2_7 = 2710 := ⟨rfl, rfl⟩

/-- Psalms 52:8 (Pym 27, 1256). -/
def v2_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Shin, .Het, .Qof, .Vav]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 27 ∧ verseTotal .Hebrew v2_8 = 1256 := ⟨rfl, rfl⟩

/-- Psalms 52:9 (Pym 43, 2197). -/
def v2_9 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.He, .Gimel, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Ayin, .Vav, .Zayin, .Vav],
    [.Vav, .Yod, .Bet, .Tet, .Het],
    [.Bet, .Resh, .Bet],
    [.Ayin, .Shin, .Resh, .Vav],
    [.Yod, .Ayin, .Zayin],
    [.Bet, .He, .Vav, .Tav, .Vav]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 43 ∧ verseTotal .Hebrew v2_9 = 2197 := ⟨rfl, rfl⟩

/-- Psalms 52:10 (Pym 42, 2189). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Kaf, .Zayin, .Yod, .Tav],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.Bet, .Het, .Samekh, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 42 ∧ verseTotal .Hebrew v2_10 = 2189 := ⟨rfl, rfl⟩

/-- Psalms 52:11 (Pym 37, 1711). -/
def v2_11 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Alef, .Qof, .Vav, .He],
    [.Shin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Nun, .Gimel, .Dalet],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .KafFinal]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 37 ∧ verseTotal .Hebrew v2_11 = 1711 := ⟨rfl, rfl⟩

/-- Psalms 53:1 (Pym 20, 1240). -/
def v2_12 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Tav],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 20 ∧ verseTotal .Hebrew v2_12 = 1240 := ⟨rfl, rfl⟩

/-- Psalms 53:2 (Pym 43, 2297). -/
def v2_13 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Nun, .Bet, .Lamed],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Vav, .He, .Tav, .Ayin, .Yod, .Bet, .Vav],
    [.Ayin, .Vav, .Lamed],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Tet, .Vav, .Bet]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 43 ∧ verseTotal .Hebrew v2_13 = 2297 := ⟨rfl, rfl⟩

/-- Psalms 53:3 (Pym 46, 3561). -/
def v2_14 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Shin, .Qof, .Yod, .PeFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.He, .Yod, .Shin],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Dalet, .Resh, .Shin],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 46 ∧ verseTotal .Hebrew v2_14 = 3561 := ⟨rfl, rfl⟩

/-- Psalms 53:4 (Pym 31, 812). -/
def v2_15 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .Vav],
    [.Samekh, .Gimel],
    [.Yod, .Het, .Dalet, .Vav],
    [.Nun, .Alef, .Lamed, .Het, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Tet, .Vav, .Bet],
    [.Alef, .Yod, .NunFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 31 ∧ verseTotal .Hebrew v2_15 = 812 := ⟨rfl, rfl⟩

/-- Psalms 53:5 (Pym 39, 1113). -/
def v2_16 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Alef, .Kaf, .Lamed, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef, .Vav]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 39 ∧ verseTotal .Hebrew v2_16 = 1113 := ⟨rfl, rfl⟩

/-- Psalms 53:6 (Pym 51, 2729). -/
def v2_17 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Pe, .Het, .Dalet, .Vav],
    [.Pe, .Het, .Dalet],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Pe, .Het, .Dalet],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Pe, .Zayin, .Resh],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Het, .Nun, .KafFinal],
    [.He, .Bet, .Shin, .Tav, .He],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Alef, .Samekh, .MemFinal]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 51 ∧ verseTotal .Hebrew v2_17 = 2729 := ⟨rfl, rfl⟩

/-- Psalms 53:7 (Pym 52, 4377). -/
def v2_18 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Shin, .Ayin, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Bet, .Vav, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Gimel, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Yod, .Shin, .Mem, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 52 ∧ verseTotal .Hebrew v2_18 = 4377 := ⟨rfl, rfl⟩

/-- Psalms 54:1 (Pym 20, 1177). -/
def v2_19 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Bet, .Nun, .Gimel, .Yod, .Nun, .Tav],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 20 ∧ verseTotal .Hebrew v2_19 = 1177 := ⟨rfl, rfl⟩

/-- Psalms 54:2 (Pym 36, 2109). -/
def v2_20 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Vav, .Alef],
    [.He, .Zayin, .Yod, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.He, .Lamed, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Samekh, .Tav, .Tav, .Resh],
    [.Ayin, .Mem, .Nun, .Vav]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 36 ∧ verseTotal .Hebrew v2_20 = 2109 := ⟨rfl, rfl⟩

/-- Psalms 54:3 (Pym 30, 2062). -/
def v2_21 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Vav, .Bet, .Gimel, .Bet, .Vav, .Resh, .Tav, .KafFinal],
    [.Tav, .Dalet, .Yod, .Nun, .Nun, .Yod]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 30 ∧ verseTotal .Hebrew v2_21 = 2062 := ⟨rfl, rfl⟩

/-- Psalms 54:4 (Pym 26, 1865). -/
def v2_22 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 26 ∧ verseTotal .Hebrew v2_22 = 1865 := ⟨rfl, rfl⟩

/-- Psalms 54:5 (Pym 45, 2502). -/
def v2_23 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Qof, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Qof, .Shin, .Vav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Nun, .Gimel, .Dalet, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 45 ∧ verseTotal .Hebrew v2_23 = 2502 := ⟨rfl, rfl⟩

/-- Psalms 54:6 (Pym 26, 1100). -/
def v2_24 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Samekh, .Mem, .Kaf, .Yod],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 26 ∧ verseTotal .Hebrew v2_24 = 1100 := ⟨rfl, rfl⟩

/-- Psalms 54:7 (Pym 23, 2381). -/
def v2_25 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Vav, .Bet],
    [.He, .Resh, .Ayin],
    [.Lamed, .Shin, .Resh, .Resh, .Yod],
    [.Bet, .Alef, .Mem, .Tav, .KafFinal],
    [.He, .Tsadi, .Mem, .Yod, .Tav, .MemFinal]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 23 ∧ verseTotal .Hebrew v2_25 = 2381 := ⟨rfl, rfl⟩

/-- Psalms 54:8 (Pym 28, 585). -/
def v2_26 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Dalet, .Bet, .He],
    [.Alef, .Zayin, .Bet, .Het, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Vav, .Dalet, .He],
    [.Shin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 28 ∧ verseTotal .Hebrew v2_26 = 585 := ⟨rfl, rfl⟩

/-- Psalms 54:9 (Pym 28, 1387). -/
def v2_27 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Tsadi, .Resh, .He],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Vav, .Bet, .Alef, .Yod, .Bet, .Yod],
    [.Resh, .Alef, .Tav, .He],
    [.Ayin, .Yod, .Nun, .Yod]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 28 ∧ verseTotal .Hebrew v2_27 = 1387 := ⟨rfl, rfl⟩

/-- Psalms 55:1 (Pym 20, 1177). -/
def v2_28 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Bet, .Nun, .Gimel, .Yod, .Nun, .Tav],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 20 ∧ verseTotal .Hebrew v2_28 = 1177 := ⟨rfl, rfl⟩

/-- Psalms 55:2 (Pym 30, 2969). -/
def v2_29 : VerseOf .Hebrew := [
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .Ayin, .Lamed, .MemFinal],
    [.Mem, .Tav, .Het, .Nun, .Tav, .Yod]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 30 ∧ verseTotal .Hebrew v2_29 = 2969 := ⟨rfl, rfl⟩

/-- Psalms 55:3 (Pym 28, 1260). -/
def v2_30 : VerseOf .Hebrew := [
    [.He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Lamed, .Yod],
    [.Vav, .Ayin, .Nun, .Nun, .Yod],
    [.Alef, .Resh, .Yod, .Dalet],
    [.Bet, .Shin, .Yod, .Het, .Yod],
    [.Vav, .Alef, .He, .Yod, .Mem, .He]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 28 ∧ verseTotal .Hebrew v2_30 = 1260 := ⟨rfl, rfl⟩

/-- Psalms 55:4 (Pym 42, 2301). -/
def v2_31 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.Alef, .Vav, .Yod, .Bet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Ayin, .Qof, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Yod, .Tet, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Bet, .Alef, .PeFinal],
    [.Yod, .Shin, .Tet, .Mem, .Vav, .Nun, .Yod]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 42 ∧ verseTotal .Hebrew v2_31 = 2301 := ⟨rfl, rfl⟩

/-- Psalms 55:5 (Pym 28, 1599). -/
def v2_32 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Yod],
    [.Yod, .Het, .Yod, .Lamed],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Vav, .Alef, .Yod, .Mem, .Vav, .Tav],
    [.Mem, .Vav, .Tav],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 28 ∧ verseTotal .Hebrew v2_32 = 1599 := ⟨rfl, rfl⟩

/-- Psalms 55:6 (Pym 24, 1673). -/
def v2_33 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Resh, .Ayin, .Dalet],
    [.Yod, .Bet, .Alef],
    [.Bet, .Yod],
    [.Vav, .Tav, .Kaf, .Samekh, .Nun, .Yod],
    [.Pe, .Lamed, .Tsadi, .Vav, .Tav]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 24 ∧ verseTotal .Hebrew v2_33 = 1673 := ⟨rfl, rfl⟩

/-- Psalms 55:7 (Pym 30, 1635). -/
def v2_34 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Alef, .Bet, .Resh],
    [.Kaf, .Yod, .Vav, .Nun, .He],
    [.Alef, .Ayin, .Vav, .Pe, .He],
    [.Vav, .Alef, .Shin, .Kaf, .Nun, .He]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 30 ∧ verseTotal .Hebrew v2_34 = 1635 := ⟨rfl, rfl⟩

/-- Psalms 55:8 (Pym 23, 871). -/
def v2_35 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Resh, .Het, .Yod, .Qof],
    [.Nun, .Dalet, .Dalet],
    [.Alef, .Lamed, .Yod, .NunFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 23 ∧ verseTotal .Hebrew v2_35 = 871 := ⟨rfl, rfl⟩

/-- Psalms 55:9 (Pym 22, 1282). -/
def v2_36 : VerseOf .Hebrew := [
    [.Alef, .Het, .Yod, .Shin, .He],
    [.Mem, .Pe, .Lamed, .Tet],
    [.Lamed, .Yod],
    [.Mem, .Resh, .Vav, .Het],
    [.Samekh, .Ayin, .He],
    [.Mem, .Samekh, .Ayin, .Resh]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 22 ∧ verseTotal .Hebrew v2_36 = 1282 := ⟨rfl, rfl⟩

/-- Psalms 55:10 (Pym 33, 1965). -/
def v2_37 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Pe, .Lamed, .Gimel],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Het, .Mem, .Samekh],
    [.Vav, .Resh, .Yod, .Bet],
    [.Bet, .Ayin, .Yod, .Resh]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 33 ∧ verseTotal .Hebrew v2_37 = 1965 := ⟨rfl, rfl⟩

/-- Psalms 55:11 (Pym 36, 1349). -/
def v2_38 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Yod, .Samekh, .Vav, .Bet, .Bet, .He],
    [.Ayin, .Lamed],
    [.Het, .Vav, .Mem, .Tav, .Yod, .He],
    [.Vav, .Alef, .Vav, .NunFinal],
    [.Vav, .Ayin, .Mem, .Lamed],
    [.Bet, .Qof, .Resh, .Bet, .He]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 36 ∧ verseTotal .Hebrew v2_38 = 1349 := ⟨rfl, rfl⟩

/-- Psalms 55:12 (Pym 28, 2089). -/
def v2_39 : VerseOf .Hebrew := [
    [.He, .Vav, .Vav, .Tav],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Shin],
    [.Mem, .Resh, .Het, .Bet, .He],
    [.Tav, .KafFinal],
    [.Vav, .Mem, .Resh, .Mem, .He]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 28 ∧ verseTotal .Hebrew v2_39 = 2089 := ⟨rfl, rfl⟩

/-- Psalms 55:13 (Pym 42, 2143). -/
def v2_40 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Yod, .Bet],
    [.Yod, .Het, .Resh, .Pe, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Alef],
    [.Lamed, .Alef],
    [.Mem, .Shin, .Nun, .Alef, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Vav, .Alef, .Samekh, .Tav, .Resh],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 42 ∧ verseTotal .Hebrew v2_40 = 2143 := ⟨rfl, rfl⟩

/-- Psalms 55:14 (Pym 24, 1356). -/
def v2_41 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Nun, .Vav, .Shin],
    [.Kaf, .Ayin, .Resh, .Kaf, .Yod],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Vav, .Mem, .Yod, .Dalet, .Ayin, .Yod]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 24 ∧ verseTotal .Hebrew v2_41 = 1356 := ⟨rfl, rfl⟩

/-- Psalms 55:15 (Pym 32, 2309). -/
def v2_42 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Dalet, .Vav],
    [.Nun, .Mem, .Tav, .Yod, .Qof],
    [.Samekh, .Vav, .Dalet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .He, .Lamed, .KafFinal],
    [.Bet, .Resh, .Gimel, .Shin]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 32 ∧ verseTotal .Hebrew v2_42 = 2309 := ⟨rfl, rfl⟩

/-- Psalms 55:16 (Pym 40, 2888). -/
def v2_43 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Yod, .Mem, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Bet, .Mem, .Gimel, .Vav, .Resh, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .MemFinal]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 40 ∧ verseTotal .Hebrew v2_43 = 2888 := ⟨rfl, rfl⟩

/-- Psalms 55:17 (Pym 26, 968). -/
def v2_44 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 26 ∧ verseTotal .Hebrew v2_44 = 968 := ⟨rfl, rfl⟩

/-- Psalms 55:18 (Pym 32, 1884). -/
def v2_45 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Bet],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Yod, .Het, .He],
    [.Vav, .Alef, .He, .Mem, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed, .Yod]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 32 ∧ verseTotal .Hebrew v2_45 = 1884 := ⟨rfl, rfl⟩

/-- Psalms 55:19 (Pym 32, 1718). -/
def v2_46 : VerseOf .Hebrew := [
    [.Pe, .Dalet, .He],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Qof, .Resh, .Bet],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 32 ∧ verseTotal .Hebrew v2_46 = 1718 := ⟨rfl, rfl⟩

/-- Psalms 55:20 (Pym 48, 2696). -/
def v2_47 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Nun, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Qof, .Dalet, .MemFinal],
    [.Samekh, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Lamed, .Yod, .Pe, .Vav, .Tav],
    [.Lamed, .Mem, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 48 ∧ verseTotal .Hebrew v2_47 = 2696 := ⟨rfl, rfl⟩

/-- Psalms 55:21 (Pym 21, 1442). -/
def v2_48 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Bet, .Shin, .Lamed, .Mem, .Yod, .Vav],
    [.Het, .Lamed, .Lamed],
    [.Bet, .Resh, .Yod, .Tav, .Vav]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 21 ∧ verseTotal .Hebrew v2_48 = 1442 := ⟨rfl, rfl⟩

/-- Psalms 55:22 (Pym 40, 2903). -/
def v2_49 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Qof, .Vav],
    [.Mem, .Het, .Mem, .Alef, .Tav],
    [.Pe, .Yod, .Vav],
    [.Vav, .Qof, .Resh, .Bet],
    [.Lamed, .Bet, .Vav],
    [.Resh, .Kaf, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Mem, .Shin, .Mem, .NunFinal],
    [.Vav, .He, .Mem, .He],
    [.Pe, .Tav, .Het, .Vav, .Tav]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 40 ∧ verseTotal .Hebrew v2_49 = 2903 := ⟨rfl, rfl⟩

/-- Psalms 55:23 (Pym 42, 1622). -/
def v2_50 : VerseOf .Hebrew := [
    [.He, .Shin, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Bet, .KafFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Kaf, .Lamed, .Kaf, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Vav, .Tet],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 42 ∧ verseTotal .Hebrew v2_50 = 1622 := ⟨rfl, rfl⟩

/-- Psalms 55:24 (Pym 55, 3194). -/
def v2_51 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Vav, .Resh, .Dalet, .MemFinal],
    [.Lamed, .Bet, .Alef, .Resh],
    [.Shin, .Het, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Resh, .Mem, .He],
    [.Lamed, .Alef],
    [.Yod, .Het, .Tsadi, .Vav],
    [.Yod, .Mem, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Bet, .Tet, .Het],
    [.Bet, .KafFinal]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 55 ∧ verseTotal .Hebrew v2_51 = 3194 := ⟨rfl, rfl⟩

/-- Psalms 56:1 (Pym 43, 3447). -/
def v2_52 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Yod, .Vav, .Nun, .Tav],
    [.Alef, .Lamed, .MemFinal],
    [.Resh, .Het, .Qof, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Kaf, .Tav, .MemFinal],
    [.Bet, .Alef, .Het, .Zayin],
    [.Alef, .Tav, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Gimel, .Tav]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 43 ∧ verseTotal .Hebrew v2_52 = 3447 := ⟨rfl, rfl⟩

/-- Psalms 56:2 (Pym 35, 1419). -/
def v2_53 : VerseOf .Hebrew := [
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Alef, .Pe, .Nun, .Yod],
    [.Alef, .Nun, .Vav, .Shin],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .Lamed, .Het, .Tsadi, .Nun, .Yod]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 35 ∧ verseTotal .Hebrew v2_53 = 1419 := ⟨rfl, rfl⟩

/-- Psalms 56:3 (Pym 32, 1950). -/
def v2_54 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Pe, .Vav],
    [.Shin, .Vav, .Resh, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.Mem, .Resh, .Vav, .MemFinal]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 32 ∧ verseTotal .Hebrew v2_54 = 1950 := ⟨rfl, rfl⟩

/-- Psalms 56:4 (Pym 18, 410). -/
def v2_55 : VerseOf .Hebrew := [
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Resh, .Alef],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Bet, .Tet, .Het]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 18 ∧ verseTotal .Hebrew v2_55 = 410 := ⟨rfl, rfl⟩

/-- Psalms 56:5 (Pym 42, 2098). -/
def v2_56 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .He, .Lamed, .Lamed],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Resh, .Alef],
    [.Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .Shin, .Resh],
    [.Lamed, .Yod]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 42 ∧ verseTotal .Hebrew v2_56 = 2098 := ⟨rfl, rfl⟩

/-- Psalms 56:6 (Pym 29, 1755). -/
def v2_57 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Ayin, .Tsadi, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Shin, .Bet, .Tav, .MemFinal],
    [.Lamed, .Resh, .Ayin]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 29 ∧ verseTotal .Hebrew v2_57 = 1755 := ⟨rfl, rfl⟩

/-- Psalms 56:7 (Pym 34, 2332). -/
def v2_58 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Vav, .Resh, .Vav],
    [.Yod, .Tsadi, .Pe, .Yod, .Nun, .Vav],
    [.He, .Mem, .He],
    [.Ayin, .Qof, .Bet, .Yod],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Qof, .Vav, .Vav],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 34 ∧ verseTotal .Hebrew v2_58 = 2332 := ⟨rfl, rfl⟩

/-- Psalms 56:8 (Pym 27, 896). -/
def v2_59 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Alef, .Vav, .NunFinal],
    [.Pe, .Lamed, .Tet],
    [.Lamed, .Mem, .Vav],
    [.Bet, .Alef, .PeFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Resh, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 27 ∧ verseTotal .Hebrew v2_59 = 896 := ⟨rfl, rfl⟩

/-- Psalms 56:9 (Pym 34, 2969). -/
def v2_60 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Yod],
    [.Samekh, .Pe, .Resh, .Tav, .He],
    [.Alef, .Tav, .He],
    [.Shin, .Yod, .Mem, .He],
    [.Dalet, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Nun, .Alef, .Dalet, .KafFinal],
    [.He, .Lamed, .Alef],
    [.Bet, .Samekh, .Pe, .Resh, .Tav, .KafFinal]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 34 ∧ verseTotal .Hebrew v2_60 = 2969 := ⟨rfl, rfl⟩

/-- Psalms 56:10 (Pym 40, 1598). -/
def v2_61 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Alef, .Het, .Vav, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Qof, .Resh, .Alef],
    [.Zayin, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Yod]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 40 ∧ verseTotal .Hebrew v2_61 = 1598 := ⟨rfl, rfl⟩

/-- Psalms 56:11 (Pym 25, 660). -/
def v2_62 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .He, .Lamed, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .He, .Lamed, .Lamed],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 25 ∧ verseTotal .Hebrew v2_62 = 660 := ⟨rfl, rfl⟩

/-- Psalms 56:12 (Pym 28, 1275). -/
def v2_63 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Resh, .Alef],
    [.Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Yod]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 28 ∧ verseTotal .Hebrew v2_63 = 1275 := ⟨rfl, rfl⟩

/-- Psalms 56:13 (Pym 23, 1711). -/
def v2_64 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Dalet, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Lamed, .MemFinal],
    [.Tav, .Vav, .Dalet, .Tav],
    [.Lamed, .KafFinal]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 23 ∧ verseTotal .Hebrew v2_64 = 1711 := ⟨rfl, rfl⟩

/-- Psalms 56:14 (Pym 49, 2850). -/
def v2_65 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Tsadi, .Lamed, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Mem, .Vav, .Tav],
    [.He, .Lamed, .Alef],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Mem, .Dalet, .Het, .Yod],
    [.Lamed, .He, .Tav, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav, .Resh],
    [.He, .Het, .Yod, .Yod, .MemFinal]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 49 ∧ verseTotal .Hebrew v2_65 = 2850 := ⟨rfl, rfl⟩

/-- Psalms 57:1 (Pym 37, 2953). -/
def v2_66 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Het, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Kaf, .Tav, .MemFinal],
    [.Bet, .Bet, .Resh, .Het, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Mem, .Ayin, .Resh, .He]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 37 ∧ verseTotal .Hebrew v2_66 = 2953 := ⟨rfl, rfl⟩

/-- Psalms 57:2 (Pym 48, 2052). -/
def v2_67 : VerseOf .Hebrew := [
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Nun, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Bet, .KafFinal],
    [.Het, .Samekh, .Yod, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Bet, .Tsadi, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod, .KafFinal],
    [.Alef, .Het, .Samekh, .He],
    [.Ayin, .Dalet],
    [.Yod, .Ayin, .Bet, .Resh],
    [.He, .Vav, .Vav, .Tav]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 48 ∧ verseTotal .Hebrew v2_67 = 2052 := ⟨rfl, rfl⟩

/-- Psalms 57:3 (Pym 24, 998). -/
def v2_68 : VerseOf .Hebrew := [
    [.Alef, .Qof, .Resh, .Alef],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Lamed, .Alef, .Lamed],
    [.Gimel, .Mem, .Resh],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 24 ∧ verseTotal .Hebrew v2_68 = 998 := ⟨rfl, rfl⟩

/-- Psalms 57:4 (Pym 45, 2979). -/
def v2_69 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Het, .Resh, .PeFinal],
    [.Shin, .Alef, .Pe, .Yod],
    [.Samekh, .Lamed, .He],
    [.Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Alef, .Mem, .Tav, .Vav]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 45 ∧ verseTotal .Hebrew v2_69 = 2979 := ⟨rfl, rfl⟩

/-- Psalms 57:5 (Pym 54, 3156). -/
def v2_70 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Lamed, .Bet, .Alef, .MemFinal],
    [.Alef, .Shin, .Kaf, .Bet, .He],
    [.Lamed, .He, .Tet, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Het, .Nun, .Yod, .Tav],
    [.Vav, .Het, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Het, .Dalet, .He]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 54 ∧ verseTotal .Hebrew v2_70 = 3156 := ⟨rfl, rfl⟩

/-- Psalms 57:6 (Pym 29, 1330). -/
def v2_71 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Mem, .He],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 29 ∧ verseTotal .Hebrew v2_71 = 1330 := ⟨rfl, rfl⟩

/-- Psalms 57:7 (Pym 43, 3254). -/
def v2_72 : VerseOf .Hebrew := [
    [.Resh, .Shin, .Tav],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .Pe, .Ayin, .Mem, .Yod],
    [.Kaf, .Pe, .PeFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Resh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Yod, .Het, .He],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 43 ∧ verseTotal .Hebrew v2_72 = 3254 := ⟨rfl, rfl⟩

/-- Psalms 57:8 (Pym 30, 1197). -/
def v2_73 : VerseOf .Hebrew := [
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Vav, .Alef, .Zayin, .Mem, .Resh, .He]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 30 ∧ verseTotal .Hebrew v2_73 = 1197 := ⟨rfl, rfl⟩

/-- Psalms 57:9 (Pym 30, 1767). -/
def v2_74 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .He],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Ayin, .Vav, .Resh, .He],
    [.He, .Nun, .Bet, .Lamed],
    [.Vav, .Kaf, .Nun, .Vav, .Resh],
    [.Alef, .Ayin, .Yod, .Resh, .He],
    [.Shin, .Het, .Resh]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 30 ∧ verseTotal .Hebrew v2_74 = 1767 := ⟨rfl, rfl⟩

/-- Psalms 57:10 (Pym 24, 649). -/
def v2_75 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Zayin, .Mem, .Resh, .KafFinal],
    [.Bet, .Lamed],
    [.Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 24 ∧ verseTotal .Hebrew v2_75 = 649 := ⟨rfl, rfl⟩

/-- Psalms 57:11 (Pym 27, 1622). -/
def v2_76 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Lamed],
    [.Ayin, .Dalet],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 27 ∧ verseTotal .Hebrew v2_76 = 1622 := ⟨rfl, rfl⟩

/-- Psalms 57:12 (Pym 28, 1325). -/
def v2_77 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Mem, .He],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 28 ∧ verseTotal .Hebrew v2_77 = 1325 := ⟨rfl, rfl⟩

/-- Psalms 58:1 (Pym 19, 1901). -/
def v2_78 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Het, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Kaf, .Tav, .MemFinal]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 19 ∧ verseTotal .Hebrew v2_78 = 1901 := ⟨rfl, rfl⟩

/-- Psalms 58:2 (Pym 34, 2565). -/
def v2_79 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Nun, .MemFinal],
    [.Alef, .Lamed, .MemFinal],
    [.Tsadi, .Dalet, .Qof],
    [.Tav, .Dalet, .Bet, .Resh, .Vav, .NunFinal],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Tav, .Shin, .Pe, .Tet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 34 ∧ verseTotal .Hebrew v2_79 = 2565 := ⟨rfl, rfl⟩

/-- Psalms 58:3 (Pym 33, 2368). -/
def v2_80 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Bet, .Lamed, .Bet],
    [.Ayin, .Vav, .Lamed, .Tav],
    [.Tav, .Pe, .Ayin, .Lamed, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Samekh],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Tav, .Pe, .Lamed, .Samekh, .Vav, .NunFinal]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 33 ∧ verseTotal .Hebrew v2_80 = 2368 := ⟨rfl, rfl⟩

/-- Psalms 58:4 (Pym 26, 1943). -/
def v2_81 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Mem, .Resh, .Het, .MemFinal],
    [.Tav, .Ayin, .Vav],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Kaf, .Zayin, .Bet]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 26 ∧ verseTotal .Hebrew v2_81 = 1943 := ⟨rfl, rfl⟩

/-- Psalms 58:5 (Pym 34, 3028). -/
def v2_82 : VerseOf .Hebrew := [
    [.Het, .Mem, .Tav],
    [.Lamed, .Mem, .Vav],
    [.Kaf, .Dalet, .Mem, .Vav, .Tav],
    [.Het, .Mem, .Tav],
    [.Nun, .Het, .Shin],
    [.Kaf, .Mem, .Vav],
    [.Pe, .Tav, .NunFinal],
    [.Het, .Resh, .Shin],
    [.Yod, .Alef, .Tet, .MemFinal],
    [.Alef, .Zayin, .Nun, .Vav]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 34 ∧ verseTotal .Hebrew v2_82 = 3028 := ⟨rfl, rfl⟩

/-- Psalms 58:6 (Pym 32, 2130). -/
def v2_83 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Mem, .Lamed, .Het, .Shin, .Yod, .MemFinal],
    [.Het, .Vav, .Bet, .Resh],
    [.Het, .Bet, .Resh, .Yod, .MemFinal],
    [.Mem, .Het, .Kaf, .MemFinal]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 32 ∧ verseTotal .Hebrew v2_83 = 2130 := ⟨rfl, rfl⟩

/-- Psalms 58:7 (Pym 37, 2767). -/
def v2_84 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Resh, .Samekh],
    [.Shin, .Nun, .Yod, .Mem, .Vav],
    [.Bet, .Pe, .Yod, .Mem, .Vav],
    [.Mem, .Lamed, .Tav, .Ayin, .Vav, .Tav],
    [.Kaf, .Pe, .Yod, .Resh, .Yod, .MemFinal],
    [.Nun, .Tav, .TsadiFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 37 ∧ verseTotal .Hebrew v2_84 = 2767 := ⟨rfl, rfl⟩

/-- Psalms 58:8 (Pym 36, 1740). -/
def v2_85 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Alef, .Samekh, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Lamed, .Mem, .Vav],
    [.Yod, .Dalet, .Resh, .KafFinal],
    [.Het, .Tsadi, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Yod, .Tav, .Mem, .Lamed, .Lamed, .Vav]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 36 ∧ verseTotal .Hebrew v2_85 = 1740 := ⟨rfl, rfl⟩

/-- Psalms 58:9 (Pym 29, 2553). -/
def v2_86 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Vav],
    [.Shin, .Bet, .Lamed, .Vav, .Lamed],
    [.Tav, .Mem, .Samekh],
    [.Yod, .He, .Lamed, .KafFinal],
    [.Nun, .Pe, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Bet, .Lamed],
    [.Het, .Zayin, .Vav],
    [.Shin, .Mem, .Shin]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 29 ∧ verseTotal .Hebrew v2_86 = 2553 := ⟨rfl, rfl⟩

/-- Psalms 58:10 (Pym 37, 2133). -/
def v2_87 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Samekh, .Yod, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tet, .Dalet],
    [.Kaf, .Mem, .Vav],
    [.Het, .Yod],
    [.Kaf, .Mem, .Vav],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Yod, .Shin, .Ayin, .Resh, .Nun, .Vav]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 37 ∧ verseTotal .Hebrew v2_87 = 2133 := ⟨rfl, rfl⟩

/-- Psalms 58:11 (Pym 32, 1937). -/
def v2_88 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Het],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Kaf, .Yod],
    [.Het, .Zayin, .He],
    [.Nun, .Qof, .MemFinal],
    [.Pe, .Ayin, .Mem, .Yod, .Vav],
    [.Yod, .Resh, .Het, .TsadiFinal],
    [.Bet, .Dalet, .MemFinal],
    [.He, .Resh, .Shin, .Ayin]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 32 ∧ verseTotal .Hebrew v2_88 = 1937 := ⟨rfl, rfl⟩

/-- Psalms 58:12 (Pym 36, 1996). -/
def v2_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .KafFinal],
    [.Pe, .Resh, .Yod],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .KafFinal],
    [.Yod, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 36 ∧ verseTotal .Hebrew v2_89 = 1996 := ⟨rfl, rfl⟩

/-- Psalms 59:1 (Pym 45, 4449). -/
def v2_90 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Het, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Kaf, .Tav, .MemFinal],
    [.Bet, .Shin, .Lamed, .Het],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Vav]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 45 ∧ verseTotal .Hebrew v2_90 = 4449 := ⟨rfl, rfl⟩

/-- Psalms 59:2 (Pym 29, 1745). -/
def v2_91 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Alef, .Yod, .Bet, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Mem, .Tav, .Qof, .Vav, .Mem, .Mem, .Yod],
    [.Tav, .Shin, .Gimel, .Bet, .Nun, .Yod]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 29 ∧ verseTotal .Hebrew v2_91 = 1745 := ⟨rfl, rfl⟩

/-- Psalms 59:3 (Pym 31, 1434). -/
def v2_92 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Mem, .Alef, .Nun, .Shin, .Yod],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 31 ∧ verseTotal .Hebrew v2_92 = 1434 := ⟨rfl, rfl⟩

/-- Psalms 59:4 (Pym 44, 2213). -/
def v2_93 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Alef, .Resh, .Bet, .Vav],
    [.Lamed, .Nun, .Pe, .Shin, .Yod],
    [.Yod, .Gimel, .Vav, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 44 ∧ verseTotal .Hebrew v2_93 = 2213 := ⟨rfl, rfl⟩

/-- Psalms 59:5 (Pym 33, 1912). -/
def v2_94 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Yod],
    [.Ayin, .Vav, .NunFinal],
    [.Yod, .Resh, .Vav, .Tsadi, .Vav, .NunFinal],
    [.Vav, .Yod, .Kaf, .Vav, .Nun, .Nun, .Vav],
    [.Ayin, .Vav, .Resh, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Resh, .Alef, .He]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 33 ∧ verseTotal .Hebrew v2_94 = 1912 := ⟨rfl, rfl⟩

/-- Psalms 59:6 (Pym 60, 2858). -/
def v2_95 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Qof, .Yod, .Tsadi, .He],
    [.Lamed, .Pe, .Qof, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .NunFinal],
    [.Kaf, .Lamed],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 60 ∧ verseTotal .Hebrew v2_95 = 2858 := ⟨rfl, rfl⟩

/-- Psalms 59:7 (Pym 27, 1131). -/
def v2_96 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Ayin, .Resh, .Bet],
    [.Yod, .He, .Mem, .Vav],
    [.Kaf, .Kaf, .Lamed, .Bet],
    [.Vav, .Yod, .Samekh, .Vav, .Bet, .Bet, .Vav],
    [.Ayin, .Yod, .Resh]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 27 ∧ verseTotal .Hebrew v2_96 = 1131 := ⟨rfl, rfl⟩

/-- Psalms 59:8 (Pym 35, 2694). -/
def v2_97 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Bet, .Yod, .Ayin, .Vav, .NunFinal],
    [.Bet, .Pe, .Yod, .He, .MemFinal],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Bet, .Shin, .Pe, .Tav, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Shin, .Mem, .Ayin]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 35 ∧ verseTotal .Hebrew v2_97 = 2694 := ⟨rfl, rfl⟩

/-- Psalms 59:9 (Pym 26, 1964). -/
def v2_98 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Het, .Qof],
    [.Lamed, .Mem, .Vav],
    [.Tav, .Lamed, .Ayin, .Gimel],
    [.Lamed, .Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 26 ∧ verseTotal .Hebrew v2_98 = 1964 := ⟨rfl, rfl⟩

/-- Psalms 59:10 (Pym 24, 1161). -/
def v2_99 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Shin, .Mem, .Resh, .He],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Shin, .Gimel, .Bet, .Yod]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 24 ∧ verseTotal .Hebrew v2_99 = 1161 := ⟨rfl, rfl⟩

/-- Psalms 59:11 (Pym 29, 1407). -/
def v2_100 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Yod, .Qof, .Dalet, .Mem, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Resh, .Alef, .Nun, .Yod],
    [.Bet, .Shin, .Resh, .Resh, .Yod]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 29 ∧ verseTotal .Hebrew v2_100 = 1407 := ⟨rfl, rfl⟩

/-- Psalms 59:12 (Pym 45, 2015). -/
def v2_101 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .He, .Resh, .Gimel, .MemFinal],
    [.Pe, .NunFinal],
    [.Yod, .Shin, .Kaf, .Het, .Vav],
    [.Ayin, .Mem, .Yod],
    [.He, .Nun, .Yod, .Ayin, .Mem, .Vav],
    [.Bet, .Het, .Yod, .Lamed, .KafFinal],
    [.Vav, .He, .Vav, .Resh, .Yod, .Dalet, .Mem, .Vav],
    [.Mem, .Gimel, .Nun, .Nun, .Vav],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 45 ∧ verseTotal .Hebrew v2_101 = 2015 := ⟨rfl, rfl⟩

/-- Psalms 59:13 (Pym 44, 2586). -/
def v2_102 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef, .Tav],
    [.Pe, .Yod, .Mem, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Pe, .Tav, .Yod, .Mem, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Bet, .Gimel, .Alef, .Vav, .Nun, .MemFinal],
    [.Vav, .Mem, .Alef, .Lamed, .He],
    [.Vav, .Mem, .Kaf, .Het, .Shin],
    [.Yod, .Samekh, .Pe, .Resh, .Vav]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 44 ∧ verseTotal .Hebrew v2_102 = 2586 := ⟨rfl, rfl⟩

/-- Psalms 59:14 (Pym 48, 1616). -/
def v2_103 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .He],
    [.Bet, .Het, .Mem, .He],
    [.Kaf, .Lamed, .He],
    [.Vav, .Alef, .Yod, .Nun, .Mem, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Shin, .Lamed],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef, .Pe, .Samekh, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 48 ∧ verseTotal .Hebrew v2_103 = 1616 := ⟨rfl, rfl⟩

/-- Psalms 59:15 (Pym 28, 1137). -/
def v2_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Ayin, .Resh, .Bet],
    [.Yod, .He, .Mem, .Vav],
    [.Kaf, .Kaf, .Lamed, .Bet],
    [.Vav, .Yod, .Samekh, .Vav, .Bet, .Bet, .Vav],
    [.Ayin, .Yod, .Resh]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 28 ∧ verseTotal .Hebrew v2_104 = 1137 := ⟨rfl, rfl⟩

/-- Psalms 59:16 (Pym 28, 895). -/
def v2_105 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Yod, .Nun, .Vav, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Vav, .Yod, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 28 ∧ verseTotal .Hebrew v2_105 = 895 := ⟨rfl, rfl⟩

/-- Psalms 59:17 (Pym 49, 2796). -/
def v2_106 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Shin, .Yod, .Resh],
    [.Ayin, .Zayin, .KafFinal],
    [.Vav, .Alef, .Resh, .Nun, .NunFinal],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .Tav],
    [.Mem, .Shin, .Gimel, .Bet],
    [.Lamed, .Yod],
    [.Vav, .Mem, .Nun, .Vav, .Samekh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh],
    [.Lamed, .Yod]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 49 ∧ verseTotal .Hebrew v2_106 = 2796 := ⟨rfl, rfl⟩

/-- Psalms 59:18 (Pym 32, 1000). -/
def v2_107 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Zayin, .Mem, .Resh, .He],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Shin, .Gimel, .Bet, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Het, .Samekh, .Dalet, .Yod]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 32 ∧ verseTotal .Hebrew v2_107 = 1000 := ⟨rfl, rfl⟩

/-- Psalms 60:1 (Pym 27, 2102). -/
def v2_108 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Shin, .Vav, .Shin, .NunFinal],
    [.Ayin, .Dalet, .Vav, .Tav],
    [.Mem, .Kaf, .Tav, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Lamed, .Mem, .Dalet]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 27 ∧ verseTotal .Hebrew v2_108 = 2102 := ⟨rfl, rfl⟩

/-- Psalms 60:2 (Pym 60, 4207). -/
def v2_109 : VerseOf .Hebrew := [
    [.Bet, .He, .Tsadi, .Vav, .Tav, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Nun, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Tsadi, .Vav, .Bet, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Mem, .Lamed, .Het],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 60 ∧ verseTotal .Hebrew v2_109 = 4207 := ⟨rfl, rfl⟩

/-- Psalms 60:3 (Pym 29, 2760). -/
def v2_110 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Nun, .Het, .Tav, .Nun, .Vav],
    [.Pe, .Resh, .Tsadi, .Tav, .Nun, .Vav],
    [.Alef, .Nun, .Pe, .Tav],
    [.Tav, .Shin, .Vav, .Bet, .Bet],
    [.Lamed, .Nun, .Vav]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 29 ∧ verseTotal .Hebrew v2_110 = 2760 := ⟨rfl, rfl⟩

/-- Psalms 60:4 (Pym 27, 2772). -/
def v2_111 : VerseOf .Hebrew := [
    [.He, .Resh, .Ayin, .Shin, .Tav, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Tsadi, .Mem, .Tav, .He],
    [.Resh, .Pe, .He],
    [.Shin, .Bet, .Resh, .Yod, .He],
    [.Kaf, .Yod],
    [.Mem, .Tet, .He]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 27 ∧ verseTotal .Hebrew v2_111 = 2772 := ⟨rfl, rfl⟩

/-- Psalms 60:5 (Pym 27, 2802). -/
def v2_112 : VerseOf .Hebrew := [
    [.He, .Resh, .Alef, .Yod, .Tav, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Qof, .Shin, .He],
    [.He, .Shin, .Qof, .Yod, .Tav, .Nun, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Tav, .Resh, .Ayin, .Lamed, .He]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 27 ∧ verseTotal .Hebrew v2_112 = 2802 := ⟨rfl, rfl⟩

/-- Psalms 60:6 (Pym 29, 2531). -/
def v2_113 : VerseOf .Hebrew := [
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Yod, .Resh, .Alef, .Yod, .KafFinal],
    [.Nun, .Samekh],
    [.Lamed, .He, .Tav, .Nun, .Vav, .Samekh, .Samekh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Qof, .Shin, .Tet],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 29 ∧ verseTotal .Hebrew v2_113 = 2531 := ⟨rfl, rfl⟩

/-- Psalms 60:7 (Pym 32, 1150). -/
def v2_114 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Het, .Lamed, .Tsadi, .Vav, .NunFinal],
    [.Yod, .Dalet, .Yod, .Dalet, .Yod, .KafFinal],
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Vav, .Ayin, .Nun, .Nun, .Vav]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 32 ∧ verseTotal .Hebrew v2_114 = 1150 := ⟨rfl, rfl⟩

/-- Psalms 60:8 (Pym 38, 2072). -/
def v2_115 : VerseOf .Hebrew := [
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
theorem v2_115_pair : verseCount .Hebrew v2_115 = 38 ∧ verseTotal .Hebrew v2_115 = 2072 := ⟨rfl, rfl⟩

/-- Psalms 60:9 (Pym 37, 1847). -/
def v2_116 : VerseOf .Hebrew := [
    [.Lamed, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Lamed, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Resh, .Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Het, .Qof, .Qof, .Yod]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 37 ∧ verseTotal .Hebrew v2_116 = 1847 := ⟨rfl, rfl⟩

/-- Psalms 60:10 (Pym 39, 2974). -/
def v2_117 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Alef, .Bet],
    [.Samekh, .Yod, .Resh],
    [.Resh, .Het, .Tsadi, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Alef, .Shin, .Lamed, .Yod, .KafFinal],
    [.Nun, .Ayin, .Lamed, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Pe, .Lamed, .Shin, .Tav],
    [.He, .Tav, .Resh, .Ayin, .Ayin, .Yod]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 39 ∧ verseTotal .Hebrew v2_117 = 2974 := ⟨rfl, rfl⟩

/-- Psalms 60:11 (Pym 26, 1061). -/
def v2_118 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Bet, .Lamed, .Nun, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Mem, .Yod],
    [.Nun, .Het, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 26 ∧ verseTotal .Hebrew v2_118 = 1061 := ⟨rfl, rfl⟩

/-- Psalms 60:12 (Pym 37, 2230). -/
def v2_119 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Nun, .Het, .Tav, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Bet, .Alef, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 37 ∧ verseTotal .Hebrew v2_119 = 2230 := ⟨rfl, rfl⟩

/-- Psalms 60:13 (Pym 25, 2639). -/
def v2_120 : VerseOf .Hebrew := [
    [.He, .Bet, .He],
    [.Lamed, .Nun, .Vav],
    [.Ayin, .Zayin, .Resh, .Tav],
    [.Mem, .Tsadi, .Resh],
    [.Vav, .Shin, .Vav, .Alef],
    [.Tav, .Shin, .Vav, .Ayin, .Tav],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 25 ∧ verseTotal .Hebrew v2_120 = 2639 := ⟨rfl, rfl⟩

/-- Psalms 60:14 (Pym 26, 1013). -/
def v2_121 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Ayin, .Shin, .He],
    [.Het, .Yod, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Bet, .Vav, .Samekh],
    [.Tsadi, .Resh, .Yod, .Nun, .Vav]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 26 ∧ verseTotal .Hebrew v2_121 = 1013 := ⟨rfl, rfl⟩

/-- Psalms 61:1 (Pym 16, 875). -/
def v2_122 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Nun, .Gimel, .Yod, .Nun, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 16 ∧ verseTotal .Hebrew v2_122 = 875 := ⟨rfl, rfl⟩

/-- Psalms 61:2 (Pym 24, 2503). -/
def v2_123 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Nun, .Tav, .Yod],
    [.He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Tav, .Pe, .Lamed, .Tav, .Yod]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 24 ∧ verseTotal .Hebrew v2_123 = 2503 := ⟨rfl, rfl⟩

/-- Psalms 61:3 (Pym 40, 2309). -/
def v2_124 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Qof, .Resh, .Alef],
    [.Bet, .Ayin, .Tet, .PeFinal],
    [.Lamed, .Bet, .Yod],
    [.Bet, .Tsadi, .Vav, .Resh],
    [.Yod, .Resh, .Vav, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Tav, .Nun, .Het, .Nun, .Yod]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 40 ∧ verseTotal .Hebrew v2_124 = 2309 := ⟨rfl, rfl⟩

/-- Psalms 61:4 (Pym 26, 961). -/
def v2_125 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .Tav],
    [.Mem, .Het, .Samekh, .He],
    [.Lamed, .Yod],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Zayin],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 26 ∧ verseTotal .Hebrew v2_125 = 961 := ⟨rfl, rfl⟩

/-- Psalms 61:5 (Pym 32, 1480). -/
def v2_126 : VerseOf .Hebrew := [
    [.Alef, .Gimel, .Vav, .Resh, .He],
    [.Bet, .Alef, .He, .Lamed, .KafFinal],
    [.Ayin, .Vav, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Samekh, .He],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Kaf, .Nun, .Pe, .Yod, .KafFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 32 ∧ verseTotal .Hebrew v2_126 = 1480 := ⟨rfl, rfl⟩

/-- Psalms 61:6 (Pym 33, 3967). -/
def v2_127 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Lamed, .Nun, .Dalet, .Resh, .Yod],
    [.Nun, .Tav, .Tav],
    [.Yod, .Resh, .Shin, .Tav],
    [.Yod, .Resh, .Alef, .Yod],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 33 ∧ verseTotal .Hebrew v2_127 = 3967 := ⟨rfl, rfl⟩

/-- Psalms 61:7 (Pym 31, 2158). -/
def v2_128 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Tav, .Vav, .Samekh, .Yod, .PeFinal],
    [.Shin, .Nun, .Vav, .Tav, .Yod, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Dalet, .Resh],
    [.Vav, .Dalet, .Resh]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 31 ∧ verseTotal .Hebrew v2_128 = 2158 := ⟨rfl, rfl⟩

/-- Psalms 61:8 (Pym 31, 1684). -/
def v2_129 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Mem, .NunFinal],
    [.Yod, .Nun, .Tsadi, .Resh, .He, .Vav]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 31 ∧ verseTotal .Hebrew v2_129 = 1684 := ⟨rfl, rfl⟩

/-- Psalms 61:9 (Pym 28, 1573). -/
def v2_130 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Alef, .Zayin, .Mem, .Resh, .He],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Ayin, .Dalet],
    [.Lamed, .Shin, .Lamed, .Mem, .Yod],
    [.Nun, .Dalet, .Resh, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 28 ∧ verseTotal .Hebrew v2_130 = 1573 := ⟨rfl, rfl⟩

/-- Psalms 62:1 (Pym 22, 1131). -/
def v2_131 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 22 ∧ verseTotal .Hebrew v2_131 = 1131 := ⟨rfl, rfl⟩

/-- Psalms 62:2 (Pym 28, 1575). -/
def v2_132 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Dalet, .Vav, .Mem, .Yod, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Yod]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 28 ∧ verseTotal .Hebrew v2_132 = 1575 := ⟨rfl, rfl⟩

/-- Psalms 62:3 (Pym 30, 1790). -/
def v2_133 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.He, .Vav, .Alef],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Vav, .Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Mem, .Shin, .Gimel, .Bet, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Vav, .Tet],
    [.Resh, .Bet, .He]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 30 ∧ verseTotal .Hebrew v2_133 = 1790 := ⟨rfl, rfl⟩

/-- Psalms 62:4 (Pym 42, 3222). -/
def v2_134 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Tav, .He, .Vav, .Tav, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Tav, .Resh, .Tsadi, .Het, .Vav],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Kaf, .Qof, .Yod, .Resh],
    [.Nun, .Tet, .Vav, .Yod],
    [.Gimel, .Dalet, .Resh],
    [.He, .Dalet, .Het, .Vav, .Yod, .He]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 42 ∧ verseTotal .Hebrew v2_134 = 3222 := ⟨rfl, rfl⟩

/-- Psalms 62:5 (Pym 46, 2293). -/
def v2_135 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Mem, .Shin, .Alef, .Tav, .Vav],
    [.Yod, .Ayin, .Tsadi, .Vav],
    [.Lamed, .He, .Dalet, .Yod, .Het],
    [.Yod, .Resh, .Tsadi, .Vav],
    [.Kaf, .Zayin, .Bet],
    [.Bet, .Pe, .Yod, .Vav],
    [.Yod, .Bet, .Resh, .Kaf, .Vav],
    [.Vav, .Bet, .Qof, .Resh, .Bet, .MemFinal],
    [.Yod, .Qof, .Lamed, .Lamed, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 46 ∧ verseTotal .Hebrew v2_135 = 2293 := ⟨rfl, rfl⟩

/-- Psalms 62:6 (Pym 27, 1719). -/
def v2_136 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Dalet, .Vav, .Mem, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Mem, .Nun, .Vav],
    [.Tav, .Qof, .Vav, .Tav, .Yod]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 27 ∧ verseTotal .Hebrew v2_136 = 1719 := ⟨rfl, rfl⟩

/-- Psalms 62:7 (Pym 27, 1583). -/
def v2_137 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.He, .Vav, .Alef],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Vav, .Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Mem, .Shin, .Gimel, .Bet, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Vav, .Tet]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 27 ∧ verseTotal .Hebrew v2_137 = 1583 := ⟨rfl, rfl⟩

/-- Psalms 62:8 (Pym 33, 1213). -/
def v2_138 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Tsadi, .Vav, .Resh],
    [.Ayin, .Zayin, .Yod],
    [.Mem, .Het, .Samekh, .Yod],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 33 ∧ verseTotal .Hebrew v2_138 = 1213 := ⟨rfl, rfl⟩

/-- Psalms 62:9 (Pym 42, 1721). -/
def v2_139 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Het, .Vav],
    [.Bet, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Ayin, .MemFinal],
    [.Shin, .Pe, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Het, .Samekh, .He],
    [.Lamed, .Nun, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 42 ∧ verseTotal .Hebrew v2_139 = 1721 := ⟨rfl, rfl⟩

/-- Psalms 62:10 (Pym 42, 1402). -/
def v2_140 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.He, .Bet, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Zayin, .Bet],
    [.Bet, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Bet, .Mem, .Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Mem, .He],
    [.Mem, .He, .Bet, .Lamed],
    [.Yod, .Het, .Dalet]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 42 ∧ verseTotal .Hebrew v2_140 = 1402 := ⟨rfl, rfl⟩

/-- Psalms 62:11 (Pym 41, 2775). -/
def v2_141 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Bet, .Tet, .Het, .Vav],
    [.Bet, .Ayin, .Shin, .Qof],
    [.Vav, .Bet, .Gimel, .Zayin, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .He, .Bet, .Lamed, .Vav],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .Nun, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Yod, .Tav, .Vav],
    [.Lamed, .Bet]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 41 ∧ verseTotal .Hebrew v2_141 = 2775 := ⟨rfl, rfl⟩

/-- Psalms 62:12 (Pym 32, 2507). -/
def v2_142 : VerseOf .Hebrew := [
    [.Alef, .Het, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Zayin, .Vav],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Zayin],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 32 ∧ verseTotal .Hebrew v2_142 = 2507 := ⟨rfl, rfl⟩

/-- Psalms 62:13 (Pym 29, 2181). -/
def v2_143 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Mem, .Ayin, .Shin, .He, .Vav]
  ]
theorem v2_143_pair : verseCount .Hebrew v2_143 = 29 ∧ verseTotal .Hebrew v2_143 = 2181 := ⟨rfl, rfl⟩

/-- Psalms 63:1 (Pym 25, 1044). -/
def v2_144 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .He, .Yod, .Vav, .Tav, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_144_pair : verseCount .Hebrew v2_144 = 25 ∧ verseTotal .Hebrew v2_144 = 1044 := ⟨rfl, rfl⟩

/-- Psalms 63:2 (Pym 52, 3011). -/
def v2_145 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Shin, .Het, .Resh, .KafFinal],
    [.Tsadi, .Mem, .Alef, .He],
    [.Lamed, .KafFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Mem, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Shin, .Resh, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Yod, .He],
    [.Vav, .Ayin, .Yod, .PeFinal],
    [.Bet, .Lamed, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v2_145_pair : verseCount .Hebrew v2_145 = 52 ∧ verseTotal .Hebrew v2_145 = 3011 := ⟨rfl, rfl⟩

/-- Psalms 63:3 (Pym 26, 1723). -/
def v2_146 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Het, .Zayin, .Yod, .Tav, .Yod, .KafFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Ayin, .Zayin, .KafFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet, .KafFinal]
  ]
theorem v2_146_pair : verseCount .Hebrew v2_146 = 26 ∧ verseTotal .Hebrew v2_146 = 1723 := ⟨rfl, rfl⟩

/-- Psalms 63:4 (Pym 25, 1433). -/
def v2_147 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Mem, .Het, .Yod, .Yod, .MemFinal],
    [.Shin, .Pe, .Tav, .Yod],
    [.Yod, .Shin, .Bet, .Het, .Vav, .Nun, .KafFinal]
  ]
theorem v2_147_pair : verseCount .Hebrew v2_147 = 25 ∧ verseTotal .Hebrew v2_147 = 1433 := ⟨rfl, rfl⟩

/-- Psalms 63:5 (Pym 21, 1117). -/
def v2_148 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Alef, .Bet, .Resh, .Kaf, .KafFinal],
    [.Bet, .Het, .Yod, .Yod],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Alef, .Shin, .Alef],
    [.Kaf, .Pe, .Yod]
  ]
theorem v2_148_pair : verseCount .Hebrew v2_148 = 21 ∧ verseTotal .Hebrew v2_148 = 1117 := ⟨rfl, rfl⟩

/-- Psalms 63:6 (Pym 34, 3345). -/
def v2_149 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Vav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Shin, .NunFinal],
    [.Tav, .Shin, .Bet, .Ayin],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Shin, .Pe, .Tav, .Yod],
    [.Resh, .Nun, .Nun, .Vav, .Tav],
    [.Yod, .He, .Lamed, .Lamed],
    [.Pe, .Yod]
  ]
theorem v2_149_pair : verseCount .Hebrew v2_149 = 34 ∧ verseTotal .Hebrew v2_149 = 3345 := ⟨rfl, rfl⟩

/-- Psalms 63:7 (Pym 28, 1969). -/
def v2_150 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Zayin, .Kaf, .Resh, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Tsadi, .Vav, .Ayin, .Yod],
    [.Bet, .Alef, .Shin, .Mem, .Resh, .Vav, .Tav],
    [.Alef, .He, .Gimel, .He],
    [.Bet, .KafFinal]
  ]
theorem v2_150_pair : verseCount .Hebrew v2_150 = 28 ∧ verseTotal .Hebrew v2_150 = 1969 := ⟨rfl, rfl⟩

/-- Psalms 63:8 (Pym 26, 1786). -/
def v2_151 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .Tav],
    [.Ayin, .Zayin, .Resh, .Tav, .He],
    [.Lamed, .Yod],
    [.Vav, .Bet, .Tsadi, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod, .KafFinal],
    [.Alef, .Resh, .Nun, .NunFinal]
  ]
theorem v2_151_pair : verseCount .Hebrew v2_151 = 26 ∧ verseTotal .Hebrew v2_151 = 1786 := ⟨rfl, rfl⟩

/-- Psalms 63:9 (Pym 24, 1397). -/
def v2_152 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Qof, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Bet, .Yod],
    [.Tav, .Mem, .Kaf, .He],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal]
  ]
theorem v2_152_pair : verseCount .Hebrew v2_152 = 24 ∧ verseTotal .Hebrew v2_152 = 1397 := ⟨rfl, rfl⟩

/-- Psalms 63:10 (Pym 33, 2797). -/
def v2_153 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Lamed, .Shin, .Vav, .Alef, .He],
    [.Yod, .Bet, .Qof, .Shin, .Vav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Tav, .Het, .Tav, .Yod, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_153_pair : verseCount .Hebrew v2_153 = 33 ∧ verseTotal .Hebrew v2_153 = 2797 := ⟨rfl, rfl⟩

/-- Psalms 63:11 (Pym 26, 1539). -/
def v2_154 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Yod, .Resh, .He, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Het, .Resh, .Bet],
    [.Mem, .Nun, .Tav],
    [.Shin, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v2_154_pair : verseCount .Hebrew v2_154 = 26 ∧ verseTotal .Hebrew v2_154 = 1539 := ⟨rfl, rfl⟩

/-- Psalms 63:12 (Pym 45, 2739). -/
def v2_155 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Tav, .He, .Lamed, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Bet, .Ayin],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Samekh, .Kaf, .Resh],
    [.Pe, .Yod],
    [.Dalet, .Vav, .Bet, .Resh, .Yod],
    [.Shin, .Qof, .Resh]
  ]
theorem v2_155_pair : verseCount .Hebrew v2_155 = 45 ∧ verseTotal .Hebrew v2_155 = 2739 := ⟨rfl, rfl⟩

/-- Psalms 64:1 (Pym 14, 555). -/
def v2_156 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v2_156_pair : verseCount .Hebrew v2_156 = 14 ∧ verseTotal .Hebrew v2_156 = 555 := ⟨rfl, rfl⟩

/-- Psalms 64:2 (Pym 31, 1841). -/
def v2_157 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Bet, .Shin, .Yod, .Het, .Yod],
    [.Mem, .Pe, .Het, .Dalet],
    [.Alef, .Vav, .Yod, .Bet],
    [.Tav, .Tsadi, .Resh],
    [.Het, .Yod, .Yod]
  ]
theorem v2_157_pair : verseCount .Hebrew v2_157 = 31 ∧ verseTotal .Hebrew v2_157 = 1841 := ⟨rfl, rfl⟩

/-- Psalms 64:3 (Pym 28, 2790). -/
def v2_158 : VerseOf .Hebrew := [
    [.Tav, .Samekh, .Tav, .Yod, .Resh, .Nun, .Yod],
    [.Mem, .Samekh, .Vav, .Dalet],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Mem, .Resh, .Gimel, .Shin, .Tav],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v2_158_pair : verseCount .Hebrew v2_158 = 28 ∧ verseTotal .Hebrew v2_158 = 2790 := ⟨rfl, rfl⟩

/-- Psalms 64:4 (Pym 28, 2377). -/
def v2_159 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Shin, .Nun, .Nun, .Vav],
    [.Kaf, .Het, .Resh, .Bet],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Het, .Tsadi, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Resh]
  ]
theorem v2_159_pair : verseCount .Hebrew v2_159 = 28 ∧ verseTotal .Hebrew v2_159 = 2377 := ⟨rfl, rfl⟩

/-- Psalms 64:5 (Pym 30, 2844). -/
def v2_160 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Resh, .Vav, .Tav],
    [.Bet, .Mem, .Samekh, .Tav, .Resh, .Yod, .MemFinal],
    [.Tav, .MemFinal],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Yod, .Resh, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Yod, .Resh, .Alef, .Vav]
  ]
theorem v2_160_pair : verseCount .Hebrew v2_160 = 30 ∧ verseTotal .Hebrew v2_160 = 2844 := ⟨rfl, rfl⟩

/-- Psalms 64:6 (Pym 42, 2259). -/
def v2_161 : VerseOf .Hebrew := [
    [.Yod, .Het, .Zayin, .Qof, .Vav],
    [.Lamed, .Mem, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Resh, .Ayin],
    [.Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Tet, .Mem, .Vav, .NunFinal],
    [.Mem, .Vav, .Qof, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.Mem, .Yod],
    [.Yod, .Resh, .Alef, .He],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_161_pair : verseCount .Hebrew v2_161 = 42 ∧ verseTotal .Hebrew v2_161 = 2259 := ⟨rfl, rfl⟩

/-- Psalms 64:7 (Pym 33, 3089). -/
def v2_162 : VerseOf .Hebrew := [
    [.Yod, .Het, .Pe, .Shin, .Vav],
    [.Ayin, .Vav, .Lamed, .Tav],
    [.Tav, .Mem, .Nun, .Vav],
    [.Het, .Pe, .Shin],
    [.Mem, .Het, .Pe, .Shin],
    [.Vav, .Qof, .Resh, .Bet],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Bet],
    [.Ayin, .Mem, .Qof]
  ]
theorem v2_162_pair : verseCount .Hebrew v2_162 = 33 ∧ verseTotal .Hebrew v2_162 = 3089 := ⟨rfl, rfl⟩

/-- Psalms 64:8 (Pym 24, 1494). -/
def v2_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .TsadiFinal],
    [.Pe, .Tav, .Alef, .Vav, .MemFinal],
    [.He, .Yod, .Vav],
    [.Mem, .Kaf, .Vav, .Tav, .MemFinal]
  ]
theorem v2_163_pair : verseCount .Hebrew v2_163 = 24 ∧ verseTotal .Hebrew v2_163 = 1494 := ⟨rfl, rfl⟩

/-- Psalms 64:9 (Pym 32, 1747). -/
def v2_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Shin, .Yod, .Lamed, .Vav, .He, .Vav],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Yod, .Tav, .Nun, .Dalet, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .He],
    [.Bet, .MemFinal]
  ]
theorem v2_164_pair : verseCount .Hebrew v2_164 = 32 ∧ verseTotal .Hebrew v2_164 = 1747 := ⟨rfl, rfl⟩

/-- Psalms 64:10 (Pym 37, 1431). -/
def v2_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Pe, .Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Shin, .He, .Vav],
    [.He, .Shin, .Kaf, .Yod, .Lamed, .Vav]
  ]
theorem v2_165_pair : verseCount .Hebrew v2_165 = 37 ∧ verseTotal .Hebrew v2_165 = 1431 := ⟨rfl, rfl⟩

/-- Psalms 64:11 (Pym 34, 1766). -/
def v2_166 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Het],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Het, .Samekh, .He],
    [.Bet, .Vav],
    [.Vav, .Yod, .Tav, .He, .Lamed, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Yod],
    [.Lamed, .Bet]
  ]
theorem v2_166_pair : verseCount .Hebrew v2_166 = 34 ∧ verseTotal .Hebrew v2_166 = 1766 := ⟨rfl, rfl⟩

/-- Psalms 65:1 (Pym 17, 1065). -/
def v2_167 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Shin, .Yod, .Resh]
  ]
theorem v2_167_pair : verseCount .Hebrew v2_167 = 17 ∧ verseTotal .Hebrew v2_167 = 1065 := ⟨rfl, rfl⟩

/-- Psalms 65:2 (Pym 30, 1483). -/
def v2_168 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Dalet, .Mem, .Yod, .He],
    [.Tav, .He, .Lamed, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Lamed, .KafFinal],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Nun, .Dalet, .Resh]
  ]
theorem v2_168_pair : verseCount .Hebrew v2_168 = 30 ∧ verseTotal .Hebrew v2_168 = 1483 := ⟨rfl, rfl⟩

/-- Psalms 65:3 (Pym 20, 1600). -/
def v2_169 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Tav, .Pe, .Lamed, .He],
    [.Ayin, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Yod, .Bet, .Alef, .Vav]
  ]
theorem v2_169_pair : verseCount .Hebrew v2_169 = 20 ∧ verseTotal .Hebrew v2_169 = 1600 := ⟨rfl, rfl⟩

/-- Psalms 65:4 (Pym 29, 2715). -/
def v2_170 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Vav, .Nun, .Tav],
    [.Gimel, .Bet, .Resh, .Vav],
    [.Mem, .Nun, .Yod],
    [.Pe, .Shin, .Ayin, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Tav, .Kaf, .Pe, .Resh, .MemFinal]
  ]
theorem v2_170_pair : verseCount .Hebrew v2_170 = 29 ∧ verseTotal .Hebrew v2_170 = 2715 := ⟨rfl, rfl⟩

/-- Psalms 65:5 (Pym 43, 3904). -/
def v2_171 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Tav, .Bet, .Het, .Resh],
    [.Vav, .Tav, .Qof, .Resh, .Bet],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Het, .Tsadi, .Resh, .Yod, .KafFinal],
    [.Nun, .Shin, .Bet, .Ayin, .He],
    [.Bet, .Tet, .Vav, .Bet],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Qof, .Dalet, .Shin],
    [.He, .Yod, .Kaf, .Lamed, .KafFinal]
  ]
theorem v2_171_pair : verseCount .Hebrew v2_171 = 43 ∧ verseTotal .Hebrew v2_171 = 3904 := ⟨rfl, rfl⟩

/-- Psalms 65:6 (Pym 45, 2937). -/
def v2_172 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Tav, .Ayin, .Nun, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Nun, .Vav],
    [.Mem, .Bet, .Tet, .Het],
    [.Kaf, .Lamed],
    [.Qof, .Tsadi, .Vav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .MemFinal],
    [.Resh, .Het, .Qof, .Yod, .MemFinal]
  ]
theorem v2_172_pair : verseCount .Hebrew v2_172 = 45 ∧ verseTotal .Hebrew v2_172 = 2937 := ⟨rfl, rfl⟩

/-- Psalms 65:7 (Pym 22, 887). -/
def v2_173 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Yod, .NunFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Het, .Vav],
    [.Nun, .Alef, .Zayin, .Resh],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .He]
  ]
theorem v2_173_pair : verseCount .Hebrew v2_173 = 22 ∧ verseTotal .Hebrew v2_173 = 887 := ⟨rfl, rfl⟩

/-- Psalms 65:8 (Pym 32, 1490). -/
def v2_174 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Bet, .Yod, .Het],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .He, .Mem, .Vav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v2_174_pair : verseCount .Hebrew v2_174 = 32 ∧ verseTotal .Hebrew v2_174 = 1490 := ⟨rfl, rfl⟩

/-- Psalms 65:9 (Pym 38, 3465). -/
def v2_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.Mem, .Alef, .Vav, .Tav, .Tav, .Yod, .KafFinal],
    [.Mem, .Vav, .Tsadi, .Alef, .Yod],
    [.Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Resh, .Bet],
    [.Tav, .Resh, .Nun, .Yod, .NunFinal]
  ]
theorem v2_175_pair : verseCount .Hebrew v2_175 = 38 ∧ verseTotal .Hebrew v2_175 = 3465 := ⟨rfl, rfl⟩

/-- Psalms 65:10 (Pym 54, 4940). -/
def v2_176 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Dalet, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Shin, .Qof, .Qof, .He],
    [.Resh, .Bet, .Tav],
    [.Tav, .Ayin, .Shin, .Resh, .Nun, .He],
    [.Pe, .Lamed, .Gimel],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Kaf, .Yod, .NunFinal],
    [.Dalet, .Gimel, .Nun, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Tav, .Kaf, .Yod, .Nun, .He]
  ]
theorem v2_176_pair : verseCount .Hebrew v2_176 = 54 ∧ verseTotal .Hebrew v2_176 = 4940 := ⟨rfl, rfl⟩

/-- Psalms 65:11 (Pym 38, 2718). -/
def v2_177 : VerseOf .Hebrew := [
    [.Tav, .Lamed, .Mem, .Yod, .He],
    [.Resh, .Vav, .He],
    [.Nun, .Het, .Tav],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod, .He],
    [.Bet, .Resh, .Bet, .Yod, .Bet, .Yod, .MemFinal],
    [.Tav, .Mem, .Gimel, .Gimel, .Nun, .He],
    [.Tsadi, .Mem, .Het, .He],
    [.Tav, .Bet, .Resh, .KafFinal]
  ]
theorem v2_177_pair : verseCount .Hebrew v2_177 = 38 ∧ verseTotal .Hebrew v2_177 = 2718 := ⟨rfl, rfl⟩

/-- Psalms 65:12 (Pym 28, 2815). -/
def v2_178 : VerseOf .Hebrew := [
    [.Ayin, .Tet, .Resh, .Tav],
    [.Shin, .Nun, .Tav],
    [.Tet, .Vav, .Bet, .Tav, .KafFinal],
    [.Vav, .Mem, .Ayin, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Yod, .Resh, .Ayin, .Pe, .Vav, .NunFinal],
    [.Dalet, .Shin, .NunFinal]
  ]
theorem v2_178_pair : verseCount .Hebrew v2_178 = 28 ∧ verseTotal .Hebrew v2_178 = 2815 := ⟨rfl, rfl⟩

/-- Psalms 65:13 (Pym 28, 2265). -/
def v2_179 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Ayin, .Pe, .Vav],
    [.Nun, .Alef, .Vav, .Tav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Gimel, .Yod, .Lamed],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Tav, .Het, .Gimel, .Resh, .Nun, .He]
  ]
theorem v2_179_pair : verseCount .Hebrew v2_179 = 28 ∧ verseTotal .Hebrew v2_179 = 2265 := ⟨rfl, rfl⟩

/-- Psalms 65:14 (Pym 39, 2766). -/
def v2_180 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Shin, .Vav],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.Yod, .Ayin, .Tet, .Pe, .Vav],
    [.Bet, .Resh],
    [.Yod, .Tav, .Resh, .Vav, .Ayin, .Ayin, .Vav],
    [.Alef, .PeFinal],
    [.Yod, .Shin, .Yod, .Resh, .Vav]
  ]
theorem v2_180_pair : verseCount .Hebrew v2_180 = 39 ∧ verseTotal .Hebrew v2_180 = 2766 := ⟨rfl, rfl⟩

/-- Psalms 66:1 (Pym 30, 1774). -/
def v2_181 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Shin, .Yod, .Resh],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_181_pair : verseCount .Hebrew v2_181 = 30 ∧ verseTotal .Hebrew v2_181 = 1774 := ⟨rfl, rfl⟩

/-- Psalms 66:2 (Pym 24, 1860). -/
def v2_182 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .Resh, .Vav],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Shin, .Mem, .Vav],
    [.Shin, .Yod, .Mem, .Vav],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Tav, .He, .Lamed, .Tav, .Vav]
  ]
theorem v2_182_pair : verseCount .Hebrew v2_182 = 24 ∧ verseTotal .Hebrew v2_182 = 1860 := ⟨rfl, rfl⟩

/-- Psalms 66:3 (Pym 39, 1843). -/
def v2_183 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .He],
    [.Nun, .Vav, .Resh, .Alef],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Bet, .Resh, .Bet],
    [.Ayin, .Zayin, .KafFinal],
    [.Yod, .Kaf, .Het, .Shin, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal]
  ]
theorem v2_183_pair : verseCount .Hebrew v2_183 = 39 ∧ verseTotal .Hebrew v2_183 = 1843 := ⟨rfl, rfl⟩

/-- Psalms 66:4 (Pym 33, 2163). -/
def v2_184 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .KafFinal],
    [.Yod, .Zayin, .Mem, .Resh, .Vav],
    [.Shin, .Mem, .KafFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_184_pair : verseCount .Hebrew v2_184 = 33 ∧ verseTotal .Hebrew v2_184 = 2163 := ⟨rfl, rfl⟩

/-- Psalms 66:5 (Pym 35, 1590). -/
def v2_185 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Mem, .Pe, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v2_185_pair : verseCount .Hebrew v2_185 = 35 ∧ verseTotal .Hebrew v2_185 = 1590 := ⟨rfl, rfl⟩

/-- Psalms 66:6 (Pym 32, 2033). -/
def v2_186 : VerseOf .Hebrew := [
    [.He, .Pe, .KafFinal],
    [.Yod, .MemFinal],
    [.Lamed, .Yod, .Bet, .Shin, .He],
    [.Bet, .Nun, .He, .Resh],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Resh, .Gimel, .Lamed],
    [.Shin, .MemFinal],
    [.Nun, .Shin, .Mem, .Het, .He],
    [.Bet, .Vav]
  ]
theorem v2_186_pair : verseCount .Hebrew v2_186 = 32 ∧ verseTotal .Hebrew v2_186 = 2033 := ⟨rfl, rfl⟩

/-- Psalms 66:7 (Pym 50, 2966). -/
def v2_187 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Lamed],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Tav, .Tsadi, .Pe, .Yod, .Nun, .He],
    [.He, .Samekh, .Vav, .Resh, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Yod, .Mem, .Vav],
    [.Lamed, .Mem, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_187_pair : verseCount .Hebrew v2_187 = 50 ∧ verseTotal .Hebrew v2_187 = 2966 := ⟨rfl, rfl⟩

/-- Psalms 66:8 (Pym 29, 1904). -/
def v2_188 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Tav, .He, .Lamed, .Tav, .Vav]
  ]
theorem v2_188_pair : verseCount .Hebrew v2_188 = 29 ∧ verseTotal .Hebrew v2_188 = 1904 := ⟨rfl, rfl⟩

/-- Psalms 66:9 (Pym 28, 1812). -/
def v2_189 : VerseOf .Hebrew := [
    [.He, .Shin, .MemFinal],
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.Bet, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Mem, .Vav, .Tet],
    [.Resh, .Gimel, .Lamed, .Nun, .Vav]
  ]
theorem v2_189_pair : verseCount .Hebrew v2_189 = 28 ∧ verseTotal .Hebrew v2_189 = 1812 := ⟨rfl, rfl⟩

/-- Psalms 66:10 (Pym 26, 2008). -/
def v2_190 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Het, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Resh, .Pe, .Tav, .Nun, .Vav],
    [.Kaf, .Tsadi, .Resh, .PeFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v2_190_pair : verseCount .Hebrew v2_190 = 26 ∧ verseTotal .Hebrew v2_190 = 2008 := ⟨rfl, rfl⟩

/-- Psalms 66:11 (Pym 27, 2130). -/
def v2_191 : VerseOf .Hebrew := [
    [.He, .Bet, .Alef, .Tav, .Nun, .Vav],
    [.Bet, .Mem, .Tsadi, .Vav, .Dalet, .He],
    [.Shin, .Mem, .Tav],
    [.Mem, .Vav, .Ayin, .Qof, .He],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v2_191_pair : verseCount .Hebrew v2_191 = 27 ∧ verseTotal .Hebrew v2_191 = 2130 := ⟨rfl, rfl⟩

/-- Psalms 66:12 (Pym 40, 2851). -/
def v2_192 : VerseOf .Hebrew := [
    [.He, .Resh, .Kaf, .Bet, .Tav],
    [.Alef, .Nun, .Vav, .Shin],
    [.Lamed, .Resh, .Alef, .Shin, .Nun, .Vav],
    [.Bet, .Alef, .Nun, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Vav],
    [.Lamed, .Resh, .Vav, .Yod, .He]
  ]
theorem v2_192_pair : verseCount .Hebrew v2_192 = 40 ∧ verseTotal .Hebrew v2_192 = 2851 := ⟨rfl, rfl⟩

/-- Psalms 66:13 (Pym 24, 1641). -/
def v2_193 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Vav, .Alef],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Bet, .Ayin, .Vav, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Lamed, .MemFinal],
    [.Lamed, .KafFinal],
    [.Nun, .Dalet, .Resh, .Yod]
  ]
theorem v2_193_pair : verseCount .Hebrew v2_193 = 24 ∧ verseTotal .Hebrew v2_193 = 1641 := ⟨rfl, rfl⟩

/-- Psalms 66:14 (Pym 21, 2101). -/
def v2_194 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Pe, .Tsadi, .Vav],
    [.Shin, .Pe, .Tav, .Yod],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Pe, .Yod],
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .Yod]
  ]
theorem v2_194_pair : verseCount .Hebrew v2_194 = 21 ∧ verseTotal .Hebrew v2_194 = 2101 := ⟨rfl, rfl⟩

/-- Psalms 66:15 (Pym 43, 3083). -/
def v2_195 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .Het, .Yod, .MemFinal],
    [.Alef, .Ayin, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.Qof, .Tet, .Resh, .Tav],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Bet, .Qof, .Resh],
    [.Ayin, .MemFinal],
    [.Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_195_pair : verseCount .Hebrew v2_195 = 43 ∧ verseTotal .Hebrew v2_195 = 3083 := ⟨rfl, rfl⟩

/-- Psalms 66:16 (Pym 35, 2527). -/
def v2_196 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Alef, .Samekh, .Pe, .Resh, .He],
    [.Kaf, .Lamed],
    [.Yod, .Resh, .Alef, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Nun, .Pe, .Shin, .Yod]
  ]
theorem v2_196_pair : verseCount .Hebrew v2_196 = 35 ∧ verseTotal .Hebrew v2_196 = 2527 := ⟨rfl, rfl⟩

/-- Psalms 66:17 (Pym 24, 2344). -/
def v2_197 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .Vav],
    [.Pe, .Yod],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Resh, .Vav, .Mem, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Lamed, .Shin, .Vav, .Nun, .Yod]
  ]
theorem v2_197_pair : verseCount .Hebrew v2_197 = 24 ∧ verseTotal .Hebrew v2_197 = 2344 := ⟨rfl, rfl⟩

/-- Psalms 66:18 (Pym 24, 1279). -/
def v2_198 : VerseOf .Hebrew := [
    [.Alef, .Vav, .NunFinal],
    [.Alef, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v2_198_pair : verseCount .Hebrew v2_198 = 24 ∧ verseTotal .Hebrew v2_198 = 1279 := ⟨rfl, rfl⟩

/-- Psalms 66:19 (Pym 25, 2042). -/
def v2_199 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Qof, .Shin, .Yod, .Bet],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Tav, .Pe, .Lamed, .Tav, .Yod]
  ]
theorem v2_199_pair : verseCount .Hebrew v2_199 = 25 ∧ verseTotal .Hebrew v2_199 = 2042 := ⟨rfl, rfl⟩

/-- Psalms 66:20 (Pym 32, 2576). -/
def v2_200 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Samekh, .Yod, .Resh],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .Het, .Samekh, .Dalet, .Vav],
    [.Mem, .Alef, .Tav, .Yod]
  ]
theorem v2_200_pair : verseCount .Hebrew v2_200 = 32 ∧ verseTotal .Hebrew v2_200 = 2576 := ⟨rfl, rfl⟩

/-- Psalms 67:1 (Pym 19, 1536). -/
def v2_201 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Bet, .Nun, .Gimel, .Yod, .Nun, .Tav],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Shin, .Yod, .Resh]
  ]
theorem v2_201_pair : verseCount .Hebrew v2_201 = 19 ∧ verseTotal .Hebrew v2_201 = 1536 := ⟨rfl, rfl⟩

/-- Psalms 67:2 (Pym 31, 1413). -/
def v2_202 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Het, .Nun, .Nun, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Nun, .Vav],
    [.Yod, .Alef, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_202_pair : verseCount .Hebrew v2_202 = 31 ∧ verseTotal .Hebrew v2_202 = 1413 := ⟨rfl, rfl⟩

/-- Psalms 67:3 (Pym 25, 1958). -/
def v2_203 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal]
  ]
theorem v2_203_pair : verseCount .Hebrew v2_203 = 25 ∧ verseTotal .Hebrew v2_203 = 1958 := ⟨rfl, rfl⟩

/-- Psalms 67:4 (Pym 26, 588). -/
def v2_204 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Vav, .Dalet, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v2_204_pair : verseCount .Hebrew v2_204 = 26 ∧ verseTotal .Hebrew v2_204 = 588 := ⟨rfl, rfl⟩

/-- Psalms 67:5 (Pym 48, 3355). -/
def v2_205 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Vav, .Yod, .Resh, .Nun, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Pe, .Tet],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Mem, .Yod, .Shin, .Vav, .Resh],
    [.Vav, .Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Nun, .Het, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_205_pair : verseCount .Hebrew v2_205 = 48 ∧ verseTotal .Hebrew v2_205 = 3355 := ⟨rfl, rfl⟩

/-- Psalms 67:6 (Pym 26, 588). -/
def v2_206 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Vav, .Dalet, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v2_206_pair : verseCount .Hebrew v2_206 = 26 ∧ verseTotal .Hebrew v2_206 = 588 := ⟨rfl, rfl⟩

/-- Psalms 67:7 (Pym 29, 1325). -/
def v2_207 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Tav, .Nun, .He],
    [.Yod, .Bet, .Vav, .Lamed, .He],
    [.Yod, .Bet, .Resh, .Kaf, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v2_207_pair : verseCount .Hebrew v2_207 = 29 ∧ verseTotal .Hebrew v2_207 = 1325 := ⟨rfl, rfl⟩

/-- Psalms 67:8 (Pym 29, 1506). -/
def v2_208 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Resh, .Kaf, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v2_208_pair : verseCount .Hebrew v2_208 = 29 ∧ verseTotal .Hebrew v2_208 = 1506 := ⟨rfl, rfl⟩

/-- Psalms 68:1 (Pym 17, 1065). -/
def v2_209 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Shin, .Yod, .Resh]
  ]
theorem v2_209_pair : verseCount .Hebrew v2_209 = 17 ∧ verseTotal .Hebrew v2_209 = 1065 := ⟨rfl, rfl⟩

/-- Psalms 68:2 (Pym 37, 1200). -/
def v2_210 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Pe, .Vav, .Tsadi, .Vav],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Nun, .Vav, .Samekh, .Vav],
    [.Mem, .Shin, .Nun, .Alef, .Yod, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v2_210_pair : verseCount .Hebrew v2_210 = 37 ∧ verseTotal .Hebrew v2_210 = 1200 := ⟨rfl, rfl⟩

/-- Psalms 68:3 (Pym 45, 2691). -/
def v2_211 : VerseOf .Hebrew := [
    [.Kaf, .He, .Nun, .Dalet, .PeFinal],
    [.Ayin, .Shin, .NunFinal],
    [.Tav, .Nun, .Dalet, .PeFinal],
    [.Kaf, .He, .Mem, .Samekh],
    [.Dalet, .Vav, .Nun, .Gimel],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Shin],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_211_pair : verseCount .Hebrew v2_211 = 45 ∧ verseTotal .Hebrew v2_211 = 2691 := ⟨rfl, rfl⟩

/-- Psalms 68:4 (Pym 37, 2073). -/
def v2_212 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Yod, .Ayin, .Lamed, .Tsadi, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Shin, .Vav],
    [.Bet, .Shin, .Mem, .Het, .He]
  ]
theorem v2_212_pair : verseCount .Hebrew v2_212 = 37 ∧ verseTotal .Hebrew v2_212 = 2073 := ⟨rfl, rfl⟩

/-- Psalms 68:5 (Pym 46, 2917). -/
def v2_213 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Shin, .Mem, .Vav],
    [.Samekh, .Lamed, .Vav],
    [.Lamed, .Resh, .Kaf, .Bet],
    [.Bet, .Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Bet, .Yod, .He],
    [.Shin, .Mem, .Vav],
    [.Vav, .Ayin, .Lamed, .Zayin, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v2_213_pair : verseCount .Hebrew v2_213 = 46 ∧ verseTotal .Hebrew v2_213 = 2917 := ⟨rfl, rfl⟩

/-- Psalms 68:6 (Pym 33, 1780). -/
def v2_214 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod],
    [.Yod, .Tav, .Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Dalet, .Yod, .NunFinal],
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Mem, .Ayin, .Vav, .NunFinal],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v2_214_pair : verseCount .Hebrew v2_214 = 33 ∧ verseTotal .Hebrew v2_214 = 1780 := ⟨rfl, rfl⟩

/-- Psalms 68:7 (Pym 55, 3379). -/
def v2_215 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Vav, .Shin, .Yod, .Bet],
    [.Yod, .Het, .Yod, .Dalet, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav, .He],
    [.Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Samekh, .Yod, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Vav, .Shin, .Resh, .Vav, .Tav],
    [.Alef, .KafFinal],
    [.Samekh, .Vav, .Resh, .Resh, .Yod, .MemFinal],
    [.Shin, .Kaf, .Nun, .Vav],
    [.Tsadi, .Het, .Yod, .Het, .He]
  ]
theorem v2_215_pair : verseCount .Hebrew v2_215 = 55 ∧ verseTotal .Hebrew v2_215 = 3379 := ⟨rfl, rfl⟩

/-- Psalms 68:8 (Pym 32, 1598). -/
def v2_216 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Tsadi, .Ayin, .Dalet, .KafFinal],
    [.Bet, .Yod, .Shin, .Yod, .Mem, .Vav, .NunFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_216_pair : verseCount .Hebrew v2_216 = 32 ∧ verseTotal .Hebrew v2_216 = 1598 := ⟨rfl, rfl⟩

/-- Psalms 68:9 (Pym 50, 2743). -/
def v2_217 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Ayin, .Shin, .He],
    [.Alef, .PeFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Tet, .Pe, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .He],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_217_pair : verseCount .Hebrew v2_217 = 50 ∧ verseTotal .Hebrew v2_217 = 2743 := ⟨rfl, rfl⟩

/-- Psalms 68:10 (Pym 36, 2968). -/
def v2_218 : VerseOf .Hebrew := [
    [.Gimel, .Shin, .MemFinal],
    [.Nun, .Dalet, .Bet, .Vav, .Tav],
    [.Tav, .Nun, .Yod, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Vav, .Nun, .Lamed, .Alef, .He],
    [.Alef, .Tav, .He],
    [.Kaf, .Vav, .Nun, .Nun, .Tav, .He]
  ]
theorem v2_218_pair : verseCount .Hebrew v2_218 = 36 ∧ verseTotal .Hebrew v2_218 = 2968 := ⟨rfl, rfl⟩

/-- Psalms 68:11 (Pym 29, 1928). -/
def v2_219 : VerseOf .Hebrew := [
    [.Het, .Yod, .Tav, .KafFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Tav, .Kaf, .Yod, .NunFinal],
    [.Bet, .Tet, .Vav, .Bet, .Tav, .KafFinal],
    [.Lamed, .Ayin, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_219_pair : verseCount .Hebrew v2_219 = 29 ∧ verseTotal .Hebrew v2_219 = 1928 := ⟨rfl, rfl⟩

/-- Psalms 68:12 (Pym 22, 2014). -/
def v2_220 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Bet, .Shin, .Resh, .Vav, .Tav],
    [.Tsadi, .Bet, .Alef],
    [.Resh, .Bet]
  ]
theorem v2_220_pair : verseCount .Hebrew v2_220 = 22 ∧ verseTotal .Hebrew v2_220 = 2014 := ⟨rfl, rfl⟩

/-- Psalms 68:13 (Pym 33, 2519). -/
def v2_221 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Dalet, .Dalet, .Vav, .NunFinal],
    [.Yod, .Dalet, .Dalet, .Vav, .NunFinal],
    [.Vav, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Tav, .Het, .Lamed, .Qof],
    [.Shin, .Lamed, .Lamed]
  ]
theorem v2_221_pair : verseCount .Hebrew v2_221 = 33 ∧ verseTotal .Hebrew v2_221 = 2519 := ⟨rfl, rfl⟩

/-- Psalms 68:14 (Pym 50, 3793). -/
def v2_222 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Kaf, .Bet, .Vav, .NunFinal],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Kaf, .Nun, .Pe, .Yod],
    [.Yod, .Vav, .Nun, .He],
    [.Nun, .Het, .Pe, .He],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Bet, .Resh, .Vav, .Tav, .Yod, .He],
    [.Bet, .Yod, .Resh, .Qof, .Resh, .Qof],
    [.Het, .Resh, .Vav, .TsadiFinal]
  ]
theorem v2_222_pair : verseCount .Hebrew v2_222 = 50 ∧ verseTotal .Hebrew v2_222 = 3793 := ⟨rfl, rfl⟩

/-- Psalms 68:15 (Pym 24, 1994). -/
def v2_223 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Resh, .Shin],
    [.Shin, .Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .He],
    [.Tav, .Shin, .Lamed, .Gimel],
    [.Bet, .Tsadi, .Lamed, .Mem, .Vav, .NunFinal]
  ]
theorem v2_223_pair : verseCount .Hebrew v2_223 = 24 ∧ verseTotal .Hebrew v2_223 = 1994 := ⟨rfl, rfl⟩

/-- Psalms 68:16 (Pym 25, 1765). -/
def v2_224 : VerseOf .Hebrew := [
    [.He, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Resh],
    [.Bet, .Shin, .NunFinal],
    [.He, .Resh],
    [.Gimel, .Bet, .Nun, .Nun, .Yod, .MemFinal],
    [.He, .Resh],
    [.Bet, .Shin, .NunFinal]
  ]
theorem v2_224_pair : verseCount .Hebrew v2_224 = 25 ∧ verseTotal .Hebrew v2_224 = 1765 := ⟨rfl, rfl⟩

/-- Psalms 68:17 (Pym 49, 2986). -/
def v2_225 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Resh, .Tsadi, .Dalet, .Vav, .NunFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Gimel, .Bet, .Nun, .Nun, .Yod, .MemFinal],
    [.He, .He, .Resh],
    [.Het, .Mem, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav, .Vav],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Nun, .Tsadi, .Het]
  ]
theorem v2_225_pair : verseCount .Hebrew v2_225 = 49 ∧ verseTotal .Hebrew v2_225 = 2986 := ⟨rfl, rfl⟩

/-- Psalms 68:18 (Pym 35, 2125). -/
def v2_226 : VerseOf .Hebrew := [
    [.Resh, .Kaf, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Shin, .Nun, .Alef, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .MemFinal],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Bet, .Qof, .Dalet, .Shin]
  ]
theorem v2_226_pair : verseCount .Hebrew v2_226 = 35 ∧ verseTotal .Hebrew v2_226 = 2125 := ⟨rfl, rfl⟩

/-- Psalms 68:19 (Pym 49, 4435). -/
def v2_227 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Lamed, .Mem, .Resh, .Vav, .MemFinal],
    [.Shin, .Bet, .Yod, .Tav],
    [.Shin, .Bet, .Yod],
    [.Lamed, .Qof, .Het, .Tav],
    [.Mem, .Tav, .Nun, .Vav, .Tav],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .PeFinal],
    [.Samekh, .Vav, .Resh, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Yod, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_227_pair : verseCount .Hebrew v2_227 = 49 ∧ verseTotal .Hebrew v2_227 = 4435 := ⟨rfl, rfl⟩

/-- Psalms 68:20 (Pym 34, 1644). -/
def v2_228 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Ayin, .Mem, .Samekh],
    [.Lamed, .Nun, .Vav],
    [.He, .Alef, .Lamed],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Nun, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_228_pair : verseCount .Hebrew v2_228 = 34 ∧ verseTotal .Hebrew v2_228 = 1644 := ⟨rfl, rfl⟩

/-- Psalms 68:21 (Pym 35, 2511). -/
def v2_229 : VerseOf .Hebrew := [
    [.He, .Alef, .Lamed],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Lamed, .Mem, .Vav, .Shin, .Ayin, .Vav, .Tav],
    [.Vav, .Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Tav, .Vav, .Tsadi, .Alef, .Vav, .Tav]
  ]
theorem v2_229_pair : verseCount .Hebrew v2_229 = 35 ∧ verseTotal .Hebrew v2_229 = 2511 := ⟨rfl, rfl⟩

/-- Psalms 68:22 (Pym 37, 2417). -/
def v2_230 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Mem, .Het, .TsadiFinal],
    [.Resh, .Alef, .Shin],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Qof, .Dalet, .Qof, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Mem, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Alef, .Shin, .Mem, .Yod, .Vav]
  ]
theorem v2_230_pair : verseCount .Hebrew v2_230 = 37 ∧ verseTotal .Hebrew v2_230 = 2417 := ⟨rfl, rfl⟩

/-- Psalms 68:23 (Pym 27, 1980). -/
def v2_231 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Bet, .Shin, .NunFinal],
    [.Alef, .Shin, .Yod, .Bet],
    [.Alef, .Shin, .Yod, .Bet],
    [.Mem, .Mem, .Tsadi, .Lamed, .Vav, .Tav],
    [.Yod, .MemFinal]
  ]
theorem v2_231_pair : verseCount .Hebrew v2_231 = 27 ∧ verseTotal .Hebrew v2_231 = 1980 := ⟨rfl, rfl⟩

/-- Psalms 68:24 (Pym 34, 1699). -/
def v2_232 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Mem, .Het, .TsadiFinal],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Bet, .Dalet, .MemFinal],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Kaf, .Lamed, .Bet, .Yod, .KafFinal],
    [.Mem, .Alef, .Yod, .Bet, .Yod, .MemFinal],
    [.Mem, .Nun, .He, .Vav]
  ]
theorem v2_232_pair : verseCount .Hebrew v2_232 = 34 ∧ verseTotal .Hebrew v2_232 = 1699 := ⟨rfl, rfl⟩

/-- Psalms 68:25 (Pym 33, 1812). -/
def v2_233 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav],
    [.He, .Lamed, .Yod, .Kaf, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Lamed, .Yod, .Kaf, .Vav, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Bet, .Qof, .Dalet, .Shin]
  ]
theorem v2_233_pair : verseCount .Hebrew v2_233 = 33 ∧ verseTotal .Hebrew v2_233 = 1812 := ⟨rfl, rfl⟩

/-- Psalms 68:26 (Pym 31, 3008). -/
def v2_234 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Mem, .Vav],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Nun, .Gimel, .Nun, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Lamed, .Mem, .Vav, .Tav],
    [.Tav, .Vav, .Pe, .Pe, .Vav, .Tav]
  ]
theorem v2_234_pair : verseCount .Hebrew v2_234 = 31 ∧ verseTotal .Hebrew v2_234 = 3008 := ⟨rfl, rfl⟩

/-- Psalms 68:27 (Pym 30, 1850). -/
def v2_235 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Qof, .He, .Lamed, .Vav, .Tav],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Qof, .Vav, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_235_pair : verseCount .Hebrew v2_235 = 30 ∧ verseTotal .Hebrew v2_235 = 1850 := ⟨rfl, rfl⟩

/-- Psalms 68:28 (Pym 43, 4014). -/
def v2_236 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Tsadi, .Ayin, .Yod, .Resh],
    [.Resh, .Dalet, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Resh, .Gimel, .Mem, .Tav, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Shin, .Resh, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod]
  ]
theorem v2_236_pair : verseCount .Hebrew v2_236 = 43 ∧ verseTotal .Hebrew v2_236 = 4014 := ⟨rfl, rfl⟩

/-- Psalms 68:29 (Pym 29, 1117). -/
def v2_237 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Zayin, .KafFinal],
    [.Ayin, .Vav, .Zayin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Vav],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Lamed, .Nun, .Vav]
  ]
theorem v2_237_pair : verseCount .Hebrew v2_237 = 29 ∧ verseTotal .Hebrew v2_237 = 1117 := ⟨rfl, rfl⟩

/-- Psalms 68:30 (Pym 29, 1375). -/
def v2_238 : VerseOf .Hebrew := [
    [.Mem, .He, .Yod, .Kaf, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .KafFinal],
    [.Yod, .Vav, .Bet, .Yod, .Lamed, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Shin, .Yod]
  ]
theorem v2_238_pair : verseCount .Hebrew v2_238 = 29 ∧ verseTotal .Hebrew v2_238 = 1375 := ⟨rfl, rfl⟩

/-- Psalms 68:31 (Pym 56, 4371). -/
def v2_239 : VerseOf .Hebrew := [
    [.Gimel, .Ayin, .Resh],
    [.Het, .Yod, .Tav],
    [.Qof, .Nun, .He],
    [.Ayin, .Dalet, .Tav],
    [.Alef, .Bet, .Yod, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Gimel, .Lamed, .Yod],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Mem, .Tav, .Resh, .Pe, .Samekh],
    [.Bet, .Resh, .Tsadi, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Bet, .Zayin, .Resh],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Qof, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Het, .Pe, .Tsadi, .Vav]
  ]
theorem v2_239_pair : verseCount .Hebrew v2_239 = 56 ∧ verseTotal .Hebrew v2_239 = 4371 := ⟨rfl, rfl⟩

/-- Psalms 68:32 (Pym 36, 2527). -/
def v2_240 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Tav, .Yod, .Vav],
    [.Het, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Mem, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Vav, .Shin],
    [.Tav, .Resh, .Yod, .TsadiFinal],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_240_pair : verseCount .Hebrew v2_240 = 36 ∧ verseTotal .Hebrew v2_240 = 2527 := ⟨rfl, rfl⟩

/-- Psalms 68:33 (Pym 31, 1877). -/
def v2_241 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_241_pair : verseCount .Hebrew v2_241 = 31 ∧ verseTotal .Hebrew v2_241 = 1877 := ⟨rfl, rfl⟩

/-- Psalms 68:34 (Pym 29, 1970). -/
def v2_242 : VerseOf .Hebrew := [
    [.Lamed, .Resh, .Kaf, .Bet],
    [.Bet, .Shin, .Mem, .Yod],
    [.Shin, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.He, .NunFinal],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Qof, .Vav, .Lamed, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Ayin, .Zayin]
  ]
theorem v2_242_pair : verseCount .Hebrew v2_242 = 29 ∧ verseTotal .Hebrew v2_242 = 1970 := ⟨rfl, rfl⟩

/-- Psalms 68:35 (Pym 33, 2255). -/
def v2_243 : VerseOf .Hebrew := [
    [.Tav, .Nun, .Vav],
    [.Ayin, .Zayin],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .Alef, .Vav, .Tav, .Vav],
    [.Vav, .Ayin, .Zayin, .Vav],
    [.Bet, .Shin, .Het, .Qof, .Yod, .MemFinal]
  ]
theorem v2_243_pair : verseCount .Hebrew v2_243 = 33 ∧ verseTotal .Hebrew v2_243 = 2255 := ⟨rfl, rfl⟩

/-- Psalms 68:36 (Pym 50, 3484). -/
def v2_244 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Mem, .Qof, .Dalet, .Shin, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Ayin, .Zayin],
    [.Vav, .Tav, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_244_pair : verseCount .Hebrew v2_244 = 50 ∧ verseTotal .Hebrew v2_244 = 3484 := ⟨rfl, rfl⟩

/-- Psalms 69:1 (Pym 17, 1068). -/
def v2_245 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Shin, .Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v2_245_pair : verseCount .Hebrew v2_245 = 17 ∧ verseTotal .Hebrew v2_245 = 1068 := ⟨rfl, rfl⟩

/-- Psalms 69:2 (Pym 25, 1170). -/
def v2_246 : VerseOf .Hebrew := [
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Nun, .Pe, .Shin]
  ]
theorem v2_246_pair : verseCount .Hebrew v2_246 = 25 ∧ verseTotal .Hebrew v2_246 = 1170 := ⟨rfl, rfl⟩

/-- Psalms 69:3 (Pym 46, 3303). -/
def v2_247 : VerseOf .Hebrew := [
    [.Tet, .Bet, .Ayin, .Tav, .Yod],
    [.Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Tsadi, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Ayin, .Mem, .Dalet],
    [.Bet, .Alef, .Tav, .Yod],
    [.Bet, .Mem, .Ayin, .Mem, .Qof, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Lamed, .Tav],
    [.Shin, .Tet, .Pe, .Tav, .Nun, .Yod]
  ]
theorem v2_247_pair : verseCount .Hebrew v2_247 = 46 ∧ verseTotal .Hebrew v2_247 = 3303 := ⟨rfl, rfl⟩

/-- Psalms 69:4 (Pym 34, 1693). -/
def v2_248 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Ayin, .Tav, .Yod],
    [.Bet, .Qof, .Resh, .Alef, .Yod],
    [.Nun, .Het, .Resh],
    [.Gimel, .Resh, .Vav, .Nun, .Yod],
    [.Kaf, .Lamed, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Yod, .Het, .Lamed],
    [.Lamed, .Alef, .Lamed, .He, .Yod]
  ]
theorem v2_248_pair : verseCount .Hebrew v2_248 = 34 ∧ verseTotal .Hebrew v2_248 = 1693 := ⟨rfl, rfl⟩

/-- Psalms 69:5 (Pym 53, 4916). -/
def v2_249 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Vav],
    [.Mem, .Shin, .Ayin, .Resh, .Vav, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Shin, .Nun, .Alef, .Yod],
    [.Het, .Nun, .MemFinal],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Mem, .Tsadi, .Mem, .Yod, .Tav, .Yod],
    [.Alef, .Yod, .Bet, .Yod],
    [.Shin, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Gimel, .Zayin, .Lamed, .Tav, .Yod],
    [.Alef, .Zayin],
    [.Alef, .Shin, .Yod, .Bet]
  ]
theorem v2_249_pair : verseCount .Hebrew v2_249 = 53 ∧ verseTotal .Hebrew v2_249 = 4916 := ⟨rfl, rfl⟩

/-- Psalms 69:6 (Pym 35, 2435). -/
def v2_250 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Lamed, .Alef, .Vav, .Lamed, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Mem, .Vav, .Tav, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Het, .Dalet, .Vav]
  ]
theorem v2_250_pair : verseCount .Hebrew v2_250 = 35 ∧ verseTotal .Hebrew v2_250 = 2435 := ⟨rfl, rfl⟩

/-- Psalms 69:7 (Pym 49, 2295). -/
def v2_251 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Bet, .Shin, .Vav],
    [.Bet, .Yod],
    [.Qof, .Vav, .Yod, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Yod, .Kaf, .Lamed, .Mem, .Vav],
    [.Bet, .Yod],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .KafFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_251_pair : verseCount .Hebrew v2_251 = 49 ∧ verseTotal .Hebrew v2_251 = 2295 := ⟨rfl, rfl⟩

/-- Psalms 69:8 (Pym 26, 1934). -/
def v2_252 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Het, .Resh, .Pe, .He],
    [.Kaf, .Samekh, .Tav, .He],
    [.Kaf, .Lamed, .Mem, .He],
    [.Pe, .Nun, .Yod]
  ]
theorem v2_252_pair : verseCount .Hebrew v2_252 = 26 ∧ verseTotal .Hebrew v2_252 = 1934 := ⟨rfl, rfl⟩

/-- Psalms 69:9 (Pym 25, 1166). -/
def v2_253 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Zayin, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Alef, .Het, .Yod],
    [.Vav, .Nun, .Kaf, .Resh, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Mem, .Yod]
  ]
theorem v2_253_pair : verseCount .Hebrew v2_253 = 25 ∧ verseTotal .Hebrew v2_253 = 1166 := ⟨rfl, rfl⟩

/-- Psalms 69:10 (Pym 35, 2824). -/
def v2_254 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Nun, .Alef, .Tav],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Alef, .Kaf, .Lamed, .Tav, .Nun, .Yod],
    [.Vav, .Het, .Resh, .Pe, .Vav, .Tav],
    [.Het, .Vav, .Resh, .Pe, .Yod, .KafFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v2_254_pair : verseCount .Hebrew v2_254 = 35 ∧ verseTotal .Hebrew v2_254 = 2824 := ⟨rfl, rfl⟩

/-- Psalms 69:11 (Pym 25, 1797). -/
def v2_255 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Kaf, .He],
    [.Bet, .Tsadi, .Vav, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Het, .Resh, .Pe, .Vav, .Tav],
    [.Lamed, .Yod]
  ]
theorem v2_255_pair : verseCount .Hebrew v2_255 = 25 ∧ verseTotal .Hebrew v2_255 = 1797 := ⟨rfl, rfl⟩

/-- Psalms 69:12 (Pym 23, 1707). -/
def v2_256 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .Bet, .Vav, .Shin, .Yod],
    [.Shin, .Qof],
    [.Vav, .Alef, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Shin, .Lamed]
  ]
theorem v2_256_pair : verseCount .Hebrew v2_256 = 23 ∧ verseTotal .Hebrew v2_256 = 1707 := ⟨rfl, rfl⟩

/-- Psalms 69:13 (Pym 28, 2999). -/
def v2_257 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Yod, .Het, .Vav],
    [.Bet, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.Shin, .Ayin, .Resh],
    [.Vav, .Nun, .Gimel, .Yod, .Nun, .Vav, .Tav],
    [.Shin, .Vav, .Tav, .Yod],
    [.Shin, .Kaf, .Resh]
  ]
theorem v2_257_pair : verseCount .Hebrew v2_257 = 28 ∧ verseTotal .Hebrew v2_257 = 2999 := ⟨rfl, rfl⟩

/-- Psalms 69:14 (Pym 45, 3284). -/
def v2_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Tav],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Resh, .Bet],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Bet, .Alef, .Mem, .Tav],
    [.Yod, .Shin, .Ayin, .KafFinal]
  ]
theorem v2_258_pair : verseCount .Hebrew v2_258 = 45 ∧ verseTotal .Hebrew v2_258 = 3284 := ⟨rfl, rfl⟩

/-- Psalms 69:15 (Pym 38, 1360). -/
def v2_259 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Tet, .Yod, .Tet],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Tet, .Bet, .Ayin, .He],
    [.Alef, .Nun, .Tsadi, .Lamed, .He],
    [.Mem, .Shin, .Nun, .Alef, .Yod],
    [.Vav, .Mem, .Mem, .Ayin, .Mem, .Qof, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v2_259_pair : verseCount .Hebrew v2_259 = 38 ∧ verseTotal .Hebrew v2_259 = 1360 := ⟨rfl, rfl⟩

/-- Psalms 69:16 (Pym 45, 3527). -/
def v2_260 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Tet, .Pe, .Nun, .Yod],
    [.Shin, .Bet, .Lamed, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Bet, .Lamed, .Ayin, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Alef, .Tet, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Alef, .Resh],
    [.Pe, .Yod, .He]
  ]
theorem v2_260_pair : verseCount .Hebrew v2_260 = 45 ∧ verseTotal .Hebrew v2_260 = 3527 := ⟨rfl, rfl⟩

/-- Psalms 69:17 (Pym 31, 1021). -/
def v2_261 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Kaf, .Resh, .Bet],
    [.Resh, .Het, .Mem, .Yod, .KafFinal],
    [.Pe, .Nun, .He],
    [.Alef, .Lamed, .Yod]
  ]
theorem v2_261_pair : verseCount .Hebrew v2_261 = 31 ∧ verseTotal .Hebrew v2_261 = 1021 := ⟨rfl, rfl⟩

/-- Psalms 69:18 (Pym 29, 2178). -/
def v2_262 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Mem, .He, .Resh],
    [.Ayin, .Nun, .Nun, .Yod]
  ]
theorem v2_262_pair : verseCount .Hebrew v2_262 = 29 ∧ verseTotal .Hebrew v2_262 = 2178 := ⟨rfl, rfl⟩

/-- Psalms 69:19 (Pym 26, 1174). -/
def v2_263 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .He],
    [.Alef, .Lamed],
    [.Nun, .Pe, .Shin, .Yod],
    [.Gimel, .Alef, .Lamed, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Yod, .Bet, .Yod],
    [.Pe, .Dalet, .Nun, .Yod]
  ]
theorem v2_263_pair : verseCount .Hebrew v2_263 = 26 ∧ verseTotal .Hebrew v2_263 = 1174 := ⟨rfl, rfl⟩

/-- Psalms 69:20 (Pym 34, 3445). -/
def v2_264 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Het, .Resh, .Pe, .Tav, .Yod],
    [.Vav, .Bet, .Shin, .Tav, .Yod],
    [.Vav, .Kaf, .Lamed, .Mem, .Tav, .Yod],
    [.Nun, .Gimel, .Dalet, .KafFinal],
    [.Kaf, .Lamed],
    [.Tsadi, .Vav, .Resh, .Resh, .Yod]
  ]
theorem v2_264_pair : verseCount .Hebrew v2_264 = 34 ∧ verseTotal .Hebrew v2_264 = 3445 := ⟨rfl, rfl⟩

/-- Psalms 69:21 (Pym 46, 2287). -/
def v2_265 : VerseOf .Hebrew := [
    [.Het, .Resh, .Pe, .He],
    [.Shin, .Bet, .Resh, .He],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Alef, .Nun, .Vav, .Shin, .He],
    [.Vav, .Alef, .Qof, .Vav, .He],
    [.Lamed, .Nun, .Vav, .Dalet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Vav, .Lamed, .Mem, .Nun, .Het, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod]
  ]
theorem v2_265_pair : verseCount .Hebrew v2_265 = 46 ∧ verseTotal .Hebrew v2_265 = 2287 := ⟨rfl, rfl⟩

/-- Psalms 69:22 (Pym 29, 2384). -/
def v2_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Bet, .Bet, .Resh, .Vav, .Tav, .Yod],
    [.Resh, .Alef, .Shin],
    [.Vav, .Lamed, .Tsadi, .Mem, .Alef, .Yod],
    [.Yod, .Shin, .Qof, .Vav, .Nun, .Yod],
    [.Het, .Mem, .TsadiFinal]
  ]
theorem v2_266_pair : verseCount .Hebrew v2_266 = 29 ∧ verseTotal .Hebrew v2_266 = 2384 := ⟨rfl, rfl⟩

/-- Psalms 69:23 (Pym 30, 1724). -/
def v2_267 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Shin, .Lamed, .Het, .Nun, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Pe, .Het],
    [.Vav, .Lamed, .Shin, .Lamed, .Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Vav, .Qof, .Shin]
  ]
theorem v2_267_pair : verseCount .Hebrew v2_267 = 30 ∧ verseTotal .Hebrew v2_267 = 1724 := ⟨rfl, rfl⟩

/-- Psalms 69:24 (Pym 32, 2739). -/
def v2_268 : VerseOf .Hebrew := [
    [.Tav, .Het, .Shin, .Kaf, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Resh, .Alef, .Vav, .Tav],
    [.Vav, .Mem, .Tav, .Nun, .Yod, .He, .MemFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.He, .Mem, .Ayin, .Dalet]
  ]
theorem v2_268_pair : verseCount .Hebrew v2_268 = 32 ∧ verseTotal .Hebrew v2_268 = 2739 := ⟨rfl, rfl⟩

/-- Psalms 69:25 (Pym 25, 1426). -/
def v2_269 : VerseOf .Hebrew := [
    [.Shin, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Zayin, .Ayin, .Mem, .KafFinal],
    [.Vav, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .KafFinal],
    [.Yod, .Shin, .Yod, .Gimel, .MemFinal]
  ]
theorem v2_269_pair : verseCount .Hebrew v2_269 = 25 ∧ verseTotal .Hebrew v2_269 = 1426 := ⟨rfl, rfl⟩

/-- Psalms 69:26 (Pym 27, 1930). -/
def v2_270 : VerseOf .Hebrew := [
    [.Tav, .He, .Yod],
    [.Tet, .Yod, .Resh, .Tav, .MemFinal],
    [.Nun, .Shin, .Mem, .He],
    [.Bet, .Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Yod],
    [.Yod, .Shin, .Bet]
  ]
theorem v2_270_pair : verseCount .Hebrew v2_270 = 27 ∧ verseTotal .Hebrew v2_270 = 1930 := ⟨rfl, rfl⟩

/-- Psalms 69:27 (Pym 34, 2222). -/
def v2_271 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Tav],
    [.Resh, .Dalet, .Pe, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Kaf, .Alef, .Vav, .Bet],
    [.Het, .Lamed, .Lamed, .Yod, .KafFinal],
    [.Yod, .Samekh, .Pe, .Resh, .Vav]
  ]
theorem v2_271_pair : verseCount .Hebrew v2_271 = 34 ∧ verseTotal .Hebrew v2_271 = 2222 := ⟨rfl, rfl⟩

/-- Psalms 69:28 (Pym 25, 1519). -/
def v2_272 : VerseOf .Hebrew := [
    [.Tav, .Nun, .He],
    [.Ayin, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal]
  ]
theorem v2_272_pair : verseCount .Hebrew v2_272 = 25 ∧ verseTotal .Hebrew v2_272 = 1519 := ⟨rfl, rfl⟩

/-- Psalms 69:29 (Pym 28, 1351). -/
def v2_273 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Het, .Vav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Kaf, .Tav, .Bet, .Vav]
  ]
theorem v2_273_pair : verseCount .Hebrew v2_273 = 28 ∧ verseTotal .Hebrew v2_273 = 1351 := ⟨rfl, rfl⟩

/-- Psalms 69:30 (Pym 29, 1889). -/
def v2_274 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Kaf, .Vav, .Alef, .Bet],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Shin, .Gimel, .Bet, .Nun, .Yod]
  ]
theorem v2_274_pair : verseCount .Hebrew v2_274 = 29 ∧ verseTotal .Hebrew v2_274 = 1889 := ⟨rfl, rfl⟩

/-- Psalms 69:31 (Pym 28, 1526). -/
def v2_275 : VerseOf .Hebrew := [
    [.Alef, .He, .Lamed, .Lamed, .He],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Yod, .Resh],
    [.Vav, .Alef, .Gimel, .Dalet, .Lamed, .Nun, .Vav],
    [.Bet, .Tav, .Vav, .Dalet, .He]
  ]
theorem v2_275_pair : verseCount .Hebrew v2_275 = 28 ∧ verseTotal .Hebrew v2_275 = 1526 := ⟨rfl, rfl⟩

/-- Psalms 69:32 (Pym 25, 2089). -/
def v2_276 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Yod, .Tet, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Vav, .Resh],
    [.Pe, .Resh],
    [.Mem, .Qof, .Resh, .NunFinal],
    [.Mem, .Pe, .Resh, .Yod, .Samekh]
  ]
theorem v2_276_pair : verseCount .Hebrew v2_276 = 25 ∧ verseTotal .Hebrew v2_276 = 2089 := ⟨rfl, rfl⟩

/-- Psalms 69:33 (Pym 31, 1475). -/
def v2_277 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Dalet, .Resh, .Shin, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Yod],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal]
  ]
theorem v2_277_pair : verseCount .Hebrew v2_277 = 31 ∧ verseTotal .Hebrew v2_277 = 1475 := ⟨rfl, rfl⟩

/-- Psalms 69:34 (Pym 32, 1355). -/
def v2_278 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Samekh, .Yod, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Bet, .Zayin, .He]
  ]
theorem v2_278_pair : verseCount .Hebrew v2_278 = 32 ∧ verseTotal .Hebrew v2_278 = 1355 := ⟨rfl, rfl⟩

/-- Psalms 69:35 (Pym 27, 1517). -/
def v2_279 : VerseOf .Hebrew := [
    [.Yod, .He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Resh, .Mem, .Shin],
    [.Bet, .MemFinal]
  ]
theorem v2_279_pair : verseCount .Hebrew v2_279 = 27 ∧ verseTotal .Hebrew v2_279 = 1517 := ⟨rfl, rfl⟩

/-- Psalms 69:36 (Pym 42, 2242). -/
def v2_280 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Vav, .Shin, .Yod, .Ayin],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Nun, .He],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Vav, .He]
  ]
theorem v2_280_pair : verseCount .Hebrew v2_280 = 42 ∧ verseTotal .Hebrew v2_280 = 2242 := ⟨rfl, rfl⟩

/-- Psalms 69:37 (Pym 30, 1247). -/
def v2_281 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Ayin],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Yod, .Nun, .Het, .Lamed, .Vav, .He],
    [.Vav, .Alef, .He, .Bet, .Yod],
    [.Shin, .Mem, .Vav],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Bet, .He]
  ]
theorem v2_281_pair : verseCount .Hebrew v2_281 = 30 ∧ verseTotal .Hebrew v2_281 = 1247 := ⟨rfl, rfl⟩

/-- Psalms 70:1 (Pym 15, 534). -/
def v2_282 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .He, .Zayin, .Kaf, .Yod, .Resh]
  ]
theorem v2_282_pair : verseCount .Hebrew v2_282 = 15 ∧ verseTotal .Hebrew v2_282 = 534 := ⟨rfl, rfl⟩

/-- Psalms 70:2 (Pym 26, 1373). -/
def v2_283 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Zayin, .Resh, .Tav, .Yod],
    [.Het, .Vav, .Shin, .He]
  ]
theorem v2_283_pair : verseCount .Hebrew v2_283 = 26 ∧ verseTotal .Hebrew v2_283 = 1373 := ⟨rfl, rfl⟩

/-- Psalms 70:3 (Pym 41, 2794). -/
def v2_284 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Yod, .Samekh, .Gimel, .Vav],
    [.Alef, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Kaf, .Lamed, .Mem, .Vav],
    [.Het, .Pe, .Tsadi, .Yod],
    [.Resh, .Ayin, .Tav, .Yod]
  ]
theorem v2_284_pair : verseCount .Hebrew v2_284 = 41 ∧ verseTotal .Hebrew v2_284 = 2794 := ⟨rfl, rfl⟩

/-- Psalms 70:4 (Pym 26, 1662). -/
def v2_285 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Qof, .Bet],
    [.Bet, .Shin, .Tav, .MemFinal],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Het],
    [.He, .Alef, .Het]
  ]
theorem v2_285_pair : verseCount .Hebrew v2_285 = 26 ∧ verseTotal .Hebrew v2_285 = 1662 := ⟨rfl, rfl⟩

/-- Psalms 70:5 (Pym 50, 3214). -/
def v2_286 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Yod, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Bet, .KafFinal],
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .He, .Bet, .Yod],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal]
  ]
theorem v2_286_pair : verseCount .Hebrew v2_286 = 50 ∧ verseTotal .Hebrew v2_286 = 3214 := ⟨rfl, rfl⟩

/-- Psalms 70:6 (Pym 47, 2251). -/
def v2_287 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Vav, .Shin, .He],
    [.Lamed, .Yod],
    [.Ayin, .Zayin, .Resh, .Yod],
    [.Vav, .Mem, .Pe, .Lamed, .Tet, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Het, .Resh]
  ]
theorem v2_287_pair : verseCount .Hebrew v2_287 = 47 ∧ verseTotal .Hebrew v2_287 = 2251 := ⟨rfl, rfl⟩

/-- Psalms 71:1 (Pym 23, 1057). -/
def v2_288 : VerseOf .Hebrew := [
    [.Bet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Yod, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Vav, .Shin, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_288_pair : verseCount .Hebrew v2_288 = 23 ∧ verseTotal .Hebrew v2_288 = 1057 := ⟨rfl, rfl⟩

/-- Psalms 71:2 (Pym 37, 2386). -/
def v2_289 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Tav, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Vav, .Tav, .Pe, .Lamed, .Tet, .Nun, .Yod],
    [.He, .Tet, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Vav, .He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v2_289_pair : verseCount .Hebrew v2_289 = 37 ∧ verseTotal .Hebrew v2_289 = 2386 := ⟨rfl, rfl⟩

/-- Psalms 71:3 (Pym 49, 3194). -/
def v2_290 : VerseOf .Hebrew := [
    [.He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Tsadi, .Vav, .Resh],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Tsadi, .Vav, .Yod, .Tav],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Samekh, .Lamed, .Ayin, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Dalet, .Tav, .Yod],
    [.Alef, .Tav, .He]
  ]
theorem v2_290_pair : verseCount .Hebrew v2_290 = 49 ∧ verseTotal .Hebrew v2_290 = 3194 := ⟨rfl, rfl⟩

/-- Psalms 71:4 (Pym 27, 1285). -/
def v2_291 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Pe, .Lamed, .Tet, .Nun, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Kaf, .PeFinal],
    [.Mem, .Ayin, .Vav, .Lamed],
    [.Vav, .Het, .Vav, .Mem, .TsadiFinal]
  ]
theorem v2_291_pair : verseCount .Hebrew v2_291 = 27 ∧ verseTotal .Hebrew v2_291 = 1285 := ⟨rfl, rfl⟩

/-- Psalms 71:5 (Pym 29, 1888). -/
def v2_292 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Qof, .Vav, .Tav, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Tet, .Het, .Yod],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod]
  ]
theorem v2_292_pair : verseCount .Hebrew v2_292 = 29 ∧ verseTotal .Hebrew v2_292 = 1888 := ⟨rfl, rfl⟩

/-- Psalms 71:6 (Pym 39, 2775). -/
def v2_293 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Nun, .Samekh, .Mem, .Kaf, .Tav, .Yod],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Mem, .Mem, .Ayin, .Yod],
    [.Alef, .Mem, .Yod],
    [.Alef, .Tav, .He],
    [.Gimel, .Vav, .Zayin, .Yod],
    [.Bet, .KafFinal],
    [.Tav, .He, .Lamed, .Tav, .Yod],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v2_293_pair : verseCount .Hebrew v2_293 = 39 ∧ verseTotal .Hebrew v2_293 = 2775 := ⟨rfl, rfl⟩

/-- Psalms 71:7 (Pym 25, 1870). -/
def v2_294 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Vav, .Pe, .Tav],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Mem, .Het, .Samekh, .Yod],
    [.Ayin, .Zayin]
  ]
theorem v2_294_pair : verseCount .Hebrew v2_294 = 25 ∧ verseTotal .Hebrew v2_294 = 1870 := ⟨rfl, rfl⟩

/-- Psalms 71:8 (Pym 23, 2238). -/
def v2_295 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Lamed, .Alef],
    [.Pe, .Yod],
    [.Tav, .He, .Lamed, .Tav, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal]
  ]
theorem v2_295_pair : verseCount .Hebrew v2_295 = 23 ∧ verseTotal .Hebrew v2_295 = 2238 := ⟨rfl, rfl⟩

/-- Psalms 71:9 (Pym 32, 2597). -/
def v2_296 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Yod, .Kaf, .Nun, .Yod],
    [.Lamed, .Ayin, .Tav],
    [.Zayin, .Qof, .Nun, .He],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Kaf, .Het, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Zayin, .Bet, .Nun, .Yod]
  ]
theorem v2_296_pair : verseCount .Hebrew v2_296 = 32 ∧ verseTotal .Hebrew v2_296 = 2597 := ⟨rfl, rfl⟩

/-- Psalms 71:10 (Pym 31, 1592). -/
def v2_297 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Lamed, .Yod],
    [.Vav, .Shin, .Mem, .Resh, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Nun, .Vav, .Ayin, .Tsadi, .Vav],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v2_297_pair : verseCount .Hebrew v2_297 = 31 ∧ verseTotal .Hebrew v2_297 = 1592 := ⟨rfl, rfl⟩

/-- Psalms 71:11 (Pym 33, 1796). -/
def v2_298 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Resh, .Dalet, .Pe, .Vav],
    [.Vav, .Tav, .Pe, .Shin, .Vav, .He, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed]
  ]
theorem v2_298_pair : verseCount .Hebrew v2_298 = 33 ∧ verseTotal .Hebrew v2_298 = 1796 := ⟨rfl, rfl⟩

/-- Psalms 71:12 (Pym 29, 2051). -/
def v2_299 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Het, .Qof],
    [.Mem, .Mem, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Ayin, .Zayin, .Resh, .Tav, .Yod],
    [.Het, .Yod, .Shin, .He]
  ]
theorem v2_299_pair : verseCount .Hebrew v2_299 = 29 ∧ verseTotal .Hebrew v2_299 = 2051 := ⟨rfl, rfl⟩

/-- Psalms 71:13 (Pym 38, 2814). -/
def v2_300 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Shin, .Tet, .Nun, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Yod, .Ayin, .Tet, .Vav],
    [.Het, .Resh, .Pe, .He],
    [.Vav, .Kaf, .Lamed, .Mem, .He],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Resh, .Ayin, .Tav, .Yod]
  ]
theorem v2_300_pair : verseCount .Hebrew v2_300 = 38 ∧ verseTotal .Hebrew v2_300 = 2814 := ⟨rfl, rfl⟩

/-- Psalms 71:14 (Pym 28, 2142). -/
def v2_301 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Alef, .Yod, .Het, .Lamed],
    [.Vav, .He, .Vav, .Samekh, .Pe, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Tav, .He, .Lamed, .Tav, .KafFinal]
  ]
theorem v2_301_pair : verseCount .Hebrew v2_301 = 28 ∧ verseTotal .Hebrew v2_301 = 2142 := ⟨rfl, rfl⟩

/-- Psalms 71:15 (Pym 37, 3662). -/
def v2_302 : VerseOf .Hebrew := [
    [.Pe, .Yod],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Tav, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Samekh, .Pe, .Resh, .Vav, .Tav]
  ]
theorem v2_302_pair : verseCount .Hebrew v2_302 = 37 ∧ verseTotal .Hebrew v2_302 = 3662 := ⟨rfl, rfl⟩

/-- Psalms 71:16 (Pym 32, 1622). -/
def v2_303 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Vav, .Alef],
    [.Bet, .Gimel, .Bet, .Resh, .Vav, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Zayin, .Kaf, .Yod, .Resh],
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Lamed, .Bet, .Dalet, .KafFinal]
  ]
theorem v2_303_pair : verseCount .Hebrew v2_303 = 32 ∧ verseTotal .Hebrew v2_303 = 1622 := ⟨rfl, rfl⟩

/-- Psalms 71:17 (Pym 35, 1751). -/
def v2_304 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Mem, .Dalet, .Tav, .Nun, .Yod],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod],
    [.Vav, .Ayin, .Dalet],
    [.He, .Nun, .He],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v2_304_pair : verseCount .Hebrew v2_304 = 35 ∧ verseTotal .Hebrew v2_304 = 1751 := ⟨rfl, rfl⟩

/-- Psalms 71:18 (Pym 55, 2629). -/
def v2_305 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Dalet],
    [.Zayin, .Qof, .Nun, .He],
    [.Vav, .Shin, .Yod, .Bet, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Zayin, .Resh, .Vav, .Ayin, .KafFinal],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Bet, .Vav, .Alef],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .KafFinal]
  ]
theorem v2_305_pair : verseCount .Hebrew v2_305 = 55 ∧ verseTotal .Hebrew v2_305 = 2629 := ⟨rfl, rfl⟩

/-- Psalms 71:19 (Pym 40, 3012). -/
def v2_306 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Kaf, .Mem, .Vav, .KafFinal]
  ]
theorem v2_306_pair : verseCount .Hebrew v2_306 = 40 ∧ verseTotal .Hebrew v2_306 = 3012 := ⟨rfl, rfl⟩

/-- Psalms 71:20 (Pym 53, 6812). -/
def v2_307 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Alef, .Yod, .Tav, .Nun, .Vav],
    [.Tsadi, .Resh, .Vav, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Tav, .Shin, .Vav, .Bet],
    [.Tav, .Het, .Yod, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Tav, .He, .Mem, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Shin, .Vav, .Bet],
    [.Tav, .Ayin, .Lamed, .Nun, .Yod]
  ]
theorem v2_307_pair : verseCount .Hebrew v2_307 = 53 ∧ verseTotal .Hebrew v2_307 = 6812 := ⟨rfl, rfl⟩

/-- Psalms 71:21 (Pym 18, 2075). -/
def v2_308 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Bet],
    [.Gimel, .Dalet, .Lamed, .Tav, .Yod],
    [.Vav, .Tav, .Samekh, .Bet],
    [.Tav, .Nun, .Het, .Mem, .Nun, .Yod]
  ]
theorem v2_308_pair : verseCount .Hebrew v2_308 = 18 ∧ verseTotal .Hebrew v2_308 = 2075 := ⟨rfl, rfl⟩

/-- Psalms 71:22 (Pym 45, 2318). -/
def v2_309 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Nun, .Bet, .Lamed],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Zayin, .Mem, .Resh, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Nun, .Vav, .Resh],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_309_pair : verseCount .Hebrew v2_309 = 45 ∧ verseTotal .Hebrew v2_309 = 2318 := ⟨rfl, rfl⟩

/-- Psalms 71:23 (Pym 30, 3269). -/
def v2_310 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Nun, .Nun, .He],
    [.Shin, .Pe, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Zayin, .Mem, .Resh, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Nun, .Pe, .Shin, .Yod],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .Yod, .Tav]
  ]
theorem v2_310_pair : verseCount .Hebrew v2_310 = 30 ∧ verseTotal .Hebrew v2_310 = 3269 := ⟨rfl, rfl⟩

/-- Psalms 71:24 (Pym 42, 3371). -/
def v2_311 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Tav, .He, .Gimel, .He],
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Het, .Pe, .Resh, .Vav],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Resh, .Ayin, .Tav, .Yod]
  ]
theorem v2_311_pair : verseCount .Hebrew v2_311 = 42 ∧ verseTotal .Hebrew v2_311 = 3371 := ⟨rfl, rfl⟩

/-- Psalms 72:1 (Pym 34, 2312). -/
def v2_312 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Tav, .NunFinal],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v2_312_pair : verseCount .Hebrew v2_312 = 34 ∧ verseTotal .Hebrew v2_312 = 2312 := ⟨rfl, rfl⟩

/-- Psalms 72:2 (Pym 22, 997). -/
def v2_313 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Vav, .Ayin, .Nun, .Yod, .Yod, .KafFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_313_pair : verseCount .Hebrew v2_313 = 22 ∧ verseTotal .Hebrew v2_313 = 997 := ⟨rfl, rfl⟩

/-- Psalms 72:3 (Pym 26, 1776). -/
def v2_314 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Alef, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Bet, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v2_314_pair : verseCount .Hebrew v2_314 = 26 ∧ verseTotal .Hebrew v2_314 = 1776 := ⟨rfl, rfl⟩

/-- Psalms 72:4 (Pym 33, 1723). -/
def v2_315 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Pe, .Tet],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Shin, .Yod, .Ayin],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Vav, .Yod, .Dalet, .Kaf, .Alef],
    [.Ayin, .Vav, .Shin, .Qof]
  ]
theorem v2_315_pair : verseCount .Hebrew v2_315 = 33 ∧ verseTotal .Hebrew v2_315 = 1723 := ⟨rfl, rfl⟩

/-- Psalms 72:5 (Pym 27, 1861). -/
def v2_316 : VerseOf .Hebrew := [
    [.Yod, .Yod, .Resh, .Alef, .Vav, .KafFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Mem, .Shin],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Resh, .Het],
    [.Dalet, .Vav, .Resh],
    [.Dalet, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v2_316_pair : verseCount .Hebrew v2_316 = 27 ∧ verseTotal .Hebrew v2_316 = 1861 := ⟨rfl, rfl⟩

/-- Psalms 72:6 (Pym 26, 1472). -/
def v2_317 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Dalet],
    [.Kaf, .Mem, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.Gimel, .Zayin],
    [.Kaf, .Resh, .Bet, .Yod, .Bet, .Yod, .MemFinal],
    [.Zayin, .Resh, .Zayin, .Yod, .PeFinal],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v2_317_pair : verseCount .Hebrew v2_317 = 26 ∧ verseTotal .Hebrew v2_317 = 1472 := ⟨rfl, rfl⟩

/-- Psalms 72:7 (Pym 28, 1488). -/
def v2_318 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Resh, .Het],
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Resh, .Bet],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Yod],
    [.Yod, .Resh, .Het]
  ]
theorem v2_318_pair : verseCount .Hebrew v2_318 = 28 ∧ verseTotal .Hebrew v2_318 = 1488 := ⟨rfl, rfl⟩

/-- Psalms 72:8 (Pym 25, 1251). -/
def v2_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .He, .Resh],
    [.Ayin, .Dalet],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v2_319_pair : verseCount .Hebrew v2_319 = 25 ∧ verseTotal .Hebrew v2_319 = 1251 := ⟨rfl, rfl⟩

/-- Psalms 72:9 (Pym 28, 1091). -/
def v2_320 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Yod, .Kaf, .Resh, .Ayin, .Vav],
    [.Tsadi, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Bet, .Yod, .Vav],
    [.Ayin, .Pe, .Resh],
    [.Yod, .Lamed, .Het, .Kaf, .Vav]
  ]
theorem v2_320_pair : verseCount .Hebrew v2_320 = 28 ∧ verseTotal .Hebrew v2_320 = 1091 := ⟨rfl, rfl⟩

/-- Psalms 72:10 (Pym 44, 3129). -/
def v2_321 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Vav, .Alef, .Yod, .Yod, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Yod, .Shin, .Yod, .Bet, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Shin, .Bet, .Alef],
    [.Vav, .Samekh, .Bet, .Alef],
    [.Alef, .Shin, .Kaf, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav]
  ]
theorem v2_321_pair : verseCount .Hebrew v2_321 = 44 ∧ verseTotal .Hebrew v2_321 = 3129 := ⟨rfl, rfl⟩

/-- Psalms 72:11 (Pym 29, 1174). -/
def v2_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Ayin, .Bet, .Dalet, .Vav, .He, .Vav]
  ]
theorem v2_322_pair : verseCount .Hebrew v2_322 = 29 ∧ verseTotal .Hebrew v2_322 = 1174 := ⟨rfl, rfl⟩

/-- Psalms 72:12 (Pym 28, 1171). -/
def v2_323 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Yod, .Lamed],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Shin, .Vav, .Ayin],
    [.Vav, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Zayin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v2_323_pair : verseCount .Hebrew v2_323 = 28 ∧ verseTotal .Hebrew v2_323 = 1171 := ⟨rfl, rfl⟩

/-- Psalms 72:13 (Pym 31, 1644). -/
def v2_324 : VerseOf .Hebrew := [
    [.Yod, .Het, .Samekh],
    [.Ayin, .Lamed],
    [.Dalet, .Lamed],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Vav, .Nun, .Pe, .Shin, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Yod, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v2_324_pair : verseCount .Hebrew v2_324 = 31 ∧ verseTotal .Hebrew v2_324 = 1644 := ⟨rfl, rfl⟩

/-- Psalms 72:14 (Pym 31, 1692). -/
def v2_325 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Vav, .Mem, .Het, .Mem, .Samekh],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Yod, .Yod, .Qof, .Resh],
    [.Dalet, .Mem, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v2_325_pair : verseCount .Hebrew v2_325 = 31 ∧ verseTotal .Hebrew v2_325 = 1692 := ⟨rfl, rfl⟩

/-- Psalms 72:15 (Pym 44, 2389). -/
def v2_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Mem, .Zayin, .He, .Bet],
    [.Shin, .Bet, .Alef],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet, .Vav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Bet, .Resh, .Kaf, .Nun, .He, .Vav]
  ]
theorem v2_326_pair : verseCount .Hebrew v2_326 = 44 ∧ verseTotal .Hebrew v2_326 = 2389 := ⟨rfl, rfl⟩

/-- Psalms 72:16 (Pym 52, 4072). -/
def v2_327 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Pe, .Samekh, .Tav],
    [.Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Ayin, .Shin],
    [.Kaf, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Pe, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Yod, .Tsadi, .Vav],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Kaf, .Ayin, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_327_pair : verseCount .Hebrew v2_327 = 52 ∧ verseTotal .Hebrew v2_327 = 4072 := ⟨rfl, rfl⟩

/-- Psalms 72:17 (Pym 47, 3112). -/
def v2_328 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Shin, .Mem, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Mem, .Shin],
    [.Yod, .Nun, .Yod, .NunFinal],
    [.Shin, .Mem, .Vav],
    [.Vav, .Yod, .Tav, .Bet, .Resh, .Kaf, .Vav],
    [.Bet, .Vav],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Alef, .Shin, .Resh, .Vav, .He, .Vav]
  ]
theorem v2_328_pair : verseCount .Hebrew v2_328 = 47 ∧ verseTotal .Hebrew v2_328 = 3112 := ⟨rfl, rfl⟩

/-- Psalms 72:18 (Pym 35, 1911). -/
def v2_329 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .He],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v2_329_pair : verseCount .Hebrew v2_329 = 35 ∧ verseTotal .Hebrew v2_329 = 1911 := ⟨rfl, rfl⟩

/-- Psalms 72:19 (Pym 42, 1848). -/
def v2_330 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Vav, .KafFinal],
    [.Shin, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Mem, .NunFinal],
    [.Vav, .Alef, .Mem, .NunFinal]
  ]
theorem v2_330_pair : verseCount .Hebrew v2_330 = 42 ∧ verseTotal .Hebrew v2_330 = 1848 := ⟨rfl, rfl⟩

/-- Psalms 72:20 (Pym 16, 1358). -/
def v2_331 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .Vav],
    [.Tav, .Pe, .Lamed, .Vav, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod]
  ]
theorem v2_331_pair : verseCount .Hebrew v2_331 = 16 ∧ verseTotal .Hebrew v2_331 = 1358 := ⟨rfl, rfl⟩

/-- Psalms 73:1 (Pym 32, 1435). -/
def v2_332 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Alef, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Resh, .Yod],
    [.Lamed, .Bet, .Bet]
  ]
theorem v2_332_pair : verseCount .Hebrew v2_332 = 32 ∧ verseTotal .Hebrew v2_332 = 1435 := ⟨rfl, rfl⟩

/-- Psalms 73:2 (Pym 28, 1521). -/
def v2_333 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Nun, .Tet, .Vav, .Yod],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Kaf, .Alef, .Yod, .NunFinal],
    [.Shin, .Pe, .Kaf, .He],
    [.Alef, .Shin, .Resh, .Yod]
  ]
theorem v2_333_pair : verseCount .Hebrew v2_333 = 28 ∧ verseTotal .Hebrew v2_333 = 1521 := ⟨rfl, rfl⟩

/-- Psalms 73:3 (Pym 27, 1917). -/
def v2_334 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Bet, .He, .Vav, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Resh, .Alef, .He]
  ]
theorem v2_334_pair : verseCount .Hebrew v2_334 = 27 ∧ verseTotal .Hebrew v2_334 = 1917 := ⟨rfl, rfl⟩

/-- Psalms 73:4 (Pym 25, 1609). -/
def v2_335 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Resh, .Tsadi, .Bet, .Vav, .Tav],
    [.Lamed, .Mem, .Vav, .Tav, .MemFinal],
    [.Vav, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_335_pair : verseCount .Hebrew v2_335 = 25 ∧ verseTotal .Hebrew v2_335 = 1609 := ⟨rfl, rfl⟩

/-- Psalms 73:5 (Pym 26, 937). -/
def v2_336 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Mem, .Lamed],
    [.Alef, .Nun, .Vav, .Shin],
    [.Alef, .Yod, .Nun, .Mem, .Vav],
    [.Vav, .Ayin, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Gimel, .Ayin, .Vav]
  ]
theorem v2_336_pair : verseCount .Hebrew v2_336 = 26 ∧ verseTotal .Hebrew v2_336 = 937 := ⟨rfl, rfl⟩

/-- Psalms 73:6 (Pym 26, 1844). -/
def v2_337 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Ayin, .Nun, .Qof, .Tav, .Mem, .Vav],
    [.Gimel, .Alef, .Vav, .He],
    [.Yod, .Ayin, .Tet, .PeFinal],
    [.Shin, .Yod, .Tav],
    [.Het, .Mem, .Samekh],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_337_pair : verseCount .Hebrew v2_337 = 26 ∧ verseTotal .Hebrew v2_337 = 1844 := ⟨rfl, rfl⟩

/-- Psalms 73:7 (Pym 25, 1445). -/
def v2_338 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Het, .Lamed, .Bet],
    [.Ayin, .Yod, .Nun, .Mem, .Vav],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Mem, .Shin, .Kaf, .Yod, .Vav, .Tav],
    [.Lamed, .Bet, .Bet]
  ]
theorem v2_338_pair : verseCount .Hebrew v2_338 = 25 ∧ verseTotal .Hebrew v2_338 = 1445 := ⟨rfl, rfl⟩

/-- Psalms 73:8 (Pym 27, 1684). -/
def v2_339 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod, .Qof, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Resh, .Ayin],
    [.Ayin, .Shin, .Qof],
    [.Mem, .Mem, .Resh, .Vav, .MemFinal],
    [.Yod, .Dalet, .Bet, .Resh, .Vav]
  ]
theorem v2_339_pair : verseCount .Hebrew v2_339 = 27 ∧ verseTotal .Hebrew v2_339 = 1684 := ⟨rfl, rfl⟩

/-- Psalms 73:9 (Pym 26, 2413). -/
def v2_340 : VerseOf .Hebrew := [
    [.Shin, .Tav, .Vav],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Pe, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_340_pair : verseCount .Hebrew v2_340 = 26 ∧ verseTotal .Hebrew v2_340 = 2413 := ⟨rfl, rfl⟩

/-- Psalms 73:10 (Pym 26, 962). -/
def v2_341 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Shin, .Yod, .Bet],
    [.Ayin, .Mem, .Vav],
    [.He, .Lamed, .MemFinal],
    [.Vav, .Mem, .Yod],
    [.Mem, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Vav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_341_pair : verseCount .Hebrew v2_341 = 26 ∧ verseTotal .Hebrew v2_341 = 962 := ⟨rfl, rfl⟩

/-- Psalms 73:11 (Pym 26, 967). -/
def v2_342 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Kaf, .He],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Shin],
    [.Dalet, .Ayin, .He],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v2_342_pair : verseCount .Hebrew v2_342 = 26 ∧ verseTotal .Hebrew v2_342 = 967 := ⟨rfl, rfl⟩

/-- Psalms 73:12 (Pym 27, 1576). -/
def v2_343 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Lamed, .He],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Vav, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Shin, .Gimel, .Vav],
    [.Het, .Yod, .Lamed]
  ]
theorem v2_343_pair : verseCount .Hebrew v2_343 = 27 ∧ verseTotal .Hebrew v2_343 = 1576 := ⟨rfl, rfl⟩

/-- Psalms 73:13 (Pym 28, 1455). -/
def v2_344 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Resh, .Yod, .Qof],
    [.Zayin, .Kaf, .Yod, .Tav, .Yod],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Vav, .Alef, .Resh, .Het, .TsadiFinal],
    [.Bet, .Nun, .Qof, .Yod, .Vav, .NunFinal],
    [.Kaf, .Pe, .Yod]
  ]
theorem v2_344_pair : verseCount .Hebrew v2_344 = 28 ∧ verseTotal .Hebrew v2_344 = 1455 := ⟨rfl, rfl⟩

/-- Psalms 73:14 (Pym 27, 1494). -/
def v2_345 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Yod],
    [.Nun, .Gimel, .Vav, .Ayin],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Tav, .Vav, .Kaf, .Het, .Tav, .Yod],
    [.Lamed, .Bet, .Qof, .Resh, .Yod, .MemFinal]
  ]
theorem v2_345_pair : verseCount .Hebrew v2_345 = 27 ∧ verseTotal .Hebrew v2_345 = 1494 := ⟨rfl, rfl⟩

/-- Psalms 73:15 (Pym 30, 1875). -/
def v2_346 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Samekh, .Pe, .Resh, .He],
    [.Kaf, .Mem, .Vav],
    [.He, .Nun, .He],
    [.Dalet, .Vav, .Resh],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Bet, .Gimel, .Dalet, .Tav, .Yod]
  ]
theorem v2_346_pair : verseCount .Hebrew v2_346 = 30 ∧ verseTotal .Hebrew v2_346 = 1875 := ⟨rfl, rfl⟩

/-- Psalms 73:16 (Pym 24, 1532). -/
def v2_347 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Shin, .Bet, .He],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Mem, .Lamed],
    [.He, .Yod, .Alef],
    [.Bet, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v2_347_pair : verseCount .Hebrew v2_347 = 24 ∧ verseTotal .Hebrew v2_347 = 1532 := ⟨rfl, rfl⟩

/-- Psalms 73:17 (Pym 27, 1357). -/
def v2_348 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Nun, .He],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .Tav, .MemFinal]
  ]
theorem v2_348_pair : verseCount .Hebrew v2_348 = 27 ∧ verseTotal .Hebrew v2_348 = 1357 := ⟨rfl, rfl⟩

/-- Psalms 73:18 (Pym 27, 3091). -/
def v2_349 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.Tav, .Shin, .Yod, .Tav],
    [.Lamed, .Mem, .Vav],
    [.He, .Pe, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Vav, .Alef, .Vav, .Tav]
  ]
theorem v2_349_pair : verseCount .Hebrew v2_349 = 27 ∧ verseTotal .Hebrew v2_349 = 3091 := ⟨rfl, rfl⟩

/-- Psalms 73:19 (Pym 27, 1845). -/
def v2_350 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Shin, .Mem, .He],
    [.Kaf, .Resh, .Gimel, .Ayin],
    [.Samekh, .Pe, .Vav],
    [.Tav, .Mem, .Vav],
    [.Mem, .NunFinal],
    [.Bet, .Lamed, .He, .Vav, .Tav]
  ]
theorem v2_350_pair : verseCount .Hebrew v2_350 = 27 ∧ verseTotal .Hebrew v2_350 = 1845 := ⟨rfl, rfl⟩

/-- Psalms 73:20 (Pym 26, 1310). -/
def v2_351 : VerseOf .Hebrew := [
    [.Kaf, .Het, .Lamed, .Vav, .MemFinal],
    [.Mem, .He, .Qof, .Yod, .TsadiFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Tsadi, .Lamed, .Mem, .MemFinal],
    [.Tav, .Bet, .Zayin, .He]
  ]
theorem v2_351_pair : verseCount .Hebrew v2_351 = 26 ∧ verseTotal .Hebrew v2_351 = 1310 := ⟨rfl, rfl⟩

/-- Psalms 73:21 (Pym 24, 1911). -/
def v2_352 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tav, .Het, .Mem, .TsadiFinal],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav, .Tav, .Yod],
    [.Alef, .Shin, .Tav, .Vav, .Nun, .NunFinal]
  ]
theorem v2_352_pair : verseCount .Hebrew v2_352 = 24 ∧ verseTotal .Hebrew v2_352 = 1911 := ⟨rfl, rfl⟩

/-- Psalms 73:22 (Pym 26, 1469). -/
def v2_353 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Ayin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Dalet, .Ayin],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v2_353_pair : verseCount .Hebrew v2_353 = 26 ∧ verseTotal .Hebrew v2_353 = 1469 := ⟨rfl, rfl⟩

/-- Psalms 73:23 (Pym 23, 1203). -/
def v2_354 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Het, .Zayin, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Mem, .Yod, .Nun, .Yod]
  ]
theorem v2_354_pair : verseCount .Hebrew v2_354 = 23 ∧ verseTotal .Hebrew v2_354 = 1203 := ⟨rfl, rfl⟩

/-- Psalms 73:24 (Pym 23, 1915). -/
def v2_355 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tsadi, .Tav, .KafFinal],
    [.Tav, .Nun, .Het, .Nun, .Yod],
    [.Vav, .Alef, .Het, .Resh],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Tav, .Qof, .Het, .Nun, .Yod]
  ]
theorem v2_355_pair : verseCount .Hebrew v2_355 = 23 ∧ verseTotal .Hebrew v2_355 = 1915 := ⟨rfl, rfl⟩

/-- Psalms 73:25 (Pym 24, 1530). -/
def v2_356 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_356_pair : verseCount .Hebrew v2_356 = 24 ∧ verseTotal .Hebrew v2_356 = 1530 := ⟨rfl, rfl⟩

/-- Psalms 73:26 (Pym 34, 1372). -/
def v2_357 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .He],
    [.Shin, .Alef, .Resh, .Yod],
    [.Vav, .Lamed, .Bet, .Bet, .Yod],
    [.Tsadi, .Vav, .Resh],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Vav, .Het, .Lamed, .Qof, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_357_pair : verseCount .Hebrew v2_357 = 34 ∧ verseTotal .Hebrew v2_357 = 1372 := ⟨rfl, rfl⟩

/-- Psalms 73:27 (Pym 29, 1209). -/
def v2_358 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Resh, .Het, .Qof, .Yod, .KafFinal],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.He, .Tsadi, .Mem, .Tav, .He],
    [.Kaf, .Lamed],
    [.Zayin, .Vav, .Nun, .He],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v2_358_pair : verseCount .Hebrew v2_358 = 29 ∧ verseTotal .Hebrew v2_358 = 1209 := ⟨rfl, rfl⟩

/-- Psalms 73:28 (Pym 48, 2780). -/
def v2_359 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Qof, .Resh, .Bet, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.Tet, .Vav, .Bet],
    [.Shin, .Tav, .Yod],
    [.Bet, .Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Samekh, .Yod],
    [.Lamed, .Samekh, .Pe, .Resh],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v2_359_pair : verseCount .Hebrew v2_359 = 48 ∧ verseTotal .Hebrew v2_359 = 2780 := ⟨rfl, rfl⟩

/-- Psalms 74:1 (Pym 42, 2789). -/
def v2_360 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Lamed, .Mem, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Nun, .Het, .Tav],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Yod, .Ayin, .Shin, .NunFinal],
    [.Alef, .Pe, .KafFinal],
    [.Bet, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Resh, .Ayin, .Yod, .Tav, .KafFinal]
  ]
theorem v2_360_pair : verseCount .Hebrew v2_360 = 42 ∧ verseTotal .Hebrew v2_360 = 2789 := ⟨rfl, rfl⟩

/-- Psalms 74:2 (Pym 40, 3829). -/
def v2_361 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Ayin, .Dalet, .Tav, .KafFinal],
    [.Qof, .Nun, .Yod, .Tav],
    [.Qof, .Dalet, .MemFinal],
    [.Gimel, .Alef, .Lamed, .Tav],
    [.Shin, .Bet, .Tet],
    [.Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Zayin, .He],
    [.Shin, .Kaf, .Nun, .Tav],
    [.Bet, .Vav]
  ]
theorem v2_361_pair : verseCount .Hebrew v2_361 = 40 ∧ verseTotal .Hebrew v2_361 = 3829 := ⟨rfl, rfl⟩

/-- Psalms 74:3 (Pym 32, 2155). -/
def v2_362 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod, .Mem, .He],
    [.Pe, .Ayin, .Mem, .Yod, .KafFinal],
    [.Lamed, .Mem, .Shin, .Alef, .Vav, .Tav],
    [.Nun, .Tsadi, .Het],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin],
    [.Alef, .Vav, .Yod, .Bet],
    [.Bet, .Qof, .Dalet, .Shin]
  ]
theorem v2_362_pair : verseCount .Hebrew v2_362 = 32 ∧ verseTotal .Hebrew v2_362 = 2155 := ⟨rfl, rfl⟩

/-- Psalms 74:4 (Pym 30, 3274). -/
def v2_363 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Gimel, .Vav],
    [.Tsadi, .Resh, .Resh, .Yod, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.Mem, .Vav, .Ayin, .Dalet, .KafFinal],
    [.Shin, .Mem, .Vav],
    [.Alef, .Vav, .Tav, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav, .Tav]
  ]
theorem v2_363_pair : verseCount .Hebrew v2_363 = 30 ∧ verseTotal .Hebrew v2_363 = 3274 := ⟨rfl, rfl⟩

/-- Psalms 74:5 (Pym 26, 1332). -/
def v2_364 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Kaf, .Mem, .Bet, .Yod, .Alef],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Bet, .Samekh, .Bet, .KafFinal],
    [.Ayin, .TsadiFinal],
    [.Qof, .Resh, .Dalet, .Mem, .Vav, .Tav]
  ]
theorem v2_364_pair : verseCount .Hebrew v2_364 = 26 ∧ verseTotal .Hebrew v2_364 = 1332 := ⟨rfl, rfl⟩

/-- Psalms 74:6 (Pym 29, 2056). -/
def v2_365 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav],
    [.Pe, .Tav, .Vav, .Het, .Yod, .He],
    [.Yod, .Het, .Dalet],
    [.Bet, .Kaf, .Shin, .Yod, .Lamed],
    [.Vav, .Kaf, .Yod, .Lamed, .Pe, .Tav],
    [.Yod, .He, .Lamed, .Mem, .Vav, .NunFinal]
  ]
theorem v2_365_pair : verseCount .Hebrew v2_365 = 29 ∧ verseTotal .Hebrew v2_365 = 2056 := ⟨rfl, rfl⟩

/-- Psalms 74:7 (Pym 27, 2276). -/
def v2_366 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het, .Vav],
    [.Bet, .Alef, .Shin],
    [.Mem, .Qof, .Dalet, .Shin, .KafFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Het, .Lamed, .Lamed, .Vav],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v2_366_pair : verseCount .Hebrew v2_366 = 27 ∧ verseTotal .Hebrew v2_366 = 2276 := ⟨rfl, rfl⟩

/-- Psalms 74:8 (Pym 32, 1583). -/
def v2_367 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Vav],
    [.Bet, .Lamed, .Bet, .MemFinal],
    [.Nun, .Yod, .Nun, .MemFinal],
    [.Yod, .Het, .Dalet],
    [.Shin, .Resh, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_367_pair : verseCount .Hebrew v2_367 = 32 ∧ verseTotal .Hebrew v2_367 = 1583 := ⟨rfl, rfl⟩

/-- Psalms 74:9 (Pym 38, 2072). -/
def v2_368 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Tav, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Bet, .Yod, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tav, .Nun, .Vav],
    [.Yod, .Dalet, .Ayin],
    [.Ayin, .Dalet],
    [.Mem, .He]
  ]
theorem v2_368_pair : verseCount .Hebrew v2_368 = 38 ∧ verseTotal .Hebrew v2_368 = 2072 := ⟨rfl, rfl⟩

/-- Psalms 74:10 (Pym 31, 1906). -/
def v2_369 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Het, .Resh, .PeFinal],
    [.Tsadi, .Resh],
    [.Yod, .Nun, .Alef, .TsadiFinal],
    [.Alef, .Vav, .Yod, .Bet],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Nun, .Tsadi, .Het]
  ]
theorem v2_369_pair : verseCount .Hebrew v2_369 = 31 ∧ verseTotal .Hebrew v2_369 = 1906 := ⟨rfl, rfl⟩

/-- Psalms 74:11 (Pym 27, 1488). -/
def v2_370 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Shin, .Yod, .Bet],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Mem, .Qof, .Resh, .Bet],
    [.Het, .Vav, .Qof, .KafFinal],
    [.Kaf, .Lamed, .He]
  ]
theorem v2_370_pair : verseCount .Hebrew v2_370 = 27 ∧ verseTotal .Hebrew v2_370 = 1488 := ⟨rfl, rfl⟩

/-- Psalms 74:12 (Pym 31, 1948). -/
def v2_371 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Pe, .Ayin, .Lamed],
    [.Yod, .Shin, .Vav, .Ayin, .Vav, .Tav],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_371_pair : verseCount .Hebrew v2_371 = 31 ∧ verseTotal .Hebrew v2_371 = 1948 := ⟨rfl, rfl⟩

/-- Psalms 74:13 (Pym 34, 3609). -/
def v2_372 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Pe, .Vav, .Resh, .Resh, .Tav],
    [.Bet, .Ayin, .Zayin, .KafFinal],
    [.Yod, .MemFinal],
    [.Shin, .Bet, .Resh, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Tav, .Nun, .Yod, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v2_372_pair : verseCount .Hebrew v2_372 = 34 ∧ verseTotal .Hebrew v2_372 = 3609 := ⟨rfl, rfl⟩

/-- Psalms 74:14 (Pym 33, 3510). -/
def v2_373 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Resh, .Tsadi, .Tsadi, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Lamed, .Vav, .Yod, .Tav, .NunFinal],
    [.Tav, .Tav, .Nun, .Nun, .Vav],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Tsadi, .Yod, .Yod, .MemFinal]
  ]
theorem v2_373_pair : verseCount .Hebrew v2_373 = 33 ∧ verseTotal .Hebrew v2_373 = 3510 := ⟨rfl, rfl⟩

/-- Psalms 74:15 (Pym 32, 3483). -/
def v2_374 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Bet, .Qof, .Ayin, .Tav],
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Vav, .Nun, .Het, .Lamed],
    [.Alef, .Tav, .He],
    [.He, .Vav, .Bet, .Shin, .Tav],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Alef, .Yod, .Tav, .NunFinal]
  ]
theorem v2_374_pair : verseCount .Hebrew v2_374 = 32 ∧ verseTotal .Hebrew v2_374 = 3483 := ⟨rfl, rfl⟩

/-- Psalms 74:16 (Pym 30, 2102). -/
def v2_375 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .PeFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Alef, .Tav, .He],
    [.He, .Kaf, .Yod, .Nun, .Vav, .Tav],
    [.Mem, .Alef, .Vav, .Resh],
    [.Vav, .Shin, .Mem, .Shin]
  ]
theorem v2_375_pair : verseCount .Hebrew v2_375 = 30 ∧ verseTotal .Hebrew v2_375 = 2102 := ⟨rfl, rfl⟩

/-- Psalms 74:17 (Pym 33, 3331). -/
def v2_376 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.He, .Tsadi, .Bet, .Tav],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .Vav, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Qof, .Yod, .TsadiFinal],
    [.Vav, .Het, .Resh, .PeFinal],
    [.Alef, .Tav, .He],
    [.Yod, .Tsadi, .Resh, .Tav, .MemFinal]
  ]
theorem v2_376_pair : verseCount .Hebrew v2_376 = 33 ∧ verseTotal .Hebrew v2_376 = 3331 := ⟨rfl, rfl⟩

/-- Psalms 74:18 (Pym 30, 1673). -/
def v2_377 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Vav, .Yod, .Bet],
    [.Het, .Resh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .MemFinal],
    [.Nun, .Bet, .Lamed],
    [.Nun, .Alef, .Tsadi, .Vav],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v2_377_pair : verseCount .Hebrew v2_377 = 30 ∧ verseTotal .Hebrew v2_377 = 1673 := ⟨rfl, rfl⟩

/-- Psalms 74:19 (Pym 34, 3900). -/
def v2_378 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Het, .Yod, .Tav],
    [.Nun, .Pe, .Shin],
    [.Tav, .Vav, .Resh, .KafFinal],
    [.Het, .Yod, .Tav],
    [.Ayin, .Nun, .Yod, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Kaf, .Het],
    [.Lamed, .Nun, .Tsadi, .Het]
  ]
theorem v2_378_pair : verseCount .Hebrew v2_378 = 34 ∧ verseTotal .Hebrew v2_378 = 3900 := ⟨rfl, rfl⟩

/-- Psalms 74:20 (Pym 29, 1999). -/
def v2_379 : VerseOf .Hebrew := [
    [.He, .Bet, .Tet],
    [.Lamed, .Bet, .Resh, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Mem, .Het, .Shin, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Alef, .Vav, .Tav],
    [.Het, .Mem, .Samekh]
  ]
theorem v2_379_pair : verseCount .Hebrew v2_379 = 29 ∧ verseTotal .Hebrew v2_379 = 1999 := ⟨rfl, rfl⟩

/-- Psalms 74:21 (Pym 28, 1153). -/
def v2_380 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Shin, .Bet],
    [.Dalet, .KafFinal],
    [.Nun, .Kaf, .Lamed, .MemFinal],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Yod, .He, .Lamed, .Lamed, .Vav],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v2_380_pair : verseCount .Hebrew v2_380 = 28 ∧ verseTotal .Hebrew v2_380 = 1153 := ⟨rfl, rfl⟩

/-- Psalms 74:22 (Pym 37, 1914). -/
def v2_381 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Yod, .Bet, .He],
    [.Resh, .Yod, .Bet, .KafFinal],
    [.Zayin, .Kaf, .Resh],
    [.Het, .Resh, .Pe, .Tav, .KafFinal],
    [.Mem, .Nun, .Yod],
    [.Nun, .Bet, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v2_381_pair : verseCount .Hebrew v2_381 = 37 ∧ verseTotal .Hebrew v2_381 = 1914 := ⟨rfl, rfl⟩

/-- Psalms 74:23 (Pym 29, 2501). -/
def v2_382 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Kaf, .Het],
    [.Qof, .Vav, .Lamed],
    [.Tsadi, .Resh, .Resh, .Yod, .KafFinal],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Qof, .Mem, .Yod, .KafFinal],
    [.Ayin, .Lamed, .He],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v2_382_pair : verseCount .Hebrew v2_382 = 29 ∧ verseTotal .Hebrew v2_382 = 2501 := ⟨rfl, rfl⟩

/-- Psalms 75:1 (Pym 23, 2331). -/
def v2_383 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Het, .Tav],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Shin, .Yod, .Resh]
  ]
theorem v2_383_pair : verseCount .Hebrew v2_383 = 23 ∧ verseTotal .Hebrew v2_383 = 2331 := ⟨rfl, rfl⟩

/-- Psalms 75:2 (Pym 39, 1915). -/
def v2_384 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Yod, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Dalet, .Yod, .Nun, .Vav],
    [.Vav, .Qof, .Resh, .Vav, .Bet],
    [.Shin, .Mem, .KafFinal],
    [.Samekh, .Pe, .Resh, .Vav],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v2_384_pair : verseCount .Hebrew v2_384 = 39 ∧ verseTotal .Hebrew v2_384 = 1915 := ⟨rfl, rfl⟩

/-- Psalms 75:3 (Pym 22, 1310). -/
def v2_385 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Qof, .Het],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Pe, .Tet]
  ]
theorem v2_385_pair : verseCount .Hebrew v2_385 = 22 ∧ verseTotal .Hebrew v2_385 = 1310 := ⟨rfl, rfl⟩

/-- Psalms 75:4 (Pym 34, 2008). -/
def v2_386 : VerseOf .Hebrew := [
    [.Nun, .Mem, .Gimel, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Tav, .Kaf, .Nun, .Tav, .Yod],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .He],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_386_pair : verseCount .Hebrew v2_386 = 34 ∧ verseTotal .Hebrew v2_386 = 2008 := ⟨rfl, rfl⟩

/-- Psalms 75:5 (Pym 35, 2967). -/
def v2_387 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .He, .Vav, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .He, .Lamed, .Vav],
    [.Vav, .Lamed, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Qof, .Resh, .NunFinal]
  ]
theorem v2_387_pair : verseCount .Hebrew v2_387 = 35 ∧ verseTotal .Hebrew v2_387 = 2967 := ⟨rfl, rfl⟩

/-- Psalms 75:6 (Pym 30, 2894). -/
def v2_388 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Lamed, .Mem, .Resh, .Vav, .MemFinal],
    [.Qof, .Resh, .Nun, .Kaf, .MemFinal],
    [.Tav, .Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Tsadi, .Vav, .Alef, .Resh],
    [.Ayin, .Tav, .Qof]
  ]
theorem v2_388_pair : verseCount .Hebrew v2_388 = 30 ∧ verseTotal .Hebrew v2_388 = 2894 := ⟨rfl, rfl⟩

/-- Psalms 75:7 (Pym 27, 1174). -/
def v2_389 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Mem, .Vav, .Tsadi, .Alef],
    [.Vav, .Mem, .Mem, .Ayin, .Resh, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Resh, .Yod, .MemFinal]
  ]
theorem v2_389_pair : verseCount .Hebrew v2_389 = 27 ∧ verseTotal .Hebrew v2_389 = 1174 := ⟨rfl, rfl⟩

/-- Psalms 75:8 (Pym 24, 1225). -/
def v2_390 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Pe, .Tet],
    [.Zayin, .He],
    [.Yod, .Shin, .Pe, .Yod, .Lamed],
    [.Vav, .Zayin, .He],
    [.Yod, .Resh, .Yod, .MemFinal]
  ]
theorem v2_390_pair : verseCount .Hebrew v2_390 = 24 ∧ verseTotal .Hebrew v2_390 = 1225 := ⟨rfl, rfl⟩

/-- Psalms 75:9 (Pym 56, 3303). -/
def v2_391 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Vav, .Samekh],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Het, .Mem, .Resh],
    [.Mem, .Lamed, .Alef],
    [.Mem, .Samekh, .KafFinal],
    [.Vav, .Yod, .Gimel, .Resh],
    [.Mem, .Zayin, .He],
    [.Alef, .KafFinal],
    [.Shin, .Mem, .Resh, .Yod, .He],
    [.Yod, .Mem, .Tsadi, .Vav],
    [.Yod, .Shin, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Resh, .Shin, .Ayin, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v2_391_pair : verseCount .Hebrew v2_391 = 56 ∧ verseTotal .Hebrew v2_391 = 3303 := ⟨rfl, rfl⟩

/-- Psalms 75:10 (Pym 26, 766). -/
def v2_392 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Alef, .Zayin, .Mem, .Resh, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_392_pair : verseCount .Hebrew v2_392 = 26 ∧ verseTotal .Hebrew v2_392 = 766 := ⟨rfl, rfl⟩

/-- Psalms 75:11 (Pym 32, 2815). -/
def v2_393 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Qof, .Resh, .Nun, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Gimel, .Dalet, .Ayin],
    [.Tav, .Resh, .Vav, .Mem, .Mem, .Nun, .He],
    [.Qof, .Resh, .Nun, .Vav, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v2_393_pair : verseCount .Hebrew v2_393 = 32 ∧ verseTotal .Hebrew v2_393 = 2815 := ⟨rfl, rfl⟩

/-- Psalms 76:1 (Pym 23, 1707). -/
def v2_394 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Bet, .Nun, .Gimel, .Yod, .Nun, .Tav],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Shin, .Yod, .Resh]
  ]
theorem v2_394_pair : verseCount .Hebrew v2_394 = 23 ∧ verseTotal .Hebrew v2_394 = 1707 := ⟨rfl, rfl⟩

/-- Psalms 76:2 (Pym 28, 1180). -/
def v2_395 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Shin, .Mem, .Vav]
  ]
theorem v2_395_pair : verseCount .Hebrew v2_395 = 28 ∧ verseTotal .Hebrew v2_395 = 1180 := ⟨rfl, rfl⟩

/-- Psalms 76:3 (Pym 23, 1225). -/
def v2_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Lamed, .MemFinal],
    [.Samekh, .Kaf, .Vav],
    [.Vav, .Mem, .Ayin, .Vav, .Nun, .Tav, .Vav],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v2_396_pair : verseCount .Hebrew v2_396 = 23 ∧ verseTotal .Hebrew v2_396 = 1225 := ⟨rfl, rfl⟩

/-- Psalms 76:4 (Pym 29, 2770). -/
def v2_397 : VerseOf .Hebrew := [
    [.Shin, .Mem, .He],
    [.Shin, .Bet, .Resh],
    [.Resh, .Shin, .Pe, .Yod],
    [.Qof, .Shin, .Tav],
    [.Mem, .Gimel, .NunFinal],
    [.Vav, .Het, .Resh, .Bet],
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He],
    [.Samekh, .Lamed, .He]
  ]
theorem v2_397_pair : verseCount .Hebrew v2_397 = 29 ∧ verseTotal .Hebrew v2_397 = 2770 := ⟨rfl, rfl⟩

/-- Psalms 76:5 (Pym 19, 1622). -/
def v2_398 : VerseOf .Hebrew := [
    [.Nun, .Alef, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Alef, .Dalet, .Yod, .Resh],
    [.Mem, .He, .Resh, .Resh, .Yod],
    [.Tet, .Resh, .PeFinal]
  ]
theorem v2_398_pair : verseCount .Hebrew v2_398 = 19 ∧ verseTotal .Hebrew v2_398 = 1622 := ⟨rfl, rfl⟩

/-- Psalms 76:6 (Pym 42, 2616). -/
def v2_399 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Tav, .Vav, .Lamed, .Lamed, .Vav],
    [.Alef, .Bet, .Yod, .Resh, .Yod],
    [.Lamed, .Bet],
    [.Nun, .Mem, .Vav],
    [.Shin, .Nun, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed],
    [.Yod, .Dalet, .Yod, .He, .MemFinal]
  ]
theorem v2_399_pair : verseCount .Hebrew v2_399 = 42 ∧ verseTotal .Hebrew v2_399 = 2616 := ⟨rfl, rfl⟩
