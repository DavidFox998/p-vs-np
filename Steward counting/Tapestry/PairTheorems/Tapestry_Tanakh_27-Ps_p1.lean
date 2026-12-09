/-!
# The Tapestry — Tanakh 27-Ps, part 1 of 7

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


/-- Psalms 1:1 (Pym 55, 3910). -/
def v0_0 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Tsadi, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Bet, .Dalet, .Resh, .KafFinal],
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Vav, .Bet, .Mem, .Vav, .Shin, .Bet],
    [.Lamed, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 55 ∧ verseTotal .Hebrew v0_0 = 3910 := ⟨rfl, rfl⟩

/-- Psalms 1:2 (Pym 37, 2509). -/
def v0_1 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Het, .Pe, .Tsadi, .Vav],
    [.Vav, .Bet, .Tav, .Vav, .Resh, .Tav, .Vav],
    [.Yod, .He, .Gimel, .He],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 37 ∧ verseTotal .Hebrew v0_1 = 2509 := ⟨rfl, rfl⟩

/-- Psalms 1:3 (Pym 60, 4276). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Ayin, .TsadiFinal],
    [.Shin, .Tav, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Lamed, .Gimel, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Resh, .Yod, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Ayin, .Tav, .Vav],
    [.Vav, .Ayin, .Lamed, .He, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .Tsadi, .Lamed, .Yod, .Het]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 60 ∧ verseTotal .Hebrew v0_2 = 4276 := ⟨rfl, rfl⟩

/-- Psalms 1:4 (Pym 28, 2202). -/
def v0_3 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.He, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Kaf, .Mem, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Pe, .Nun, .Vav],
    [.Resh, .Vav, .Het]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 28 ∧ verseTotal .Hebrew v0_3 = 2202 := ⟨rfl, rfl⟩

/-- Psalms 1:5 (Pym 36, 2212). -/
def v0_4 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Mem, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Bet, .Ayin, .Dalet, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 36 ∧ verseTotal .Hebrew v0_4 = 2212 := ⟨rfl, rfl⟩

/-- Psalms 1:6 (Pym 32, 1881). -/
def v0_5 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Alef, .Bet, .Dalet]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 32 ∧ verseTotal .Hebrew v0_5 = 1881 := ⟨rfl, rfl⟩

/-- Psalms 2:1 (Pym 24, 1104). -/
def v0_6 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Resh, .Gimel, .Shin, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Gimel, .Vav],
    [.Resh, .Yod, .Qof]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 24 ∧ verseTotal .Hebrew v0_6 = 1104 := ⟨rfl, rfl⟩

/-- Psalms 2:2 (Pym 42, 1972). -/
def v0_7 : VerseOf .Hebrew := [
    [.Yod, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Resh, .Vav, .Zayin, .Nun, .Yod, .MemFinal],
    [.Nun, .Vav, .Samekh, .Dalet, .Vav],
    [.Yod, .Het, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Shin, .Yod, .Het, .Vav]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 42 ∧ verseTotal .Hebrew v0_7 = 1972 := ⟨rfl, rfl⟩

/-- Psalms 2:3 (Pym 33, 2859). -/
def v0_8 : VerseOf .Hebrew := [
    [.Nun, .Nun, .Tav, .Qof, .He],
    [.Alef, .Tav],
    [.Mem, .Vav, .Samekh, .Resh, .Vav, .Tav, .Yod, .Mem, .Vav],
    [.Vav, .Nun, .Shin, .Lamed, .Yod, .Kaf, .He],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Bet, .Tav, .Yod, .Mem, .Vav]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 33 ∧ verseTotal .Hebrew v0_8 = 2859 := ⟨rfl, rfl⟩

/-- Psalms 2:4 (Pym 24, 1382). -/
def v0_9 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Het, .Qof],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Lamed, .Ayin, .Gimel],
    [.Lamed, .Mem, .Vav]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 24 ∧ verseTotal .Hebrew v0_9 = 1382 := ⟨rfl, rfl⟩

/-- Psalms 2:5 (Pym 28, 771). -/
def v0_10 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Mem, .Vav],
    [.Bet, .Alef, .Pe, .Vav],
    [.Vav, .Bet, .Het, .Resh, .Vav, .Nun, .Vav],
    [.Yod, .Bet, .He, .Lamed, .Mem, .Vav]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 28 ∧ verseTotal .Hebrew v0_10 = 771 := ⟨rfl, rfl⟩

/-- Psalms 2:6 (Pym 25, 1582). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Nun, .Samekh, .Kaf, .Tav, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 25 ∧ verseTotal .Hebrew v0_11 = 1582 := ⟨rfl, rfl⟩

/-- Psalms 2:7 (Pym 38, 1857). -/
def v0_12 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Pe, .Resh, .He],
    [.Alef, .Lamed],
    [.Het, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Nun, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod, .KafFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 38 ∧ verseTotal .Hebrew v0_12 = 1857 := ⟨rfl, rfl⟩

/-- Psalms 2:8 (Pym 34, 2384). -/
def v0_13 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Lamed],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Vav, .Alef, .Het, .Zayin, .Tav, .KafFinal],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 34 ∧ verseTotal .Hebrew v0_13 = 2384 := ⟨rfl, rfl⟩

/-- Psalms 2:9 (Pym 25, 2308). -/
def v0_14 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Ayin, .MemFinal],
    [.Bet, .Shin, .Bet, .Tet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Kaf, .Kaf, .Lamed, .Yod],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.Tav, .Nun, .Pe, .Tsadi, .MemFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 25 ∧ verseTotal .Hebrew v0_14 = 2308 := ⟨rfl, rfl⟩

/-- Psalms 2:10 (Pym 27, 1959). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Shin, .Kaf, .Yod, .Lamed, .Vav],
    [.He, .Vav, .Samekh, .Resh, .Vav],
    [.Shin, .Pe, .Tet, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 27 ∧ verseTotal .Hebrew v0_15 = 1959 := ⟨rfl, rfl⟩

/-- Psalms 2:11 (Pym 25, 1063). -/
def v0_16 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Alef, .He],
    [.Vav, .Gimel, .Yod, .Lamed, .Vav],
    [.Bet, .Resh, .Ayin, .Dalet, .He]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 25 ∧ verseTotal .Hebrew v0_16 = 1063 := ⟨rfl, rfl⟩

/-- Psalms 2:12 (Pym 46, 2763). -/
def v0_17 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Qof, .Vav],
    [.Bet, .Resh],
    [.Pe, .NunFinal],
    [.Yod, .Alef, .Nun, .PeFinal],
    [.Vav, .Tav, .Alef, .Bet, .Dalet, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Ayin, .Resh],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Alef, .Pe, .Vav],
    [.Alef, .Shin, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Samekh, .Yod],
    [.Bet, .Vav]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 46 ∧ verseTotal .Hebrew v0_17 = 2763 := ⟨rfl, rfl⟩

/-- Psalms 3:1 (Pym 27, 1172). -/
def v0_18 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Bet, .Resh, .Het, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 27 ∧ verseTotal .Hebrew v0_18 = 1172 := ⟨rfl, rfl⟩

/-- Psalms 3:2 (Pym 23, 1131). -/
def v0_19 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .He],
    [.Resh, .Bet, .Vav],
    [.Tsadi, .Resh, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Qof, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 23 ∧ verseTotal .Hebrew v0_19 = 1131 := ⟨rfl, rfl⟩

/-- Psalms 3:3 (Pym 34, 2084). -/
def v0_20 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .He],
    [.Lamed, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 34 ∧ verseTotal .Hebrew v0_20 = 2084 := ⟨rfl, rfl⟩

/-- Psalms 3:4 (Pym 29, 1466). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Gimel, .NunFinal],
    [.Bet, .Ayin, .Dalet, .Yod],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Vav, .Mem, .Resh, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 29 ∧ verseTotal .Hebrew v0_21 = 1466 := ⟨rfl, rfl⟩

/-- Psalms 3:5 (Pym 30, 1451). -/
def v0_22 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .Ayin, .Nun, .Nun, .Yod],
    [.Mem, .He, .Resh],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 30 ∧ verseTotal .Hebrew v0_22 = 1451 := ⟨rfl, rfl⟩

/-- Psalms 3:6 (Pym 33, 2032). -/
def v0_23 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Shin, .Kaf, .Bet, .Tav, .Yod],
    [.Vav, .Alef, .Yod, .Shin, .Nun, .He],
    [.He, .Qof, .Yod, .Tsadi, .Vav, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Mem, .Kaf, .Nun, .Yod]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 33 ∧ verseTotal .Hebrew v0_23 = 2032 := ⟨rfl, rfl⟩

/-- Psalms 3:7 (Pym 27, 2394). -/
def v0_24 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Yod, .Resh, .Alef],
    [.Mem, .Resh, .Bet, .Bet, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Shin, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 27 ∧ verseTotal .Hebrew v0_24 = 2394 := ⟨rfl, rfl⟩

/-- Psalms 3:8 (Pym 48, 3543). -/
def v0_25 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Yod],
    [.He, .Kaf, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod],
    [.Lamed, .Het, .Yod],
    [.Shin, .Nun, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Shin, .Bet, .Resh, .Tav]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 48 ∧ verseTotal .Hebrew v0_25 = 3543 := ⟨rfl, rfl⟩

/-- Psalms 3:9 (Pym 24, 1419). -/
def v0_26 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Yod, .Shin, .Vav, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Resh, .Kaf, .Tav, .KafFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 24 ∧ verseTotal .Hebrew v0_26 = 1419 := ⟨rfl, rfl⟩

/-- Psalms 4:1 (Pym 21, 1076). -/
def v0_27 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Bet, .Nun, .Gimel, .Yod, .Nun, .Vav, .Tav],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 21 ∧ verseTotal .Hebrew v0_27 = 1076 := ⟨rfl, rfl⟩

/-- Psalms 4:2 (Pym 40, 3144). -/
def v0_28 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Resh, .Alef, .Yod],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Dalet, .Qof, .Yod],
    [.Bet, .Tsadi, .Resh],
    [.He, .Resh, .Het, .Bet, .Tav],
    [.Lamed, .Yod],
    [.Het, .Nun, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Tav, .Pe, .Lamed, .Tav, .Yod]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 40 ∧ verseTotal .Hebrew v0_28 = 3144 := ⟨rfl, rfl⟩

/-- Psalms 4:3 (Pym 40, 2365). -/
def v0_29 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Dalet],
    [.Mem, .He],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Lamed, .Kaf, .Lamed, .Mem, .He],
    [.Tav, .Alef, .He, .Bet, .Vav, .NunFinal],
    [.Resh, .Yod, .Qof],
    [.Tav, .Bet, .Qof, .Shin, .Vav],
    [.Kaf, .Zayin, .Bet],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 40 ∧ verseTotal .Hebrew v0_29 = 2365 := ⟨rfl, rfl⟩

/-- Psalms 4:4 (Pym 37, 1186). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.He, .Pe, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Yod, .Dalet],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Resh, .Alef, .Yod],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 37 ∧ verseTotal .Hebrew v0_30 = 1186 := ⟨rfl, rfl⟩

/-- Psalms 4:5 (Pym 37, 1693). -/
def v0_31 : VerseOf .Hebrew := [
    [.Resh, .Gimel, .Zayin, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tet, .Alef, .Vav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Bet, .Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Kaf, .MemFinal],
    [.Vav, .Dalet, .Mem, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 37 ∧ verseTotal .Hebrew v0_31 = 1693 := ⟨rfl, rfl⟩

/-- Psalms 4:6 (Pym 22, 332). -/
def v0_32 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het, .Vav],
    [.Zayin, .Bet, .Het, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Bet, .Tet, .Het, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 22 ∧ verseTotal .Hebrew v0_32 = 332 := ⟨rfl, rfl⟩

/-- Psalms 4:7 (Pym 38, 1551). -/
def v0_33 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Resh, .Alef, .Nun, .Vav],
    [.Tet, .Vav, .Bet],
    [.Nun, .Samekh, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Vav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 38 ∧ verseTotal .Hebrew v0_33 = 1551 := ⟨rfl, rfl⟩

/-- Psalms 4:8 (Pym 29, 3029). -/
def v0_34 : VerseOf .Hebrew := [
    [.Nun, .Tav, .Tav, .He],
    [.Shin, .Mem, .Het, .He],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Mem, .Ayin, .Tav],
    [.Dalet, .Gimel, .Nun, .MemFinal],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin, .MemFinal],
    [.Resh, .Bet, .Vav]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 29 ∧ verseTotal .Hebrew v0_34 = 3029 := ⟨rfl, rfl⟩

/-- Psalms 4:9 (Pym 43, 2430). -/
def v0_35 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Shin, .Kaf, .Bet, .He],
    [.Vav, .Alef, .Yod, .Shin, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .Dalet],
    [.Lamed, .Bet, .Tet, .Het],
    [.Tav, .Vav, .Shin, .Yod, .Bet, .Nun, .Yod]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 43 ∧ verseTotal .Hebrew v0_35 = 2430 := ⟨rfl, rfl⟩

/-- Psalms 5:1 (Pym 23, 1095). -/
def v0_36 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Alef, .Lamed],
    [.He, .Nun, .Het, .Yod, .Lamed, .Vav, .Tav],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 23 ∧ verseTotal .Hebrew v0_36 = 1095 := ⟨rfl, rfl⟩

/-- Psalms 5:2 (Pym 23, 453). -/
def v0_37 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Yod],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Nun, .He],
    [.He, .Gimel, .Yod, .Gimel, .Yod]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 23 ∧ verseTotal .Hebrew v0_37 = 453 := ⟨rfl, rfl⟩

/-- Psalms 5:3 (Pym 34, 1758). -/
def v0_38 : VerseOf .Hebrew := [
    [.He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Ayin, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .Pe, .Lamed, .Lamed]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 34 ∧ verseTotal .Hebrew v0_38 = 1758 := ⟨rfl, rfl⟩

/-- Psalms 5:4 (Pym 29, 2109). -/
def v0_39 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Resh],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Bet, .Qof, .Resh],
    [.Alef, .Ayin, .Resh, .KafFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Tsadi, .Pe, .He]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 29 ∧ verseTotal .Hebrew v0_39 = 2109 := ⟨rfl, rfl⟩

/-- Psalms 5:5 (Pym 23, 1780). -/
def v0_40 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Lamed],
    [.Het, .Pe, .TsadiFinal],
    [.Resh, .Shin, .Ayin],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Resh, .KafFinal],
    [.Resh, .Ayin]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 23 ∧ verseTotal .Hebrew v0_40 = 1780 := ⟨rfl, rfl⟩

/-- Psalms 5:6 (Pym 36, 1965). -/
def v0_41 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.He, .Vav, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Shin, .Nun, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 36 ∧ verseTotal .Hebrew v0_41 = 1965 := ⟨rfl, rfl⟩

/-- Psalms 5:7 (Pym 31, 1856). -/
def v0_42 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Bet, .Dalet],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Kaf, .Zayin, .Bet],
    [.Alef, .Yod, .Shin],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Resh, .Mem, .He],
    [.Yod, .Tav, .Ayin, .Bet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 31 ∧ verseTotal .Hebrew v0_42 = 1856 := ⟨rfl, rfl⟩

/-- Psalms 5:8 (Pym 41, 2678). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Resh, .Bet],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Alef, .Bet, .Vav, .Alef],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Alef, .Shin, .Tav, .Het, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Yod, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Bet, .Yod, .Resh, .Alef, .Tav, .KafFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 41 ∧ verseTotal .Hebrew v0_43 = 2678 := ⟨rfl, rfl⟩

/-- Psalms 5:9 (Pym 35, 2591). -/
def v0_44 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Nun, .Het, .Nun, .Yod],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Vav, .Resh, .Resh, .Yod],
    [.He, .Vav, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Dalet, .Resh, .Kaf, .KafFinal]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 35 ∧ verseTotal .Hebrew v0_44 = 2591 := ⟨rfl, rfl⟩

/-- Psalms 5:10 (Pym 47, 2819). -/
def v0_45 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Pe, .Yod, .He, .Vav],
    [.Nun, .Kaf, .Vav, .Nun, .He],
    [.Qof, .Resh, .Bet, .MemFinal],
    [.He, .Vav, .Vav, .Tav],
    [.Qof, .Bet, .Resh],
    [.Pe, .Tav, .Vav, .Het],
    [.Gimel, .Resh, .Vav, .Nun, .MemFinal],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Yod, .Het, .Lamed, .Yod, .Qof, .Vav, .NunFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 47 ∧ verseTotal .Hebrew v0_45 = 2819 := ⟨rfl, rfl⟩

/-- Psalms 5:11 (Pym 46, 2389). -/
def v0_46 : VerseOf .Hebrew := [
    [.He, .Alef, .Shin, .Yod, .Mem, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Mem, .Mem, .Ayin, .Tsadi, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Bet, .Resh, .Bet],
    [.Pe, .Shin, .Ayin, .Yod, .He, .MemFinal],
    [.He, .Dalet, .Yod, .Het, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Vav],
    [.Bet, .KafFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 46 ∧ verseTotal .Hebrew v0_46 = 2389 := ⟨rfl, rfl⟩

/-- Psalms 5:12 (Pym 48, 2272). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Samekh, .Yod],
    [.Bet, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Resh, .Nun, .Nun, .Vav],
    [.Vav, .Tav, .Samekh, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Tsadi, .Vav],
    [.Bet, .KafFinal],
    [.Alef, .He, .Bet, .Yod],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 48 ∧ verseTotal .Hebrew v0_47 = 2272 := ⟨rfl, rfl⟩

/-- Psalms 5:13 (Pym 31, 2534). -/
def v0_48 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Bet, .Resh, .KafFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tsadi, .Nun, .He],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Tav, .Ayin, .Tet, .Resh, .Nun, .Vav]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 31 ∧ verseTotal .Hebrew v0_48 = 2534 := ⟨rfl, rfl⟩

/-- Psalms 6:1 (Pym 30, 1991). -/
def v0_49 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Bet, .Nun, .Gimel, .Yod, .Nun, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod, .Tav],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 30 ∧ verseTotal .Hebrew v0_49 = 1991 := ⟨rfl, rfl⟩

/-- Psalms 6:2 (Pym 31, 1901). -/
def v0_50 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Alef, .Pe, .KafFinal],
    [.Tav, .Vav, .Kaf, .Yod, .Het, .Nun, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Het, .Mem, .Tav, .KafFinal],
    [.Tav, .Yod, .Samekh, .Resh, .Nun, .Yod]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 31 ∧ verseTotal .Hebrew v0_50 = 1901 := ⟨rfl, rfl⟩

/-- Psalms 6:3 (Pym 37, 1036). -/
def v0_51 : VerseOf .Hebrew := [
    [.Het, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Lamed, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Resh, .Pe, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Nun, .Bet, .He, .Lamed, .Vav],
    [.Ayin, .Tsadi, .Mem, .Yod]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 37 ∧ verseTotal .Hebrew v0_51 = 1036 := ⟨rfl, rfl⟩

/-- Psalms 6:4 (Pym 25, 1540). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Shin, .Yod],
    [.Nun, .Bet, .He, .Lamed, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 25 ∧ verseTotal .Hebrew v0_52 = 1540 := ⟨rfl, rfl⟩

/-- Psalms 6:5 (Pym 31, 1645). -/
def v0_53 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Het, .Lamed, .Tsadi, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Het, .Samekh, .Dalet, .KafFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 31 ∧ verseTotal .Hebrew v0_53 = 1645 := ⟨rfl, rfl⟩

/-- Psalms 6:6 (Pym 26, 1250). -/
def v0_54 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Mem, .Vav, .Tav],
    [.Zayin, .Kaf, .Resh, .KafFinal],
    [.Bet, .Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Yod],
    [.Yod, .Vav, .Dalet, .He],
    [.Lamed, .KafFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 26 ∧ verseTotal .Hebrew v0_54 = 1250 := ⟨rfl, rfl⟩

/-- Psalms 6:7 (Pym 40, 3076). -/
def v0_55 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Ayin, .Tav, .Yod],
    [.Bet, .Alef, .Nun, .Het, .Tav, .Yod],
    [.Alef, .Shin, .Het, .He],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Yod, .Lamed, .He],
    [.Mem, .Tet, .Tav, .Yod],
    [.Bet, .Dalet, .Mem, .Ayin, .Tav, .Yod],
    [.Ayin, .Resh, .Shin, .Yod],
    [.Alef, .Mem, .Samekh, .He]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 40 ∧ verseTotal .Hebrew v0_55 = 3076 := ⟨rfl, rfl⟩

/-- Psalms 6:8 (Pym 24, 2138). -/
def v0_56 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Shin, .He],
    [.Mem, .Kaf, .Ayin, .Samekh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Tav, .Qof, .He],
    [.Bet, .Kaf, .Lamed],
    [.Tsadi, .Vav, .Resh, .Resh, .Yod]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 24 ∧ verseTotal .Hebrew v0_56 = 2138 := ⟨rfl, rfl⟩

/-- Psalms 6:9 (Pym 33, 1353). -/
def v0_57 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Kaf, .Yod, .Yod]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 33 ∧ verseTotal .Hebrew v0_57 = 1353 := ⟨rfl, rfl⟩

/-- Psalms 6:10 (Pym 24, 2368). -/
def v0_58 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Het, .Nun, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Yod, .Qof, .Het]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 24 ∧ verseTotal .Hebrew v0_58 = 2368 := ⟨rfl, rfl⟩

/-- Psalms 6:11 (Pym 30, 1404). -/
def v0_59 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Yod, .Bet, .He, .Lamed, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod],
    [.Yod, .Shin, .Bet, .Vav],
    [.Yod, .Bet, .Shin, .Vav],
    [.Resh, .Gimel, .Ayin]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 30 ∧ verseTotal .Hebrew v0_59 = 1404 := ⟨rfl, rfl⟩

/-- Psalms 7:1 (Pym 35, 2284). -/
def v0_60 : VerseOf .Hebrew := [
    [.Shin, .Gimel, .Yod, .Vav, .NunFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Kaf, .Vav, .Shin],
    [.Bet, .NunFinal],
    [.Yod, .Mem, .Yod, .Nun, .Yod]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 35 ∧ verseTotal .Hebrew v0_60 = 2284 := ⟨rfl, rfl⟩

/-- Psalms 7:2 (Pym 36, 1618). -/
def v0_61 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Bet, .KafFinal],
    [.Het, .Samekh, .Yod, .Tav, .Yod],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Resh, .Dalet, .Pe, .Yod],
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .Nun, .Yod]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 36 ∧ verseTotal .Hebrew v0_61 = 1618 := ⟨rfl, rfl⟩

/-- Psalms 7:3 (Pym 26, 1722). -/
def v0_62 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Tet, .Resh, .PeFinal],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Pe, .Resh, .Qof],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 26 ∧ verseTotal .Hebrew v0_62 = 1722 := ⟨rfl, rfl⟩

/-- Psalms 7:4 (Pym 29, 1880). -/
def v0_63 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Ayin, .Vav, .Lamed],
    [.Bet, .Kaf, .Pe, .Yod]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 29 ∧ verseTotal .Hebrew v0_63 = 1880 := ⟨rfl, rfl⟩

/-- Psalms 7:5 (Pym 29, 2176). -/
def v0_64 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Gimel, .Mem, .Lamed, .Tav, .Yod],
    [.Shin, .Vav, .Lamed, .Mem, .Yod],
    [.Resh, .Ayin],
    [.Vav, .Alef, .Het, .Lamed, .Tsadi, .He],
    [.Tsadi, .Vav, .Resh, .Resh, .Yod],
    [.Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 29 ∧ verseTotal .Hebrew v0_64 = 2176 := ⟨rfl, rfl⟩

/-- Psalms 7:6 (Pym 45, 2640). -/
def v0_65 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Vav, .Yod, .Bet],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Yod, .Shin, .Gimel],
    [.Vav, .Yod, .Resh, .Mem, .Samekh],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 45 ∧ verseTotal .Hebrew v0_65 = 2640 := ⟨rfl, rfl⟩

/-- Psalms 7:7 (Pym 43, 3085). -/
def v0_66 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Pe, .KafFinal],
    [.He, .Nun, .Shin, .Alef],
    [.Bet, .Ayin, .Bet, .Resh, .Vav, .Tav],
    [.Tsadi, .Vav, .Resh, .Resh, .Yod],
    [.Vav, .Ayin, .Vav, .Resh, .He],
    [.Alef, .Lamed, .Yod],
    [.Mem, .Shin, .Pe, .Tet],
    [.Tsadi, .Vav, .Yod, .Tav]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 43 ∧ verseTotal .Hebrew v0_66 = 3085 := ⟨rfl, rfl⟩

/-- Psalms 7:8 (Pym 29, 1841). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Dalet, .Tav],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Tav, .Samekh, .Vav, .Bet, .Bet, .KafFinal],
    [.Vav, .Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Mem, .Resh, .Vav, .MemFinal],
    [.Shin, .Vav, .Bet, .He]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 29 ∧ verseTotal .Hebrew v0_67 = 1841 := ⟨rfl, rfl⟩

/-- Psalms 7:9 (Pym 34, 1545). -/
def v0_68 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Shin, .Pe, .Tet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tsadi, .Dalet, .Qof, .Yod],
    [.Vav, .Kaf, .Tav, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 34 ∧ verseTotal .Hebrew v0_68 = 1545 := ⟨rfl, rfl⟩

/-- Psalms 7:10 (Pym 46, 3196). -/
def v0_69 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Mem, .Resh],
    [.Nun, .Alef],
    [.Resh, .Ayin],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Tav, .Kaf, .Vav, .Nun, .NunFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Bet, .Het, .NunFinal],
    [.Lamed, .Bet, .Vav, .Tav],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 46 ∧ verseTotal .Hebrew v0_69 = 3196 := ⟨rfl, rfl⟩

/-- Psalms 7:11 (Pym 22, 1267). -/
def v0_70 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Yod, .Shin, .Resh, .Yod],
    [.Lamed, .Bet]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 22 ∧ verseTotal .Hebrew v0_70 = 1267 := ⟨rfl, rfl⟩

/-- Psalms 7:12 (Pym 25, 947). -/
def v0_71 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Vav, .Pe, .Tet],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Alef, .Lamed],
    [.Zayin, .Ayin, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 25 ∧ verseTotal .Hebrew v0_71 = 947 := ⟨rfl, rfl⟩

/-- Psalms 7:13 (Pym 31, 2138). -/
def v0_72 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Het, .Resh, .Bet, .Vav],
    [.Yod, .Lamed, .Tet, .Vav, .Shin],
    [.Qof, .Shin, .Tav, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Kaf, .Vav, .Nun, .Nun, .He]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 31 ∧ verseTotal .Hebrew v0_72 = 2138 := ⟨rfl, rfl⟩

/-- Psalms 7:14 (Pym 27, 1151). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Vav],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Vav, .Tav],
    [.Het, .Tsadi, .Yod, .Vav],
    [.Lamed, .Dalet, .Lamed, .Qof, .Yod, .MemFinal],
    [.Yod, .Pe, .Ayin, .Lamed]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 27 ∧ verseTotal .Hebrew v0_73 = 1151 := ⟨rfl, rfl⟩

/-- Psalms 7:15 (Pym 24, 1173). -/
def v0_74 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Het, .Bet, .Lamed],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .He, .Resh, .He],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .Yod, .Lamed, .Dalet],
    [.Shin, .Qof, .Resh]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 24 ∧ verseTotal .Hebrew v0_74 = 1173 := ⟨rfl, rfl⟩

/-- Psalms 7:16 (Pym 25, 1774). -/
def v0_75 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Resh],
    [.Kaf, .Resh, .He],
    [.Vav, .Yod, .Het, .Pe, .Resh, .He, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Bet, .Shin, .Het, .Tav],
    [.Yod, .Pe, .Ayin, .Lamed]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 25 ∧ verseTotal .Hebrew v0_75 = 1774 := ⟨rfl, rfl⟩

/-- Psalms 7:17 (Pym 28, 1621). -/
def v0_76 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Vav, .Bet],
    [.Ayin, .Mem, .Lamed, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Qof, .Dalet, .Qof, .Dalet, .Vav],
    [.Het, .Mem, .Samekh, .Vav],
    [.Yod, .Resh, .Dalet]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 28 ∧ verseTotal .Hebrew v0_76 = 1621 := ⟨rfl, rfl⟩

/-- Psalms 7:18 (Pym 30, 1053). -/
def v0_77 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tsadi, .Dalet, .Qof, .Vav],
    [.Vav, .Alef, .Zayin, .Mem, .Resh, .He],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 30 ∧ verseTotal .Hebrew v0_77 = 1053 := ⟨rfl, rfl⟩

/-- Psalms 8:1 (Pym 21, 1473). -/
def v0_78 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Tav, .Yod, .Tav],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 21 ∧ verseTotal .Hebrew v0_78 = 1473 := ⟨rfl, rfl⟩

/-- Psalms 8:2 (Pym 43, 2601). -/
def v0_79 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.Mem, .He],
    [.Alef, .Dalet, .Yod, .Resh],
    [.Shin, .Mem, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Nun, .He],
    [.He, .Vav, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 43 ∧ verseTotal .Hebrew v0_79 = 2601 := ⟨rfl, rfl⟩

/-- Psalms 8:3 (Pym 47, 3201). -/
def v0_80 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Yod],
    [.Ayin, .Vav, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Qof, .Yod, .MemFinal],
    [.Yod, .Samekh, .Dalet, .Tav],
    [.Ayin, .Zayin],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tsadi, .Vav, .Resh, .Resh, .Yod, .KafFinal],
    [.Lamed, .He, .Shin, .Bet, .Yod, .Tav],
    [.Alef, .Vav, .Yod, .Bet],
    [.Vav, .Mem, .Tav, .Nun, .Qof, .MemFinal]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 47 ∧ verseTotal .Hebrew v0_80 = 3201 := ⟨rfl, rfl⟩

/-- Psalms 8:4 (Pym 40, 2974). -/
def v0_81 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Resh, .Alef, .He],
    [.Shin, .Mem, .Yod, .KafFinal],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Alef, .Tsadi, .Bet, .Ayin, .Tav, .Yod, .KafFinal],
    [.Yod, .Resh, .Het],
    [.Vav, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Vav, .Nun, .Nun, .Tav, .He]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 40 ∧ verseTotal .Hebrew v0_81 = 2974 := ⟨rfl, rfl⟩

/-- Psalms 8:5 (Pym 28, 1888). -/
def v0_82 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .Nun, .Vav, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Zayin, .Kaf, .Resh, .Nun, .Vav],
    [.Vav, .Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Pe, .Qof, .Dalet, .Nun, .Vav]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 28 ∧ verseTotal .Hebrew v0_82 = 1888 := ⟨rfl, rfl⟩

/-- Psalms 8:6 (Pym 31, 1873). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Samekh, .Resh, .He, .Vav],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .He, .Dalet, .Resh],
    [.Tav, .Ayin, .Tet, .Resh, .He, .Vav]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 31 ∧ verseTotal .Hebrew v0_83 = 1873 := ⟨rfl, rfl⟩

/-- Psalms 8:7 (Pym 29, 3069). -/
def v0_84 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Shin, .Yod, .Lamed, .He, .Vav],
    [.Bet, .Mem, .Ayin, .Shin, .Yod],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Shin, .Tav, .He],
    [.Tav, .Het, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 29 ∧ verseTotal .Hebrew v0_84 = 3069 := ⟨rfl, rfl⟩

/-- Psalms 8:8 (Pym 23, 1218). -/
def v0_85 : VerseOf .Hebrew := [
    [.Tsadi, .Nun, .He],
    [.Vav, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Shin, .Dalet, .Yod]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 23 ∧ verseTotal .Hebrew v0_85 = 1218 := ⟨rfl, rfl⟩

/-- Psalms 8:9 (Pym 27, 1831). -/
def v0_86 : VerseOf .Hebrew := [
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Dalet, .Gimel, .Yod],
    [.He, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 27 ∧ verseTotal .Hebrew v0_86 = 1831 := ⟨rfl, rfl⟩

/-- Psalms 8:10 (Pym 26, 1115). -/
def v0_87 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.Mem, .He],
    [.Alef, .Dalet, .Yod, .Resh],
    [.Shin, .Mem, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 26 ∧ verseTotal .Hebrew v0_87 = 1115 := ⟨rfl, rfl⟩

/-- Psalms 9:1 (Pym 22, 1183). -/
def v0_88 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed, .Mem, .Vav, .Tav],
    [.Lamed, .Bet, .NunFinal],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 22 ∧ verseTotal .Hebrew v0_88 = 1183 := ⟨rfl, rfl⟩

/-- Psalms 9:2 (Pym 29, 1129). -/
def v0_89 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Samekh, .Pe, .Resh, .He],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 29 ∧ verseTotal .Hebrew v0_89 = 1129 := ⟨rfl, rfl⟩

/-- Psalms 9:3 (Pym 26, 1357). -/
def v0_90 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Mem, .Het, .He],
    [.Vav, .Alef, .Ayin, .Lamed, .Tsadi, .He],
    [.Bet, .KafFinal],
    [.Alef, .Zayin, .Mem, .Resh, .He],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 26 ∧ verseTotal .Hebrew v0_90 = 1357 := ⟨rfl, rfl⟩

/-- Psalms 9:4 (Pym 29, 1149). -/
def v0_91 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Vav, .Bet],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Alef, .Het, .Vav, .Resh],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 29 ∧ verseTotal .Hebrew v0_91 = 1149 := ⟨rfl, rfl⟩

/-- Psalms 9:5 (Pym 31, 2741). -/
def v0_92 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Vav, .Dalet, .Yod, .Nun, .Yod],
    [.Yod, .Shin, .Bet, .Tav],
    [.Lamed, .Kaf, .Samekh, .Alef],
    [.Shin, .Vav, .Pe, .Tet],
    [.Tsadi, .Dalet, .Qof]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 31 ∧ verseTotal .Hebrew v0_92 = 2741 := ⟨rfl, rfl⟩

/-- Psalms 9:6 (Pym 30, 2803). -/
def v0_93 : VerseOf .Hebrew := [
    [.Gimel, .Ayin, .Resh, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Bet, .Dalet, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Shin, .Mem, .MemFinal],
    [.Mem, .Het, .Yod, .Tav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 30 ∧ verseTotal .Hebrew v0_93 = 2803 := ⟨rfl, rfl⟩

/-- Psalms 9:7 (Pym 36, 3064). -/
def v0_94 : VerseOf .Hebrew := [
    [.He, .Alef, .Vav, .Yod, .Bet],
    [.Tav, .Mem, .Vav],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Nun, .Tav, .Shin, .Tav],
    [.Alef, .Bet, .Dalet],
    [.Zayin, .Kaf, .Resh, .MemFinal],
    [.He, .Mem, .He]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 36 ∧ verseTotal .Hebrew v0_94 = 3064 := ⟨rfl, rfl⟩

/-- Psalms 9:8 (Pym 26, 1192). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Kaf, .Vav, .Nun, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Kaf, .Samekh, .Alef, .Vav]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 26 ∧ verseTotal .Hebrew v0_95 = 1192 := ⟨rfl, rfl⟩

/-- Psalms 9:9 (Pym 31, 1842). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Pe, .Tet],
    [.Tav, .Bet, .Lamed],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 31 ∧ verseTotal .Hebrew v0_96 = 1842 := ⟨rfl, rfl⟩

/-- Psalms 9:10 (Pym 28, 2004). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Gimel, .Bet],
    [.Lamed, .Dalet, .KafFinal],
    [.Mem, .Shin, .Gimel, .Bet],
    [.Lamed, .Ayin, .Tav, .Vav, .Tav],
    [.Bet, .Tsadi, .Resh, .He]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 28 ∧ verseTotal .Hebrew v0_97 = 2004 := ⟨rfl, rfl⟩

/-- Psalms 9:11 (Pym 33, 1623). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Tet, .Het, .Vav],
    [.Bet, .KafFinal],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod],
    [.Shin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Tav],
    [.Dalet, .Resh, .Shin, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 33 ∧ verseTotal .Hebrew v0_98 = 1623 := ⟨rfl, rfl⟩

/-- Psalms 9:12 (Pym 34, 1529). -/
def v0_99 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Bet],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 34 ∧ verseTotal .Hebrew v0_99 = 1529 := ⟨rfl, rfl⟩

/-- Psalms 9:13 (Pym 30, 2501). -/
def v0_100 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Dalet, .Resh, .Shin],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Het],
    [.Tsadi, .Ayin, .Qof, .Tav],
    [.Ayin, .Nun, .Yod, .Yod, .MemFinal]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 30 ∧ verseTotal .Hebrew v0_100 = 2501 := ⟨rfl, rfl⟩

/-- Psalms 9:14 (Pym 35, 2343). -/
def v0_101 : VerseOf .Hebrew := [
    [.Het, .Nun, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .He],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Mem, .Shin, .Nun, .Alef, .Yod],
    [.Mem, .Resh, .Vav, .Mem, .Mem, .Yod],
    [.Mem, .Shin, .Ayin, .Resh, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 35 ∧ verseTotal .Hebrew v0_101 = 2343 := ⟨rfl, rfl⟩

/-- Psalms 9:15 (Pym 40, 3448). -/
def v0_102 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Samekh, .Pe, .Resh, .He],
    [.Kaf, .Lamed],
    [.Tav, .He, .Lamed, .Tav, .Yod, .KafFinal],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Gimel, .Yod, .Lamed, .He],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 40 ∧ verseTotal .Hebrew v0_102 = 3448 := ⟨rfl, rfl⟩

/-- Psalms 9:16 (Pym 34, 2634). -/
def v0_103 : VerseOf .Hebrew := [
    [.Tet, .Bet, .Ayin, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Shin, .Het, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Resh, .Shin, .Tav],
    [.Zayin, .Vav],
    [.Tet, .Mem, .Nun, .Vav],
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.Resh, .Gimel, .Lamed, .MemFinal]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 34 ∧ verseTotal .Hebrew v0_103 = 2634 := ⟨rfl, rfl⟩

/-- Psalms 9:17 (Pym 38, 2453). -/
def v0_104 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Shin, .He],
    [.Bet, .Pe, .Ayin, .Lamed],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Nun, .Vav, .Qof, .Shin],
    [.Resh, .Shin, .Ayin],
    [.He, .Gimel, .Yod, .Vav, .NunFinal],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 38 ∧ verseTotal .Hebrew v0_104 = 2453 := ⟨rfl, rfl⟩

/-- Psalms 9:18 (Pym 31, 1849). -/
def v0_105 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Shin, .Kaf, .Het, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 31 ∧ verseTotal .Hebrew v0_105 = 1849 := ⟨rfl, rfl⟩

/-- Psalms 9:19 (Pym 33, 2239). -/
def v0_106 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Yod, .Shin, .Kaf, .Het],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Tav, .Qof, .Vav, .Tav],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Tav, .Alef, .Bet, .Dalet],
    [.Lamed, .Ayin, .Dalet]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 33 ∧ verseTotal .Hebrew v0_106 = 2239 := ⟨rfl, rfl⟩

/-- Psalms 9:20 (Pym 32, 1376). -/
def v0_107 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Zayin],
    [.Alef, .Nun, .Vav, .Shin],
    [.Yod, .Shin, .Pe, .Tet, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 32 ∧ verseTotal .Hebrew v0_107 = 1376 := ⟨rfl, rfl⟩

/-- Psalms 9:21 (Pym 33, 1718). -/
def v0_108 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Resh, .He],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Nun, .Vav, .Shin],
    [.He, .Mem, .He],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 33 ∧ verseTotal .Hebrew v0_108 = 1718 := ⟨rfl, rfl⟩

/-- Psalms 10:1 (Pym 30, 2684). -/
def v0_109 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Bet, .Resh, .Het, .Vav, .Qof],
    [.Tav, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Tav, .Vav, .Tav],
    [.Bet, .Tsadi, .Resh, .He]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 30 ∧ verseTotal .Hebrew v0_109 = 2684 := ⟨rfl, rfl⟩

/-- Psalms 10:2 (Pym 32, 2876). -/
def v0_110 : VerseOf .Hebrew := [
    [.Bet, .Gimel, .Alef, .Vav, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Yod, .Dalet, .Lamed, .Qof],
    [.Ayin, .Nun, .Yod],
    [.Yod, .Tav, .Pe, .Shin, .Vav],
    [.Bet, .Mem, .Zayin, .Mem, .Vav, .Tav],
    [.Zayin, .Vav],
    [.Het, .Shin, .Bet, .Vav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 32 ∧ verseTotal .Hebrew v0_110 = 2876 := ⟨rfl, rfl⟩

/-- Psalms 10:3 (Pym 32, 2565). -/
def v0_111 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Lamed, .Lamed],
    [.Resh, .Shin, .Ayin],
    [.Ayin, .Lamed],
    [.Tav, .Alef, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Bet, .Tsadi, .Ayin],
    [.Bet, .Resh, .KafFinal],
    [.Nun, .Alef, .TsadiFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 32 ∧ verseTotal .Hebrew v0_111 = 2565 := ⟨rfl, rfl⟩

/-- Psalms 10:4 (Pym 33, 1939). -/
def v0_112 : VerseOf .Hebrew := [
    [.Resh, .Shin, .Ayin],
    [.Kaf, .Gimel, .Bet, .He],
    [.Alef, .Pe, .Vav],
    [.Bet, .Lamed],
    [.Yod, .Dalet, .Resh, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Zayin, .Mem, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 33 ∧ verseTotal .Hebrew v0_112 = 1939 := ⟨rfl, rfl⟩

/-- Psalms 10:5 (Pym 44, 2381). -/
def v0_113 : VerseOf .Hebrew := [
    [.Yod, .Het, .Yod, .Lamed, .Vav],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Mem, .Nun, .Gimel, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.Tsadi, .Vav, .Resh, .Resh, .Yod, .Vav],
    [.Yod, .Pe, .Yod, .Het],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 44 ∧ verseTotal .Hebrew v0_113 = 2381 := ⟨rfl, rfl⟩

/-- Psalms 10:6 (Pym 27, 1617). -/
def v0_114 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Bet, .Lamed],
    [.Alef, .Mem, .Vav, .Tet],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Resh, .Ayin]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 27 ∧ verseTotal .Hebrew v0_114 = 1617 := ⟨rfl, rfl⟩

/-- Psalms 10:7 (Pym 34, 2729). -/
def v0_115 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Pe, .Yod, .He, .Vav],
    [.Mem, .Lamed, .Alef],
    [.Vav, .Mem, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Tav, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Lamed, .Shin, .Vav, .Nun, .Vav],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .Alef, .Vav, .NunFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 34 ∧ verseTotal .Hebrew v0_115 = 2729 := ⟨rfl, rfl⟩

/-- Psalms 10:8 (Pym 42, 2510). -/
def v0_116 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet],
    [.Bet, .Mem, .Alef, .Resh, .Bet],
    [.Het, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Samekh, .Tav, .Resh, .Yod, .MemFinal],
    [.Yod, .He, .Resh, .Gimel],
    [.Nun, .Qof, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Lamed, .Het, .Lamed, .Kaf, .He],
    [.Yod, .Tsadi, .Pe, .Nun, .Vav]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 42 ∧ verseTotal .Hebrew v0_116 = 2510 := ⟨rfl, rfl⟩

/-- Psalms 10:9 (Pym 47, 3227). -/
def v0_117 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Resh, .Bet],
    [.Bet, .Mem, .Samekh, .Tav, .Resh],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Bet, .Samekh, .Kaf, .He],
    [.Yod, .Alef, .Resh, .Bet],
    [.Lamed, .Het, .Tet, .Vav, .PeFinal],
    [.Ayin, .Nun, .Yod],
    [.Yod, .Het, .Tet, .PeFinal],
    [.Ayin, .Nun, .Yod],
    [.Bet, .Mem, .Shin, .Kaf, .Vav],
    [.Bet, .Resh, .Shin, .Tav, .Vav]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 47 ∧ verseTotal .Hebrew v0_117 = 3227 := ⟨rfl, rfl⟩

/-- Psalms 10:10 (Pym 24, 852). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Kaf, .He],
    [.Yod, .Shin, .Het],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Bet, .Ayin, .Tsadi, .Vav, .Mem, .Yod, .Vav],
    [.Het, .Lamed, .Kaf, .Alef, .Yod, .MemFinal]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 24 ∧ verseTotal .Hebrew v0_118 = 852 := ⟨rfl, rfl⟩

/-- Psalms 10:11 (Pym 30, 1877). -/
def v0_119 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Shin, .Kaf, .Het],
    [.Alef, .Lamed],
    [.He, .Samekh, .Tav, .Yod, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Bet, .Lamed],
    [.Resh, .Alef, .He],
    [.Lamed, .Nun, .Tsadi, .Het]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 30 ∧ verseTotal .Hebrew v0_119 = 1877 := ⟨rfl, rfl⟩

/-- Psalms 10:12 (Pym 27, 1532). -/
def v0_120 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Nun, .Shin, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Kaf, .Het],
    [.Ayin, .Nun, .Yod, .Yod, .MemFinal]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 27 ∧ verseTotal .Hebrew v0_120 = 1532 := ⟨rfl, rfl⟩

/-- Psalms 10:13 (Pym 28, 2158). -/
def v0_121 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Nun, .Alef, .TsadiFinal],
    [.Resh, .Shin, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Resh, .Shin]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 28 ∧ verseTotal .Hebrew v0_121 = 2158 := ⟨rfl, rfl⟩

/-- Psalms 10:14 (Pym 54, 4477). -/
def v0_122 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .Kaf, .Ayin, .Samekh],
    [.Tav, .Bet, .Yod, .Tet],
    [.Lamed, .Tav, .Tav],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .Ayin, .Zayin, .Bet],
    [.Het, .Lamed, .Kaf, .He],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Alef, .Tav, .He],
    [.He, .Yod, .Yod, .Tav],
    [.Ayin, .Vav, .Zayin, .Resh]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 54 ∧ verseTotal .Hebrew v0_122 = 4477 := ⟨rfl, rfl⟩

/-- Psalms 10:15 (Pym 28, 3680). -/
def v0_123 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Resh],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Resh, .Ayin],
    [.Tav, .Dalet, .Resh, .Vav, .Shin],
    [.Resh, .Shin, .Ayin, .Vav],
    [.Bet, .Lamed],
    [.Tav, .Mem, .Tsadi, .Alef]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 28 ∧ verseTotal .Hebrew v0_123 = 3680 := ⟨rfl, rfl⟩

/-- Psalms 10:16 (Pym 27, 751). -/
def v0_124 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Bet, .Dalet, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 27 ∧ verseTotal .Hebrew v0_124 = 751 := ⟨rfl, rfl⟩

/-- Psalms 10:17 (Pym 33, 3261). -/
def v0_125 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Vav, .Tav],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Bet, .MemFinal],
    [.Tav, .Qof, .Shin, .Yod, .Bet],
    [.Alef, .Zayin, .Nun, .KafFinal]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 33 ∧ verseTotal .Hebrew v0_125 = 3261 := ⟨rfl, rfl⟩

/-- Psalms 10:18 (Pym 35, 2316). -/
def v0_126 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Pe, .Tet],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Dalet, .KafFinal],
    [.Bet, .Lamed],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Ayin, .Resh, .TsadiFinal],
    [.Alef, .Nun, .Vav, .Shin],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 35 ∧ verseTotal .Hebrew v0_126 = 2316 := ⟨rfl, rfl⟩

/-- Psalms 11:1 (Pym 44, 2633). -/
def v0_127 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Yod, .Tav, .Yod],
    [.Alef, .Yod, .KafFinal],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Nun, .Pe, .Shin, .Yod],
    [.Nun, .Vav, .Dalet, .Vav],
    [.He, .Resh, .Kaf, .MemFinal],
    [.Tsadi, .Pe, .Vav, .Resh]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 44 ∧ verseTotal .Hebrew v0_127 = 2633 := ⟨rfl, rfl⟩

/-- Psalms 11:2 (Pym 51, 4172). -/
def v0_128 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.He, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Dalet, .Resh, .Kaf, .Vav, .NunFinal],
    [.Qof, .Shin, .Tav],
    [.Kaf, .Vav, .Nun, .Nun, .Vav],
    [.Het, .Tsadi, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Tav, .Resh],
    [.Lamed, .Yod, .Resh, .Vav, .Tav],
    [.Bet, .Mem, .Vav],
    [.Alef, .Pe, .Lamed],
    [.Lamed, .Yod, .Shin, .Resh, .Yod],
    [.Lamed, .Bet]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 51 ∧ verseTotal .Hebrew v0_128 = 4172 := ⟨rfl, rfl⟩

/-- Psalms 11:3 (Pym 22, 1901). -/
def v0_129 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Shin, .Tav, .Vav, .Tav],
    [.Yod, .He, .Resh, .Samekh, .Vav, .NunFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .He],
    [.Pe, .Ayin, .Lamed]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 22 ∧ verseTotal .Hebrew v0_129 = 1901 := ⟨rfl, rfl⟩

/-- Psalms 11:4 (Pym 52, 1684). -/
def v0_130 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Yod, .Het, .Zayin, .Vav],
    [.Ayin, .Pe, .Ayin, .Pe, .Yod, .Vav],
    [.Yod, .Bet, .Het, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 52 ∧ verseTotal .Hebrew v0_130 = 1684 := ⟨rfl, rfl⟩

/-- Psalms 11:5 (Pym 31, 1790). -/
def v0_131 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Bet, .Het, .NunFinal],
    [.Vav, .Resh, .Shin, .Ayin],
    [.Vav, .Alef, .He, .Bet],
    [.Het, .Mem, .Samekh],
    [.Shin, .Nun, .Alef, .He],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 31 ∧ verseTotal .Hebrew v0_131 = 1790 := ⟨rfl, rfl⟩

/-- Psalms 11:6 (Pym 40, 3546). -/
def v0_132 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Pe, .Het, .Yod, .MemFinal],
    [.Alef, .Shin],
    [.Vav, .Gimel, .Pe, .Resh, .Yod, .Tav],
    [.Vav, .Resh, .Vav, .Het],
    [.Zayin, .Lamed, .Ayin, .Pe, .Vav, .Tav],
    [.Mem, .Nun, .Tav],
    [.Kaf, .Vav, .Samekh, .MemFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 40 ∧ verseTotal .Hebrew v0_132 = 3546 := ⟨rfl, rfl⟩

/-- Psalms 11:7 (Pym 30, 1595). -/
def v0_133 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Qof, .Vav, .Tav],
    [.Alef, .He, .Bet],
    [.Yod, .Shin, .Resh],
    [.Yod, .Het, .Zayin, .Vav],
    [.Pe, .Nun, .Yod, .Mem, .Vav]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 30 ∧ verseTotal .Hebrew v0_133 = 1595 := ⟨rfl, rfl⟩

/-- Psalms 12:1 (Pym 23, 1470). -/
def v0_134 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod, .Tav],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 23 ∧ verseTotal .Hebrew v0_134 = 1470 := ⟨rfl, rfl⟩

/-- Psalms 12:2 (Pym 37, 1247). -/
def v0_135 : VerseOf .Hebrew := [
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Gimel, .Mem, .Resh],
    [.Het, .Samekh, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Pe, .Samekh, .Vav],
    [.Alef, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 37 ∧ verseTotal .Hebrew v0_135 = 1247 := ⟨rfl, rfl⟩

/-- Psalms 12:3 (Pym 36, 3140). -/
def v0_136 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Alef],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Shin, .Pe, .Tav],
    [.Het, .Lamed, .Qof, .Vav, .Tav],
    [.Bet, .Lamed, .Bet],
    [.Vav, .Lamed, .Bet],
    [.Yod, .Dalet, .Bet, .Resh, .Vav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 36 ∧ verseTotal .Hebrew v0_136 = 3140 := ⟨rfl, rfl⟩

/-- Psalms 12:4 (Pym 33, 3515). -/
def v0_137 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Shin, .Pe, .Tav, .Yod],
    [.Het, .Lamed, .Qof, .Vav, .Tav],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Mem, .Dalet, .Bet, .Resh, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 33 ∧ verseTotal .Hebrew v0_137 = 3515 := ⟨rfl, rfl⟩

/-- Psalms 12:5 (Pym 37, 2979). -/
def v0_138 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Lamed, .Shin, .Nun, .Nun, .Vav],
    [.Nun, .Gimel, .Bet, .Yod, .Resh],
    [.Shin, .Pe, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Mem, .Yod],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 37 ∧ verseTotal .Hebrew v0_138 = 2979 := ⟨rfl, rfl⟩

/-- Psalms 12:6 (Pym 49, 3370). -/
def v0_139 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Dalet],
    [.Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Mem, .Alef, .Nun, .Qof, .Tav],
    [.Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Ayin, .Tav, .He],
    [.Alef, .Qof, .Vav, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Yod, .Tav],
    [.Bet, .Yod, .Shin, .Ayin],
    [.Yod, .Pe, .Yod, .Het],
    [.Lamed, .Vav]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 49 ∧ verseTotal .Hebrew v0_139 = 3370 := ⟨rfl, rfl⟩

/-- Psalms 12:7 (Pym 45, 4008). -/
def v0_140 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh, .Vav, .Tav],
    [.Tet, .He, .Resh, .Vav, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Tsadi, .Resh, .Vav, .PeFinal],
    [.Bet, .Ayin, .Lamed, .Yod, .Lamed],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Zayin, .Qof, .Qof],
    [.Shin, .Bet, .Ayin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 45 ∧ verseTotal .Hebrew v0_140 = 4008 := ⟨rfl, rfl⟩

/-- Psalms 12:8 (Pym 30, 2652). -/
def v0_141 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Mem, .Resh, .MemFinal],
    [.Tav, .Tsadi, .Resh, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Vav, .Resh],
    [.Zayin, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 30 ∧ verseTotal .Hebrew v0_141 = 2652 := ⟨rfl, rfl⟩

/-- Psalms 12:9 (Pym 30, 2055). -/
def v0_142 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Yod, .Bet],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Tav, .He, .Lamed, .Kaf, .Vav, .NunFinal],
    [.Kaf, .Resh, .MemFinal],
    [.Zayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 30 ∧ verseTotal .Hebrew v0_142 = 2055 := ⟨rfl, rfl⟩

/-- Psalms 13:1 (Pym 14, 555). -/
def v0_143 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 14 ∧ verseTotal .Hebrew v0_143 = 555 := ⟨rfl, rfl⟩

/-- Psalms 13:2 (Pym 38, 2993). -/
def v0_144 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Kaf, .Het, .Nun, .Yod],
    [.Nun, .Tsadi, .Het],
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Tav, .Samekh, .Tav, .Yod, .Resh],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 38 ∧ verseTotal .Hebrew v0_144 = 2993 := ⟨rfl, rfl⟩

/-- Psalms 13:3 (Pym 47, 2579). -/
def v0_145 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Alef, .Shin, .Yod, .Tav],
    [.Ayin, .Tsadi, .Vav, .Tav],
    [.Bet, .Nun, .Pe, .Shin, .Yod],
    [.Yod, .Gimel, .Vav, .NunFinal],
    [.Bet, .Lamed, .Bet, .Bet, .Yod],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Yod, .Resh, .Vav, .MemFinal],
    [.Alef, .Yod, .Bet, .Yod],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 47 ∧ verseTotal .Hebrew v0_145 = 2579 := ⟨rfl, rfl⟩

/-- Psalms 13:4 (Pym 36, 1586). -/
def v0_146 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Tet, .He],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Yod, .Resh, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Pe, .NunFinal],
    [.Alef, .Yod, .Shin, .NunFinal],
    [.He, .Mem, .Vav, .Tav]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 36 ∧ verseTotal .Hebrew v0_146 = 1586 := ⟨rfl, rfl⟩

/-- Psalms 13:5 (Pym 30, 1325). -/
def v0_147 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Bet, .Yod],
    [.Yod, .Kaf, .Lamed, .Tav, .Yod, .Vav],
    [.Tsadi, .Resh, .Yod],
    [.Yod, .Gimel, .Yod, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Vav, .Tet]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 30 ∧ verseTotal .Hebrew v0_147 = 1325 := ⟨rfl, rfl⟩

/-- Psalms 13:6 (Pym 45, 2268). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Het, .Samekh, .Dalet, .KafFinal],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.Yod, .Gimel, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Gimel, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 45 ∧ verseTotal .Hebrew v0_148 = 2268 := ⟨rfl, rfl⟩

/-- Psalms 14:1 (Pym 53, 2592). -/
def v0_149 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Mem, .Resh],
    [.Nun, .Bet, .Lamed],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Shin, .Het, .Yod, .Tav, .Vav],
    [.He, .Tav, .Ayin, .Yod, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 53 ∧ verseTotal .Hebrew v0_149 = 2592 := ⟨rfl, rfl⟩

/-- Psalms 14:2 (Pym 45, 3501). -/
def v0_150 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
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
theorem v0_150_pair : verseCount .Hebrew v0_150 = 45 ∧ verseTotal .Hebrew v0_150 = 3501 := ⟨rfl, rfl⟩

/-- Psalms 14:3 (Pym 31, 1008). -/
def v0_151 : VerseOf .Hebrew := [
    [.He, .Kaf, .Lamed],
    [.Samekh, .Resh],
    [.Yod, .Het, .Dalet, .Vav],
    [.Nun, .Alef, .Lamed, .Het, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Tet, .Vav, .Bet],
    [.Alef, .Yod, .NunFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 31 ∧ verseTotal .Hebrew v0_151 = 1008 := ⟨rfl, rfl⟩

/-- Psalms 14:4 (Pym 40, 1103). -/
def v0_152 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Alef, .Kaf, .Lamed, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef, .Vav]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 40 ∧ verseTotal .Hebrew v0_152 = 1103 := ⟨rfl, rfl⟩

/-- Psalms 14:5 (Pym 24, 1062). -/
def v0_153 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Pe, .Het, .Dalet, .Vav],
    [.Pe, .Het, .Dalet],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Dalet, .Vav, .Resh],
    [.Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 24 ∧ verseTotal .Hebrew v0_153 = 1062 := ⟨rfl, rfl⟩

/-- Psalms 14:6 (Pym 22, 1583). -/
def v0_154 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .Tav],
    [.Ayin, .Nun, .Yod],
    [.Tav, .Bet, .Yod, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Samekh, .He, .Vav]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 22 ∧ verseTotal .Hebrew v0_154 = 1583 := ⟨rfl, rfl⟩

/-- Psalms 14:7 (Pym 51, 4317). -/
def v0_155 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Shin, .Vav, .Ayin, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Vav, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Gimel, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Yod, .Shin, .Mem, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 51 ∧ verseTotal .Hebrew v0_155 = 4317 := ⟨rfl, rfl⟩

/-- Psalms 15:1 (Pym 37, 1751). -/
def v0_156 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Bet, .Alef, .He, .Lamed, .KafFinal],
    [.Mem, .Yod],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Bet, .He, .Resh],
    [.Qof, .Dalet, .Shin, .KafFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 37 ∧ verseTotal .Hebrew v0_156 = 1751 := ⟨rfl, rfl⟩

/-- Psalms 15:2 (Pym 27, 1626). -/
def v0_157 : VerseOf .Hebrew := [
    [.He, .Vav, .Lamed, .KafFinal],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Vav, .Pe, .Ayin, .Lamed],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Mem, .Tav],
    [.Bet, .Lamed, .Bet, .Bet, .Vav]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 27 ∧ verseTotal .Hebrew v0_157 = 1626 := ⟨rfl, rfl⟩

/-- Psalms 15:3 (Pym 40, 2831). -/
def v0_158 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Resh, .Gimel, .Lamed],
    [.Ayin, .Lamed],
    [.Lamed, .Shin, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .He],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Resh, .Ayin, .He],
    [.Vav, .Het, .Resh, .Pe, .He],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Bet, .Vav]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 40 ∧ verseTotal .Hebrew v0_158 = 2831 := ⟨rfl, rfl⟩

/-- Psalms 15:4 (Pym 43, 2067). -/
def v0_159 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Zayin, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Nun, .Mem, .Alef, .Samekh],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Kaf, .Bet, .Dalet],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .He, .Resh, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Resh]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 43 ∧ verseTotal .Hebrew v0_159 = 2067 := ⟨rfl, rfl⟩

/-- Psalms 15:5 (Pym 44, 2499). -/
def v0_160 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .Pe, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Shin, .KafFinal],
    [.Vav, .Shin, .Het, .Dalet],
    [.Ayin, .Lamed],
    [.Nun, .Qof, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 44 ∧ verseTotal .Hebrew v0_160 = 2499 := ⟨rfl, rfl⟩

/-- Psalms 16:1 (Pym 24, 1715). -/
def v0_161 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Tav, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Shin, .Mem, .Resh, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Yod],
    [.Het, .Samekh, .Yod, .Tav, .Yod],
    [.Bet, .KafFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 24 ∧ verseTotal .Hebrew v0_161 = 1715 := ⟨rfl, rfl⟩

/-- Psalms 16:2 (Pym 27, 1757). -/
def v0_162 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav, .He],
    [.Tet, .Vav, .Bet, .Tav, .Yod],
    [.Bet, .Lamed],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 27 ∧ verseTotal .Hebrew v0_162 = 1757 := ⟨rfl, rfl⟩

/-- Psalms 16:3 (Pym 31, 1845). -/
def v0_163 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Dalet, .Vav, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Dalet, .Yod, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .Yod],
    [.Bet, .MemFinal]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 31 ∧ verseTotal .Hebrew v0_163 = 1845 := ⟨rfl, rfl⟩

/-- Psalms 16:4 (Pym 51, 4095). -/
def v0_164 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Bet, .Vav],
    [.Ayin, .Tsadi, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Mem, .He, .Resh, .Vav],
    [.Bet, .Lamed],
    [.Alef, .Samekh, .Yod, .KafFinal],
    [.Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Mem, .Dalet, .MemFinal],
    [.Vav, .Bet, .Lamed],
    [.Alef, .Shin, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Yod]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 51 ∧ verseTotal .Hebrew v0_164 = 4095 := ⟨rfl, rfl⟩

/-- Psalms 16:5 (Pym 29, 1897). -/
def v0_165 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Mem, .Nun, .Tav],
    [.Het, .Lamed, .Qof, .Yod],
    [.Vav, .Kaf, .Vav, .Samekh, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Vav, .Mem, .Yod, .KafFinal],
    [.Gimel, .Vav, .Resh, .Lamed, .Yod]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 29 ∧ verseTotal .Hebrew v0_165 = 1897 := ⟨rfl, rfl⟩

/-- Psalms 16:6 (Pym 30, 1772). -/
def v0_166 : VerseOf .Hebrew := [
    [.Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Lamed, .Yod],
    [.Bet, .Nun, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .PeFinal],
    [.Nun, .Het, .Lamed, .Tav],
    [.Shin, .Pe, .Resh, .He],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 30 ∧ verseTotal .Hebrew v0_166 = 1772 := ⟨rfl, rfl⟩

/-- Psalms 16:7 (Pym 37, 2750). -/
def v0_167 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Tsadi, .Nun, .Yod],
    [.Alef, .PeFinal],
    [.Lamed, .Yod, .Lamed, .Vav, .Tav],
    [.Yod, .Samekh, .Resh, .Vav, .Nun, .Yod],
    [.Kaf, .Lamed, .Yod, .Vav, .Tav, .Yod]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 37 ∧ verseTotal .Hebrew v0_167 = 2750 := ⟨rfl, rfl⟩

/-- Psalms 16:8 (Pym 32, 1581). -/
def v0_168 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Yod, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Mem, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Bet, .Lamed],
    [.Alef, .Mem, .Vav, .Tet]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 32 ∧ verseTotal .Hebrew v0_168 = 1581 := ⟨rfl, rfl⟩

/-- Psalms 16:9 (Pym 32, 1603). -/
def v0_169 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Het],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Alef, .PeFinal],
    [.Bet, .Shin, .Resh, .Yod],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Bet, .Tet, .Het]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 32 ∧ verseTotal .Hebrew v0_169 = 1603 := ⟨rfl, rfl⟩

/-- Psalms 16:10 (Pym 35, 3675). -/
def v0_170 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Het, .Samekh, .Yod, .Dalet, .KafFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Shin, .Het, .Tav]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 35 ∧ verseTotal .Hebrew v0_170 = 3675 := ⟨rfl, rfl⟩

/-- Psalms 16:11 (Pym 42, 3360). -/
def v0_171 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod],
    [.Alef, .Resh, .Het],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Mem, .Het, .Vav, .Tav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Nun, .Ayin, .Mem, .Vav, .Tav],
    [.Bet, .Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Nun, .Tsadi, .Het]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 42 ∧ verseTotal .Hebrew v0_171 = 3360 := ⟨rfl, rfl⟩

/-- Psalms 17:1 (Pym 51, 4382). -/
def v0_172 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Lamed, .He],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Shin, .Mem, .Ayin, .He],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Qof],
    [.He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Resh, .Nun, .Tav, .Yod],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Bet, .Lamed, .Alef],
    [.Shin, .Pe, .Tav, .Yod],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 51 ∧ verseTotal .Hebrew v0_172 = 4382 := ⟨rfl, rfl⟩

/-- Psalms 17:2 (Pym 31, 2010). -/
def v0_173 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Tav, .Het, .Zayin, .Yod, .Nun, .He],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 31 ∧ verseTotal .Hebrew v0_173 = 2010 := ⟨rfl, rfl⟩

/-- Psalms 17:3 (Pym 39, 3415). -/
def v0_174 : VerseOf .Hebrew := [
    [.Bet, .Het, .Nun, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Pe, .Qof, .Dalet, .Tav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Tsadi, .Resh, .Pe, .Tav, .Nun, .Yod],
    [.Bet, .Lamed],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Zayin, .Mem, .Tav, .Yod],
    [.Bet, .Lamed],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Pe, .Yod]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 39 ∧ verseTotal .Hebrew v0_174 = 3415 := ⟨rfl, rfl⟩

/-- Psalms 17:4 (Pym 35, 3685). -/
def v0_175 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Shin, .Pe, .Tav, .Yod, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Shin, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Pe, .Resh, .Yod, .TsadiFinal]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 35 ∧ verseTotal .Hebrew v0_175 = 3685 := ⟨rfl, rfl⟩

/-- Psalms 17:5 (Pym 27, 1895). -/
def v0_176 : VerseOf .Hebrew := [
    [.Tav, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh, .Yod],
    [.Bet, .Mem, .Ayin, .Gimel, .Lamed, .Vav, .Tav, .Yod, .KafFinal],
    [.Bet, .Lamed],
    [.Nun, .Mem, .Vav, .Tet, .Vav],
    [.Pe, .Ayin, .Mem, .Yod]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 27 ∧ verseTotal .Hebrew v0_176 = 1895 := ⟨rfl, rfl⟩

/-- Psalms 17:6 (Pym 34, 2626). -/
def v0_177 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Nun, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Tet],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Lamed, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Mem, .Resh, .Tav, .Yod]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 34 ∧ verseTotal .Hebrew v0_177 = 2626 := ⟨rfl, rfl⟩

/-- Psalms 17:7 (Pym 34, 1620). -/
def v0_178 : VerseOf .Hebrew := [
    [.He, .Pe, .Lamed, .He],
    [.Het, .Samekh, .Dalet, .Yod, .KafFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Het, .Vav, .Samekh, .Yod, .MemFinal],
    [.Mem, .Mem, .Tav, .Qof, .Vav, .Mem, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .Nun, .KafFinal]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 34 ∧ verseTotal .Hebrew v0_178 = 1620 := ⟨rfl, rfl⟩

/-- Psalms 17:8 (Pym 31, 2951). -/
def v0_179 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh, .Nun, .Yod],
    [.Kaf, .Alef, .Yod, .Shin, .Vav, .NunFinal],
    [.Bet, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.Bet, .Tsadi, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod, .KafFinal],
    [.Tav, .Samekh, .Tav, .Yod, .Resh, .Nun, .Yod]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 31 ∧ verseTotal .Hebrew v0_179 = 2951 := ⟨rfl, rfl⟩

/-- Psalms 17:9 (Pym 32, 1954). -/
def v0_180 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Zayin, .Vav],
    [.Shin, .Dalet, .Vav, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod],
    [.Bet, .Nun, .Pe, .Shin],
    [.Yod, .Qof, .Yod, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 32 ∧ verseTotal .Hebrew v0_180 = 1954 := ⟨rfl, rfl⟩

/-- Psalms 17:10 (Pym 22, 1115). -/
def v0_181 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Bet, .Mem, .Vav],
    [.Samekh, .Gimel, .Resh, .Vav],
    [.Pe, .Yod, .Mem, .Vav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Gimel, .Alef, .Vav, .Tav]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 22 ∧ verseTotal .Hebrew v0_181 = 1115 := ⟨rfl, rfl⟩

/-- Psalms 17:11 (Pym 35, 2871). -/
def v0_182 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod, .Nun, .Vav],
    [.Ayin, .Tav, .He],
    [.Samekh, .Bet, .Bet, .Vav, .Nun, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Yod, .Tav, .Vav],
    [.Lamed, .Nun, .Tet, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 35 ∧ verseTotal .Hebrew v0_182 = 2871 := ⟨rfl, rfl⟩

/-- Psalms 17:12 (Pym 36, 2247). -/
def v0_183 : VerseOf .Hebrew := [
    [.Dalet, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Yod, .Kaf, .Samekh, .Vav, .PeFinal],
    [.Lamed, .Tet, .Resh, .Vav, .PeFinal],
    [.Vav, .Kaf, .Kaf, .Pe, .Yod, .Resh],
    [.Yod, .Shin, .Bet],
    [.Bet, .Mem, .Samekh, .Tav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 36 ∧ verseTotal .Hebrew v0_183 = 2247 := ⟨rfl, rfl⟩

/-- Psalms 17:13 (Pym 39, 2192). -/
def v0_184 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Mem, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.He, .Kaf, .Resh, .Yod, .Ayin, .He, .Vav],
    [.Pe, .Lamed, .Tet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Resh, .Shin, .Ayin],
    [.Het, .Resh, .Bet, .KafFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 39 ∧ verseTotal .Hebrew v0_184 = 2192 := ⟨rfl, rfl⟩

/-- Psalms 17:14 (Pym 71, 3724). -/
def v0_185 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Tav, .Yod, .MemFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Tav, .Yod, .MemFinal],
    [.Mem, .Het, .Lamed, .Dalet],
    [.Het, .Lamed, .Qof, .MemFinal],
    [.Bet, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Yod, .Nun, .KafFinal],
    [.Tav, .Mem, .Lamed, .Alef],
    [.Bet, .Tet, .Nun, .MemFinal],
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Yod, .Het, .Vav],
    [.Yod, .Tav, .Resh, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 71 ∧ verseTotal .Hebrew v0_185 = 3724 := ⟨rfl, rfl⟩

/-- Psalms 17:15 (Pym 31, 1939). -/
def v0_186 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Alef, .Het, .Zayin, .He],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin, .Bet, .Ayin, .He],
    [.Bet, .He, .Qof, .Yod, .TsadiFinal],
    [.Tav, .Mem, .Vav, .Nun, .Tav, .KafFinal]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 31 ∧ verseTotal .Hebrew v0_186 = 1939 := ⟨rfl, rfl⟩

/-- Psalms 18:1 (Pym 77, 3955). -/
def v0_187 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .Vav],
    [.Mem, .Kaf, .PeFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 77 ∧ verseTotal .Hebrew v0_187 = 3955 := ⟨rfl, rfl⟩

/-- Psalms 18:2 (Pym 18, 677). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Het, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Zayin, .Qof, .Yod]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 18 ∧ verseTotal .Hebrew v0_188 = 677 := ⟨rfl, rfl⟩

/-- Psalms 18:3 (Pym 51, 2560). -/
def v0_189 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Lamed, .Ayin, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Dalet, .Tav, .Yod],
    [.Vav, .Mem, .Pe, .Lamed, .Tet, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Alef, .Het, .Samekh, .He],
    [.Bet, .Vav],
    [.Mem, .Gimel, .Nun, .Yod],
    [.Vav, .Qof, .Resh, .NunFinal],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Mem, .Shin, .Gimel, .Bet, .Yod]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 51 ∧ verseTotal .Hebrew v0_189 = 2560 := ⟨rfl, rfl⟩

/-- Psalms 18:4 (Pym 23, 929). -/
def v0_190 : VerseOf .Hebrew := [
    [.Mem, .He, .Lamed, .Lamed],
    [.Alef, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .NunFinal],
    [.Alef, .Yod, .Bet, .Yod],
    [.Alef, .Vav, .Shin, .Ayin]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 23 ∧ verseTotal .Hebrew v0_190 = 929 := ⟨rfl, rfl⟩

/-- Psalms 18:5 (Pym 30, 1517). -/
def v0_191 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Pe, .Vav, .Nun, .Yod],
    [.Het, .Bet, .Lamed, .Yod],
    [.Mem, .Vav, .Tav],
    [.Vav, .Nun, .Het, .Lamed, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Yod, .Bet, .Ayin, .Tav, .Vav, .Nun, .Yod]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 30 ∧ verseTotal .Hebrew v0_191 = 1517 := ⟨rfl, rfl⟩

/-- Psalms 18:6 (Pym 28, 1629). -/
def v0_192 : VerseOf .Hebrew := [
    [.Het, .Bet, .Lamed, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Samekh, .Bet, .Bet, .Vav, .Nun, .Yod],
    [.Qof, .Dalet, .Mem, .Vav, .Nun, .Yod],
    [.Mem, .Vav, .Qof, .Shin, .Yod],
    [.Mem, .Vav, .Tav]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 28 ∧ verseTotal .Hebrew v0_192 = 1629 := ⟨rfl, rfl⟩

/-- Psalms 18:7 (Pym 59, 3250). -/
def v0_193 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Shin, .Vav, .Ayin],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Mem, .He, .Yod, .Kaf, .Lamed, .Vav],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Vav, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Tav, .Bet, .Vav, .Alef],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Vav]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 59 ∧ verseTotal .Hebrew v0_193 = 3250 := ⟨rfl, rfl⟩

/-- Psalms 18:8 (Pym 43, 3732). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Ayin, .Shin],
    [.Vav, .Tav, .Resh, .Ayin, .Shin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Vav, .Samekh, .Dalet, .Yod],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Gimel, .Zayin, .Vav],
    [.Vav, .Yod, .Tav, .Gimel, .Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Het, .Resh, .He],
    [.Lamed, .Vav]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 43 ∧ verseTotal .Hebrew v0_194 = 3732 := ⟨rfl, rfl⟩

/-- Psalms 18:9 (Pym 34, 2013). -/
def v0_195 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.Ayin, .Shin, .NunFinal],
    [.Bet, .Alef, .Pe, .Vav],
    [.Vav, .Alef, .Shin],
    [.Mem, .Pe, .Yod, .Vav],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Gimel, .Het, .Lamed, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 34 ∧ verseTotal .Hebrew v0_195 = 2013 := ⟨rfl, rfl⟩

/-- Psalms 18:10 (Pym 24, 2078). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Vav, .Ayin, .Resh, .Pe, .Lamed],
    [.Tav, .Het, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 24 ∧ verseTotal .Hebrew v0_196 = 2078 := ⟨rfl, rfl⟩

/-- Psalms 18:11 (Pym 28, 1227). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Resh, .Vav, .Bet],
    [.Vav, .Yod, .Ayin, .PeFinal],
    [.Vav, .Yod, .Dalet, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod],
    [.Resh, .Vav, .Het]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 28 ∧ verseTotal .Hebrew v0_197 = 1227 := ⟨rfl, rfl⟩

/-- Psalms 18:12 (Pym 37, 4044). -/
def v0_198 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Tav],
    [.Het, .Shin, .KafFinal],
    [.Samekh, .Tav, .Resh, .Vav],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Samekh, .Kaf, .Tav, .Vav],
    [.Het, .Shin, .Kaf, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Bet, .Yod],
    [.Shin, .Het, .Qof, .Yod, .MemFinal]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 37 ∧ verseTotal .Hebrew v0_198 = 4044 := ⟨rfl, rfl⟩

/-- Psalms 18:13 (Pym 26, 1091). -/
def v0_199 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Gimel, .He],
    [.Nun, .Gimel, .Dalet, .Vav],
    [.Ayin, .Bet, .Yod, .Vav],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Resh, .Dalet],
    [.Vav, .Gimel, .Het, .Lamed, .Yod],
    [.Alef, .Shin]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 26 ∧ verseTotal .Hebrew v0_199 = 1091 := ⟨rfl, rfl⟩

/-- Psalms 18:14 (Pym 36, 2076). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Yod, .Tav, .NunFinal],
    [.Qof, .Lamed, .Vav],
    [.Bet, .Resh, .Dalet],
    [.Vav, .Gimel, .Het, .Lamed, .Yod],
    [.Alef, .Shin]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 36 ∧ verseTotal .Hebrew v0_200 = 2076 := ⟨rfl, rfl⟩

/-- Psalms 18:15 (Pym 28, 1365). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Tsadi, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Yod, .Tsadi, .MemFinal],
    [.Vav, .Bet, .Resh, .Qof, .Yod, .MemFinal],
    [.Resh, .Bet],
    [.Vav, .Yod, .He, .Mem, .MemFinal]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 28 ∧ verseTotal .Hebrew v0_201 = 1365 := ⟨rfl, rfl⟩

/-- Psalms 18:16 (Pym 48, 3421). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Pe, .Yod, .Qof, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Lamed, .Vav],
    [.Mem, .Vav, .Samekh, .Dalet, .Vav, .Tav],
    [.Tav, .Bet, .Lamed],
    [.Mem, .Gimel, .Ayin, .Resh, .Tav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Nun, .Shin, .Mem, .Tav],
    [.Resh, .Vav, .Het],
    [.Alef, .Pe, .KafFinal]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 48 ∧ verseTotal .Hebrew v0_202 = 3421 := ⟨rfl, rfl⟩

/-- Psalms 18:17 (Pym 27, 1644). -/
def v0_203 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het],
    [.Mem, .Mem, .Resh, .Vav, .MemFinal],
    [.Yod, .Qof, .Het, .Nun, .Yod],
    [.Yod, .Mem, .Shin, .Nun, .Yod],
    [.Mem, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 27 ∧ verseTotal .Hebrew v0_203 = 1644 := ⟨rfl, rfl⟩

/-- Psalms 18:18 (Pym 29, 1054). -/
def v0_204 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Mem, .Alef, .Yod, .Bet, .Yod],
    [.Ayin, .Zayin],
    [.Vav, .Mem, .Shin, .Nun, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Tsadi, .Vav],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 29 ∧ verseTotal .Hebrew v0_204 = 1054 := ⟨rfl, rfl⟩

/-- Psalms 18:19 (Pym 30, 890). -/
def v0_205 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Dalet, .Mem, .Vav, .Nun, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .Yod],
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Shin, .Ayin, .NunFinal],
    [.Lamed, .Yod]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 30 ∧ verseTotal .Hebrew v0_205 = 890 := ⟨rfl, rfl⟩

/-- Psalms 18:20 (Pym 26, 881). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Yod],
    [.Lamed, .Mem, .Resh, .Het, .Bet],
    [.Yod, .Het, .Lamed, .Tsadi, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Yod]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 26 ∧ verseTotal .Hebrew v0_206 = 881 := ⟨rfl, rfl⟩

/-- Psalms 18:21 (Pym 27, 1001). -/
def v0_207 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Mem, .Lamed, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tsadi, .Dalet, .Qof, .Yod],
    [.Kaf, .Bet, .Resh],
    [.Yod, .Dalet, .Yod],
    [.Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Yod]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 27 ∧ verseTotal .Hebrew v0_207 = 1001 := ⟨rfl, rfl⟩

/-- Psalms 18:22 (Pym 28, 2343). -/
def v0_208 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Resh, .Tav, .Yod],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Shin, .Ayin, .Tav, .Yod],
    [.Mem, .Alef, .Lamed, .He, .Yod]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 28 ∧ verseTotal .Hebrew v0_208 = 2343 := ⟨rfl, rfl⟩

/-- Psalms 18:23 (Pym 30, 1554). -/
def v0_209 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod],
    [.Vav, .Het, .Qof, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Mem, .Nun, .Yod]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 30 ∧ verseTotal .Hebrew v0_209 = 1554 := ⟨rfl, rfl⟩

/-- Psalms 18:24 (Pym 22, 1751). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Yod],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Shin, .Tav, .Mem, .Resh],
    [.Mem, .Ayin, .Vav, .Nun, .Yod]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 22 ∧ verseTotal .Hebrew v0_210 = 1751 := ⟨rfl, rfl⟩

/-- Psalms 18:25 (Pym 30, 1087). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Kaf, .Tsadi, .Dalet, .Qof, .Yod],
    [.Kaf, .Bet, .Resh],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 30 ∧ verseTotal .Hebrew v0_211 = 1087 := ⟨rfl, rfl⟩

/-- Psalms 18:26 (Pym 24, 2749). -/
def v0_212 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Het, .Samekh, .Yod, .Dalet],
    [.Tav, .Tav, .Het, .Samekh, .Dalet],
    [.Ayin, .MemFinal],
    [.Gimel, .Bet, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Tav, .Tav, .Mem, .MemFinal]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 24 ∧ verseTotal .Hebrew v0_212 = 2749 := ⟨rfl, rfl⟩

/-- Psalms 18:27 (Pym 21, 3460). -/
def v0_213 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Nun, .Bet, .Resh],
    [.Tav, .Tav, .Bet, .Resh, .Resh],
    [.Vav, .Ayin, .MemFinal],
    [.Ayin, .Qof, .Shin],
    [.Tav, .Tav, .Pe, .Tav, .Lamed]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 21 ∧ verseTotal .Hebrew v0_213 = 3460 := ⟨rfl, rfl⟩

/-- Psalms 18:28 (Pym 30, 3114). -/
def v0_214 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .MemFinal],
    [.Ayin, .Nun, .Yod],
    [.Tav, .Vav, .Shin, .Yod, .Ayin],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Resh, .Mem, .Vav, .Tav],
    [.Tav, .Shin, .Pe, .Yod, .Lamed]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 30 ∧ verseTotal .Hebrew v0_214 = 3114 := ⟨rfl, rfl⟩

/-- Psalms 18:29 (Pym 28, 1745). -/
def v0_215 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Alef, .Yod, .Resh],
    [.Nun, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Gimel, .Yod, .He],
    [.Het, .Shin, .Kaf, .Yod]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 28 ∧ verseTotal .Hebrew v0_215 = 1745 := ⟨rfl, rfl⟩

/-- Psalms 18:30 (Pym 24, 958). -/
def v0_216 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Gimel, .Dalet, .Vav, .Dalet],
    [.Vav, .Bet, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Dalet, .Lamed, .Gimel],
    [.Shin, .Vav, .Resh]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 24 ∧ verseTotal .Hebrew v0_216 = 958 := ⟨rfl, rfl⟩

/-- Psalms 18:31 (Pym 40, 2120). -/
def v0_217 : VerseOf .Hebrew := [
    [.He, .Alef, .Lamed],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Alef, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Resh, .Vav, .Pe, .He],
    [.Mem, .Gimel, .NunFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Het, .Samekh, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 40 ∧ verseTotal .Hebrew v0_217 = 2120 := ⟨rfl, rfl⟩

/-- Psalms 18:32 (Pym 35, 1211). -/
def v0_218 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Alef, .Lamed, .Vav, .He],
    [.Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Yod],
    [.Tsadi, .Vav, .Resh],
    [.Zayin, .Vav, .Lamed, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 35 ∧ verseTotal .Hebrew v0_218 = 1211 := ⟨rfl, rfl⟩

/-- Psalms 18:33 (Pym 25, 1587). -/
def v0_219 : VerseOf .Hebrew := [
    [.He, .Alef, .Lamed],
    [.He, .Mem, .Alef, .Zayin, .Resh, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Yod]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 25 ∧ verseTotal .Hebrew v0_219 = 1587 := ⟨rfl, rfl⟩

/-- Psalms 18:34 (Pym 28, 1813). -/
def v0_220 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Vav, .He],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Kaf, .Alef, .Yod, .Lamed, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Mem, .Tav, .Yod],
    [.Yod, .Ayin, .Mem, .Yod, .Dalet, .Nun, .Yod]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 28 ∧ verseTotal .Hebrew v0_220 = 1813 := ⟨rfl, rfl⟩

/-- Psalms 18:35 (Pym 32, 2622). -/
def v0_221 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Mem, .Dalet],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Het, .Tav, .He],
    [.Qof, .Shin, .Tav],
    [.Nun, .Het, .Vav, .Shin, .He],
    [.Zayin, .Resh, .Vav, .Ayin, .Tav, .Yod]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 32 ∧ verseTotal .Hebrew v0_221 = 2622 := ⟨rfl, rfl⟩

/-- Psalms 18:36 (Pym 36, 3333). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Mem, .Gimel, .NunFinal],
    [.Yod, .Shin, .Ayin, .KafFinal],
    [.Vav, .Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Tav, .Samekh, .Ayin, .Dalet, .Nun, .Yod],
    [.Vav, .Ayin, .Nun, .Vav, .Tav, .KafFinal],
    [.Tav, .Resh, .Bet, .Nun, .Yod]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 36 ∧ verseTotal .Hebrew v0_222 = 3333 := ⟨rfl, rfl⟩

/-- Psalms 18:37 (Pym 25, 2169). -/
def v0_223 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Het, .Yod, .Bet],
    [.Tsadi, .Ayin, .Dalet, .Yod],
    [.Tav, .Het, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Ayin, .Dalet, .Vav],
    [.Qof, .Resh, .Samekh, .Lamed, .Yod]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 25 ∧ verseTotal .Hebrew v0_223 = 2169 := ⟨rfl, rfl⟩

/-- Psalms 18:38 (Pym 30, 1596). -/
def v0_224 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Dalet, .Vav, .PeFinal],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Vav, .Alef, .Shin, .Yod, .Gimel, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Vav, .Bet],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav, .MemFinal]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 30 ∧ verseTotal .Hebrew v0_224 = 1596 := ⟨rfl, rfl⟩

/-- Psalms 18:39 (Pym 26, 1605). -/
def v0_225 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Het, .Tsadi, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Qof, .Vav, .MemFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Tav, .Het, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 26 ∧ verseTotal .Hebrew v0_225 = 1605 := ⟨rfl, rfl⟩

/-- Psalms 18:40 (Pym 28, 2543). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Zayin, .Resh, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Tav, .Kaf, .Resh, .Yod, .Ayin],
    [.Qof, .Mem, .Yod],
    [.Tav, .Het, .Tav, .Yod]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 28 ∧ verseTotal .Hebrew v0_226 = 2543 := ⟨rfl, rfl⟩

/-- Psalms 18:41 (Pym 26, 2262). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Bet, .Yod],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Yod],
    [.Ayin, .Resh, .PeFinal],
    [.Vav, .Mem, .Shin, .Nun, .Alef, .Yod],
    [.Alef, .Tsadi, .Mem, .Yod, .Tav, .MemFinal]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 26 ∧ verseTotal .Hebrew v0_227 = 2262 := ⟨rfl, rfl⟩

/-- Psalms 18:42 (Pym 26, 1208). -/
def v0_228 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Vav, .Ayin, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .MemFinal]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 26 ∧ verseTotal .Hebrew v0_228 = 1208 := ⟨rfl, rfl⟩

/-- Psalms 18:43 (Pym 32, 2188). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Het, .Qof, .MemFinal],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Resh, .Vav, .Het],
    [.Kaf, .Tet, .Yod, .Tet],
    [.Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Alef, .Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 32 ∧ verseTotal .Hebrew v0_229 = 2188 := ⟨rfl, rfl⟩

/-- Psalms 18:44 (Pym 43, 3138). -/
def v0_230 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Lamed, .Tet, .Nun, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .Yod],
    [.Ayin, .MemFinal],
    [.Tav, .Shin, .Yod, .Mem, .Nun, .Yod],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Yod, .Ayin, .Bet, .Dalet, .Vav, .Nun, .Yod]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 43 ∧ verseTotal .Hebrew v0_230 = 3138 := ⟨rfl, rfl⟩

/-- Psalms 18:45 (Pym 27, 1680). -/
def v0_231 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Zayin, .NunFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Yod, .Kaf, .Het, .Shin, .Vav],
    [.Lamed, .Yod]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 27 ∧ verseTotal .Hebrew v0_231 = 1680 := ⟨rfl, rfl⟩

/-- Psalms 18:46 (Pym 26, 1417). -/
def v0_232 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Yod, .Bet, .Lamed, .Vav],
    [.Vav, .Yod, .Het, .Resh, .Gimel, .Vav],
    [.Mem, .Mem, .Samekh, .Gimel, .Resh, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 26 ∧ verseTotal .Hebrew v0_232 = 1417 := ⟨rfl, rfl⟩

/-- Psalms 18:47 (Pym 29, 1288). -/
def v0_233 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Resh, .Vav, .KafFinal],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Vav, .Yod, .Resh, .Vav, .MemFinal],
    [.Alef, .Lamed, .Vav, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Yod]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 29 ∧ verseTotal .Hebrew v0_233 = 1288 := ⟨rfl, rfl⟩

/-- Psalms 18:48 (Pym 28, 2383). -/
def v0_234 : VerseOf .Hebrew := [
    [.He, .Alef, .Lamed],
    [.He, .Nun, .Vav, .Tav, .NunFinal],
    [.Nun, .Qof, .Mem, .Vav, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .Yod]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 28 ∧ verseTotal .Hebrew v0_234 = 2383 := ⟨rfl, rfl⟩

/-- Psalms 18:49 (Pym 37, 2348). -/
def v0_235 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Lamed, .Tet, .Yod],
    [.Mem, .Alef, .Yod, .Bet, .Yod],
    [.Alef, .PeFinal],
    [.Mem, .NunFinal],
    [.Qof, .Mem, .Yod],
    [.Tav, .Resh, .Vav, .Mem, .Mem, .Nun, .Yod],
    [.Mem, .Alef, .Yod, .Shin],
    [.Het, .Mem, .Samekh],
    [.Tav, .Tsadi, .Yod, .Lamed, .Nun, .Yod]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 37 ∧ verseTotal .Hebrew v0_235 = 2348 := ⟨rfl, rfl⟩

/-- Psalms 18:50 (Pym 27, 937). -/
def v0_236 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Shin, .Mem, .KafFinal],
    [.Alef, .Zayin, .Mem, .Resh, .He]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 27 ∧ verseTotal .Hebrew v0_236 = 937 := ⟨rfl, rfl⟩

/-- Psalms 18:51 (Pym 43, 2395). -/
def v0_237 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Yod, .Shin, .Vav, .Ayin, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Mem, .Shin, .Yod, .Het, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 43 ∧ verseTotal .Hebrew v0_237 = 2395 := ⟨rfl, rfl⟩

/-- Psalms 19:1 (Pym 14, 555). -/
def v0_238 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 14 ∧ verseTotal .Hebrew v0_238 = 555 := ⟨rfl, rfl⟩

/-- Psalms 19:2 (Pym 35, 1781). -/
def v0_239 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Mem, .Gimel, .Yod, .Dalet],
    [.He, .Resh, .Qof, .Yod, .Ayin]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 35 ∧ verseTotal .Hebrew v0_239 = 1781 := ⟨rfl, rfl⟩

/-- Psalms 19:3 (Pym 31, 1164). -/
def v0_240 : VerseOf .Hebrew := [
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Yod, .Bet, .Yod, .Ayin],
    [.Alef, .Mem, .Resh],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Lamed, .Yod, .Lamed, .He],
    [.Yod, .Het, .Vav, .He],
    [.Dalet, .Ayin, .Tav]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 31 ∧ verseTotal .Hebrew v0_240 = 1164 := ⟨rfl, rfl⟩

/-- Psalms 19:4 (Pym 26, 1303). -/
def v0_241 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Lamed, .Yod],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 26 ∧ verseTotal .Hebrew v0_241 = 1303 := ⟨rfl, rfl⟩

/-- Psalms 19:5 (Pym 38, 2448). -/
def v0_242 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Tsadi, .Alef],
    [.Qof, .Vav, .MemFinal],
    [.Vav, .Bet, .Qof, .Tsadi, .He],
    [.Tav, .Bet, .Lamed],
    [.Mem, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Mem, .Shin],
    [.Shin, .MemFinal],
    [.Alef, .He, .Lamed],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 38 ∧ verseTotal .Hebrew v0_242 = 2448 := ⟨rfl, rfl⟩

/-- Psalms 19:6 (Pym 32, 2517). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .Het, .Tav, .NunFinal],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Het, .Pe, .Tav, .Vav],
    [.Yod, .Shin, .Yod, .Shin],
    [.Kaf, .Gimel, .Bet, .Vav, .Resh],
    [.Lamed, .Resh, .Vav, .TsadiFinal],
    [.Alef, .Resh, .Het]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 32 ∧ verseTotal .Hebrew v0_243 = 2517 := ⟨rfl, rfl⟩

/-- Psalms 19:7 (Pym 41, 3778). -/
def v0_244 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Vav, .Tsadi, .Alef, .Vav],
    [.Vav, .Tav, .Qof, .Vav, .Pe, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Qof, .Tsadi, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Nun, .Samekh, .Tav, .Resh],
    [.Mem, .Het, .Mem, .Tav, .Vav]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 41 ∧ verseTotal .Hebrew v0_244 = 3778 := ⟨rfl, rfl⟩

/-- Psalms 19:8 (Pym 43, 4369). -/
def v0_245 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Mem, .Yod, .Mem, .He],
    [.Mem, .Shin, .Yod, .Bet, .Tav],
    [.Nun, .Pe, .Shin],
    [.Ayin, .Dalet, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Alef, .Mem, .Nun, .He],
    [.Mem, .Het, .Kaf, .Yod, .Mem, .Tav],
    [.Pe, .Tav, .Yod]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 43 ∧ verseTotal .Hebrew v0_245 = 4369 := ⟨rfl, rfl⟩

/-- Psalms 19:9 (Pym 42, 2816). -/
def v0_246 : VerseOf .Hebrew := [
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Het, .Yod],
    [.Lamed, .Bet],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .He],
    [.Mem, .Alef, .Yod, .Resh, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 42 ∧ verseTotal .Hebrew v0_246 = 2816 := ⟨rfl, rfl⟩

/-- Psalms 19:10 (Pym 41, 2620). -/
def v0_247 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tet, .He, .Vav, .Resh, .He],
    [.Ayin, .Vav, .Mem, .Dalet, .Tav],
    [.Lamed, .Ayin, .Dalet],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Tav],
    [.Tsadi, .Dalet, .Qof, .Vav],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 41 ∧ verseTotal .Hebrew v0_247 = 2620 := ⟨rfl, rfl⟩

/-- Psalms 19:11 (Pym 37, 2256). -/
def v0_248 : VerseOf .Hebrew := [
    [.He, .Nun, .Het, .Mem, .Dalet, .Yod, .MemFinal],
    [.Mem, .Zayin, .He, .Bet],
    [.Vav, .Mem, .Pe, .Zayin],
    [.Resh, .Bet],
    [.Vav, .Mem, .Tav, .Vav, .Qof, .Yod, .MemFinal],
    [.Mem, .Dalet, .Bet, .Shin],
    [.Vav, .Nun, .Pe, .Tav],
    [.Tsadi, .Vav, .Pe, .Yod, .MemFinal]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 37 ∧ verseTotal .Hebrew v0_248 = 2256 := ⟨rfl, rfl⟩

/-- Psalms 19:12 (Pym 23, 1404). -/
def v0_249 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Nun, .Zayin, .He, .Resh],
    [.Bet, .He, .MemFinal],
    [.Bet, .Shin, .Mem, .Resh, .MemFinal],
    [.Ayin, .Qof, .Bet],
    [.Resh, .Bet]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 23 ∧ verseTotal .Hebrew v0_249 = 1404 := ⟨rfl, rfl⟩

/-- Psalms 19:13 (Pym 23, 2208). -/
def v0_250 : VerseOf .Hebrew := [
    [.Shin, .Gimel, .Yod, .Alef, .Vav, .Tav],
    [.Mem, .Yod],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Mem, .Nun, .Samekh, .Tav, .Resh, .Vav, .Tav],
    [.Nun, .Qof, .Nun, .Yod]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 23 ∧ verseTotal .Hebrew v0_250 = 2208 := ⟨rfl, rfl⟩

/-- Psalms 19:14 (Pym 41, 2724). -/
def v0_251 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Mem, .Zayin, .Dalet, .Yod, .MemFinal],
    [.Het, .Shin, .KafFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Mem, .Shin, .Lamed, .Vav],
    [.Bet, .Yod],
    [.Alef, .Zayin],
    [.Alef, .Yod, .Tav, .MemFinal],
    [.Vav, .Nun, .Qof, .Yod, .Tav, .Yod],
    [.Mem, .Pe, .Shin, .Ayin],
    [.Resh, .Bet]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 41 ∧ verseTotal .Hebrew v0_251 = 2724 := ⟨rfl, rfl⟩

/-- Psalms 19:15 (Pym 42, 1442). -/
def v0_252 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod],
    [.Vav, .He, .Gimel, .Yod, .Vav, .NunFinal],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Vav, .Gimel, .Alef, .Lamed, .Yod]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 42 ∧ verseTotal .Hebrew v0_252 = 1442 := ⟨rfl, rfl⟩

/-- Psalms 20:1 (Pym 14, 555). -/
def v0_253 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 14 ∧ verseTotal .Hebrew v0_253 = 555 := ⟨rfl, rfl⟩

/-- Psalms 20:2 (Pym 30, 1432). -/
def v0_254 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Nun, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Yod, .Shin, .Gimel, .Bet, .KafFinal],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 30 ∧ verseTotal .Hebrew v0_254 = 1432 := ⟨rfl, rfl⟩

/-- Psalms 20:3 (Pym 23, 1455). -/
def v0_255 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het],
    [.Ayin, .Zayin, .Resh, .KafFinal],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Vav, .Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Samekh, .Ayin, .Dalet, .KafFinal]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 23 ∧ verseTotal .Hebrew v0_255 = 1455 := ⟨rfl, rfl⟩

/-- Psalms 20:4 (Pym 25, 1801). -/
def v0_256 : VerseOf .Hebrew := [
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Kaf, .Lamed],
    [.Mem, .Nun, .Het, .Tav, .KafFinal],
    [.Vav, .Ayin, .Vav, .Lamed, .Tav, .KafFinal],
    [.Yod, .Dalet, .Shin, .Nun, .He],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 25 ∧ verseTotal .Hebrew v0_256 = 1801 := ⟨rfl, rfl⟩

/-- Psalms 20:5 (Pym 21, 1301). -/
def v0_257 : VerseOf .Hebrew := [
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Kaf, .Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Tsadi, .Tav, .KafFinal],
    [.Yod, .Mem, .Lamed, .Alef]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 21 ∧ verseTotal .Hebrew v0_257 = 1301 := ⟨rfl, rfl⟩

/-- Psalms 20:6 (Pym 44, 2664). -/
def v0_258 : VerseOf .Hebrew := [
    [.Nun, .Resh, .Nun, .Nun, .He],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Vav, .Bet, .Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Nun, .Dalet, .Gimel, .Lamed],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Alef, .Lamed, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 44 ∧ verseTotal .Hebrew v0_258 = 2664 := ⟨rfl, rfl⟩

/-- Psalms 20:7 (Pym 51, 3830). -/
def v0_259 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.He, .Vav, .Shin, .Yod, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Yod, .Het, .Vav],
    [.Yod, .Ayin, .Nun, .He, .Vav],
    [.Mem, .Shin, .Mem, .Yod],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Bet, .Gimel, .Bet, .Resh, .Vav, .Tav],
    [.Yod, .Shin, .Ayin],
    [.Yod, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 51 ∧ verseTotal .Hebrew v0_259 = 3830 := ⟨rfl, rfl⟩

/-- Psalms 20:8 (Pym 41, 1358). -/
def v0_260 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Nun, .Zayin, .Kaf, .Yod, .Resh]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 41 ∧ verseTotal .Hebrew v0_260 = 1358 := ⟨rfl, rfl⟩

/-- Psalms 20:9 (Pym 29, 1375). -/
def v0_261 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Kaf, .Resh, .Ayin, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Qof, .Mem, .Nun, .Vav],
    [.Vav, .Nun, .Tav, .Ayin, .Vav, .Dalet, .Dalet]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 29 ∧ verseTotal .Hebrew v0_261 = 1375 := ⟨rfl, rfl⟩

/-- Psalms 20:10 (Pym 28, 1118). -/
def v0_262 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Ayin, .Nun, .Nun, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .Alef, .Nun, .Vav]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 28 ∧ verseTotal .Hebrew v0_262 = 1118 := ⟨rfl, rfl⟩

/-- Psalms 21:1 (Pym 14, 555). -/
def v0_263 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 14 ∧ verseTotal .Hebrew v0_263 = 555 := ⟨rfl, rfl⟩

/-- Psalms 21:2 (Pym 32, 1530). -/
def v0_264 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Zayin, .KafFinal],
    [.Yod, .Shin, .Mem, .Het],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Mem, .He],
    [.Yod, .Gimel, .Yod, .Lamed],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 32 ∧ verseTotal .Hebrew v0_264 = 1530 := ⟨rfl, rfl⟩

/-- Psalms 21:3 (Pym 32, 4126). -/
def v0_265 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Vav, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Resh, .Shin, .Tav],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Bet, .Lamed],
    [.Mem, .Nun, .Ayin, .Tav],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 32 ∧ verseTotal .Hebrew v0_265 = 4126 := ⟨rfl, rfl⟩

/-- Psalms 21:4 (Pym 31, 3688). -/
def v0_266 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Qof, .Dalet, .Mem, .Nun, .Vav],
    [.Bet, .Resh, .Kaf, .Vav, .Tav],
    [.Tet, .Vav, .Bet],
    [.Tav, .Shin, .Yod, .Tav],
    [.Lamed, .Resh, .Alef, .Shin, .Vav],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Pe, .Zayin]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 31 ∧ verseTotal .Hebrew v0_266 = 3688 := ⟨rfl, rfl⟩

/-- Psalms 21:5 (Pym 30, 1937). -/
def v0_267 : VerseOf .Hebrew := [
    [.Het, .Yod, .Yod, .MemFinal],
    [.Shin, .Alef, .Lamed],
    [.Mem, .Mem, .KafFinal],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Vav],
    [.Alef, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 30 ∧ verseTotal .Hebrew v0_267 = 1937 := ⟨rfl, rfl⟩

/-- Psalms 21:6 (Pym 31, 1946). -/
def v0_268 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.He, .Vav, .Dalet],
    [.Vav, .He, .Dalet, .Resh],
    [.Tav, .Shin, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 31 ∧ verseTotal .Hebrew v0_268 = 1946 := ⟨rfl, rfl⟩

/-- Psalms 21:7 (Pym 32, 3222). -/
def v0_269 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Yod, .Tav, .He, .Vav],
    [.Bet, .Resh, .Kaf, .Vav, .Tav],
    [.Lamed, .Ayin, .Dalet],
    [.Tav, .Het, .Dalet, .He, .Vav],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 32 ∧ verseTotal .Hebrew v0_269 = 3222 := ⟨rfl, rfl⟩

/-- Psalms 21:8 (Pym 30, 515). -/
def v0_270 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Tet, .Het],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Het, .Samekh, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Bet, .Lamed],
    [.Yod, .Mem, .Vav, .Tet]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 30 ∧ verseTotal .Hebrew v0_270 = 515 := ⟨rfl, rfl⟩

/-- Psalms 21:9 (Pym 29, 1730). -/
def v0_271 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Shin, .Nun, .Alef, .Yod, .KafFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 29 ∧ verseTotal .Hebrew v0_271 = 1730 := ⟨rfl, rfl⟩

/-- Psalms 21:10 (Pym 41, 3858). -/
def v0_272 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Yod, .Tav, .Mem, .Vav],
    [.Kaf, .Tav, .Nun, .Vav, .Resh],
    [.Alef, .Shin],
    [.Lamed, .Ayin, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Pe, .Vav],
    [.Yod, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Alef, .Shin]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 41 ∧ verseTotal .Hebrew v0_272 = 3858 := ⟨rfl, rfl⟩

/-- Psalms 21:11 (Pym 25, 1544). -/
def v0_273 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Yod, .Mem, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Alef, .Bet, .Dalet],
    [.Vav, .Zayin, .Resh, .Ayin, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 25 ∧ verseTotal .Hebrew v0_273 = 1544 := ⟨rfl, rfl⟩

/-- Psalms 21:12 (Pym 27, 1012). -/
def v0_274 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Tet, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Resh, .Ayin, .He],
    [.Het, .Shin, .Bet, .Vav],
    [.Mem, .Zayin, .Mem, .He],
    [.Bet, .Lamed],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 27 ∧ verseTotal .Hebrew v0_274 = 1012 := ⟨rfl, rfl⟩

/-- Psalms 21:13 (Pym 30, 3039). -/
def v0_275 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Yod, .Tav, .Mem, .Vav],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .Mem, .Yod, .Tav, .Resh, .Yod, .KafFinal],
    [.Tav, .Kaf, .Vav, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 30 ∧ verseTotal .Hebrew v0_275 = 3039 := ⟨rfl, rfl⟩

/-- Psalms 21:14 (Pym 29, 1880). -/
def v0_276 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Zayin, .KafFinal],
    [.Nun, .Shin, .Yod, .Resh, .He],
    [.Vav, .Nun, .Zayin, .Mem, .Resh, .He],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .KafFinal]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 29 ∧ verseTotal .Hebrew v0_276 = 1880 := ⟨rfl, rfl⟩

/-- Psalms 22:1 (Pym 24, 1609). -/
def v0_277 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Lamed, .Tav],
    [.He, .Shin, .Het, .Resh],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 24 ∧ verseTotal .Hebrew v0_277 = 1609 := ⟨rfl, rfl⟩

/-- Psalms 22:2 (Pym 35, 2776). -/
def v0_278 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Mem, .He],
    [.Ayin, .Zayin, .Bet, .Tav, .Nun, .Yod],
    [.Resh, .Het, .Vav, .Qof],
    [.Mem, .Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Alef, .Gimel, .Tav, .Yod]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 35 ∧ verseTotal .Hebrew v0_278 = 2776 := ⟨rfl, rfl⟩

/-- Psalms 22:3 (Pym 34, 1229). -/
def v0_279 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Qof, .Resh, .Alef],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Nun, .He],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Vav, .Mem, .Yod, .He],
    [.Lamed, .Yod]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 34 ∧ verseTotal .Hebrew v0_279 = 1229 := ⟨rfl, rfl⟩

/-- Psalms 22:4 (Pym 22, 2522). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Vav, .Shin, .Bet],
    [.Tav, .He, .Lamed, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 22 ∧ verseTotal .Hebrew v0_280 = 2522 := ⟨rfl, rfl⟩

/-- Psalms 22:5 (Pym 23, 1112). -/
def v0_281 : VerseOf .Hebrew := [
    [.Bet, .KafFinal],
    [.Bet, .Tet, .Het, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .Tet, .Het, .Vav],
    [.Vav, .Tav, .Pe, .Lamed, .Tet, .Mem, .Vav]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 23 ∧ verseTotal .Hebrew v0_281 = 1112 := ⟨rfl, rfl⟩

/-- Psalms 22:6 (Pym 27, 783). -/
def v0_282 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Zayin, .Ayin, .Qof, .Vav],
    [.Vav, .Nun, .Mem, .Lamed, .Tet, .Vav],
    [.Bet, .KafFinal],
    [.Bet, .Tet, .Het, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Vav, .Shin, .Vav]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 27 ∧ verseTotal .Hebrew v0_282 = 783 := ⟨rfl, rfl⟩

/-- Psalms 22:7 (Pym 30, 2215). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Yod, .Shin],
    [.Het, .Resh, .Pe, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Zayin, .Vav, .Yod],
    [.Ayin, .MemFinal]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 30 ∧ verseTotal .Hebrew v0_283 = 2215 := ⟨rfl, rfl⟩

/-- Psalms 22:8 (Pym 30, 1769). -/
def v0_284 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Yod],
    [.Yod, .Lamed, .Ayin, .Gimel, .Vav],
    [.Lamed, .Yod],
    [.Yod, .Pe, .Tet, .Yod, .Resh, .Vav],
    [.Bet, .Shin, .Pe, .He],
    [.Yod, .Nun, .Yod, .Ayin, .Vav],
    [.Resh, .Alef, .Shin]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 30 ∧ verseTotal .Hebrew v0_284 = 1769 := ⟨rfl, rfl⟩

/-- Psalms 22:9 (Pym 27, 597). -/
def v0_285 : VerseOf .Hebrew := [
    [.Gimel, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Pe, .Lamed, .Tet, .He, .Vav],
    [.Yod, .Tsadi, .Yod, .Lamed, .He, .Vav],
    [.Kaf, .Yod],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Vav]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 27 ∧ verseTotal .Hebrew v0_285 = 597 := ⟨rfl, rfl⟩

/-- Psalms 22:10 (Pym 26, 1102). -/
def v0_286 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Gimel, .Het, .Yod],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Mem, .Bet, .Tet, .Yod, .Het, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Alef, .Mem, .Yod]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 26 ∧ verseTotal .Hebrew v0_286 = 1102 := ⟨rfl, rfl⟩

/-- Psalms 22:11 (Pym 27, 1782). -/
def v0_287 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.He, .Shin, .Lamed, .Kaf, .Tav, .Yod],
    [.Mem, .Resh, .Het, .MemFinal],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Alef, .Mem, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav, .He]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 27 ∧ verseTotal .Hebrew v0_287 = 1782 := ⟨rfl, rfl⟩

/-- Psalms 22:12 (Pym 29, 1891). -/
def v0_288 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Resh, .Het, .Qof],
    [.Mem, .Mem, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Tsadi, .Resh, .He],
    [.Qof, .Resh, .Vav, .Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Zayin, .Resh]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 29 ∧ verseTotal .Hebrew v0_288 = 1891 := ⟨rfl, rfl⟩

/-- Psalms 22:13 (Pym 28, 1973). -/
def v0_289 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Bet, .Vav, .Nun, .Yod],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Bet, .Yod, .Resh, .Yod],
    [.Bet, .Shin, .NunFinal],
    [.Kaf, .Tav, .Resh, .Vav, .Nun, .Yod]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 28 ∧ verseTotal .Hebrew v0_289 = 1973 := ⟨rfl, rfl⟩

/-- Psalms 22:14 (Pym 21, 1236). -/
def v0_290 : VerseOf .Hebrew := [
    [.Pe, .Tsadi, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Pe, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Yod, .He],
    [.Tet, .Resh, .PeFinal],
    [.Vav, .Shin, .Alef, .Gimel]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 21 ∧ verseTotal .Hebrew v0_290 = 1236 := ⟨rfl, rfl⟩

/-- Psalms 22:15 (Pym 46, 3180). -/
def v0_291 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Nun, .Shin, .Pe, .Kaf, .Tav, .Yod],
    [.Vav, .He, .Tav, .Pe, .Resh, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod],
    [.He, .Yod, .He],
    [.Lamed, .Bet, .Yod],
    [.Kaf, .Dalet, .Vav, .Nun, .Gimel],
    [.Nun, .Mem, .Samekh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Mem, .Ayin, .Yod]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 46 ∧ verseTotal .Hebrew v0_291 = 3180 := ⟨rfl, rfl⟩

/-- Psalms 22:16 (Pym 40, 3692). -/
def v0_292 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin],
    [.Kaf, .Het, .Resh, .Shin],
    [.Kaf, .Het, .Yod],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Mem, .Dalet, .Bet, .Qof],
    [.Mem, .Lamed, .Qof, .Vav, .Het, .Yod],
    [.Vav, .Lamed, .Ayin, .Pe, .Resh],
    [.Mem, .Vav, .Tav],
    [.Tav, .Shin, .Pe, .Tav, .Nun, .Yod]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 40 ∧ verseTotal .Hebrew v0_292 = 3692 := ⟨rfl, rfl⟩

/-- Psalms 22:17 (Pym 40, 1861). -/
def v0_293 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Samekh, .Bet, .Bet, .Vav, .Nun, .Yod],
    [.Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Ayin, .Dalet, .Tav],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.He, .Qof, .Yod, .Pe, .Vav, .Nun, .Yod],
    [.Kaf, .Alef, .Resh, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 40 ∧ verseTotal .Hebrew v0_293 = 1861 := ⟨rfl, rfl⟩

/-- Psalms 22:18 (Pym 26, 1323). -/
def v0_294 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Pe, .Resh],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod],
    [.He, .Mem, .He],
    [.Yod, .Bet, .Yod, .Tet, .Vav],
    [.Yod, .Resh, .Alef, .Vav],
    [.Bet, .Yod]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 26 ∧ verseTotal .Hebrew v0_294 = 1323 := ⟨rfl, rfl⟩

/-- Psalms 22:19 (Pym 29, 1077). -/
def v0_295 : VerseOf .Hebrew := [
    [.Yod, .Het, .Lamed, .Qof, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Lamed, .Bet, .Vav, .Shin, .Yod],
    [.Yod, .Pe, .Yod, .Lamed, .Vav],
    [.Gimel, .Vav, .Resh, .Lamed]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 29 ∧ verseTotal .Hebrew v0_295 = 1077 := ⟨rfl, rfl⟩

/-- Psalms 22:20 (Pym 30, 2670). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Het, .Qof],
    [.Alef, .Yod, .Lamed, .Vav, .Tav, .Yod],
    [.Lamed, .Ayin, .Zayin, .Resh, .Tav, .Yod],
    [.Het, .Vav, .Shin, .He]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 30 ∧ verseTotal .Hebrew v0_296 = 2670 := ⟨rfl, rfl⟩

/-- Psalms 22:21 (Pym 25, 1378). -/
def v0_297 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Yod, .Lamed, .He],
    [.Mem, .Het, .Resh, .Bet],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Kaf, .Lamed, .Bet],
    [.Yod, .Het, .Yod, .Dalet, .Tav, .Yod]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 25 ∧ verseTotal .Hebrew v0_297 = 1378 := ⟨rfl, rfl⟩

/-- Psalms 22:22 (Pym 30, 2083). -/
def v0_298 : VerseOf .Hebrew := [
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Mem, .Pe, .Yod],
    [.Alef, .Resh, .Yod, .He],
    [.Vav, .Mem, .Qof, .Resh, .Nun, .Yod],
    [.Resh, .Mem, .Yod, .MemFinal],
    [.Ayin, .Nun, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 30 ∧ verseTotal .Hebrew v0_298 = 2083 := ⟨rfl, rfl⟩

/-- Psalms 22:23 (Pym 24, 1404). -/
def v0_299 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Pe, .Resh, .He],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Alef, .Het, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Qof, .He, .Lamed],
    [.Alef, .He, .Lamed, .Lamed, .KafFinal]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 24 ∧ verseTotal .Hebrew v0_299 = 1404 := ⟨rfl, rfl⟩

/-- Psalms 22:24 (Pym 48, 2106). -/
def v0_300 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Bet, .Dalet, .Vav, .He, .Vav],
    [.Vav, .Gimel, .Vav, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 48 ∧ verseTotal .Hebrew v0_300 = 2106 := ⟨rfl, rfl⟩

/-- Psalms 22:25 (Pym 49, 3099). -/
def v0_301 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Qof, .TsadiFinal],
    [.Ayin, .Nun, .Vav, .Tav],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Samekh, .Tav, .Yod, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Bet, .Shin, .Vav, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Shin, .Mem, .Ayin]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 49 ∧ verseTotal .Hebrew v0_301 = 3099 := ⟨rfl, rfl⟩

/-- Psalms 22:26 (Pym 31, 2564). -/
def v0_302 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Tav, .KafFinal],
    [.Tav, .He, .Lamed, .Tav, .Yod],
    [.Bet, .Qof, .He, .Lamed],
    [.Resh, .Bet],
    [.Nun, .Dalet, .Resh, .Yod],
    [.Alef, .Shin, .Lamed, .MemFinal],
    [.Nun, .Gimel, .Dalet],
    [.Yod, .Resh, .Alef, .Yod, .Vav]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 31 ∧ verseTotal .Hebrew v0_302 = 2564 := ⟨rfl, rfl⟩

/-- Psalms 22:27 (Pym 41, 1490). -/
def v0_303 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Yod, .He, .Lamed, .Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .Shin, .Yod, .Vav],
    [.Yod, .Het, .Yod],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Dalet]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 41 ∧ verseTotal .Hebrew v0_303 = 1490 := ⟨rfl, rfl⟩

/-- Psalms 22:28 (Pym 49, 2985). -/
def v0_304 : VerseOf .Hebrew := [
    [.Yod, .Zayin, .Kaf, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 49 ∧ verseTotal .Hebrew v0_304 = 2985 := ⟨rfl, rfl⟩

/-- Psalms 22:29 (Pym 22, 629). -/
def v0_305 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 22 ∧ verseTotal .Hebrew v0_305 = 629 := ⟨rfl, rfl⟩

/-- Psalms 22:30 (Pym 50, 3106). -/
def v0_306 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Kaf, .Lamed],
    [.Dalet, .Shin, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Yod, .Kaf, .Resh, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Ayin, .Pe, .Resh],
    [.Vav, .Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Alef],
    [.Het, .Yod, .He]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 50 ∧ verseTotal .Hebrew v0_306 = 3106 := ⟨rfl, rfl⟩

/-- Psalms 22:31 (Pym 22, 1104). -/
def v0_307 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Ayin, .Bet, .Dalet, .Nun, .Vav],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Dalet, .Vav, .Resh]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 22 ∧ verseTotal .Hebrew v0_307 = 1104 := ⟨rfl, rfl⟩

/-- Psalms 22:32 (Pym 27, 1293). -/
def v0_308 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 27 ∧ verseTotal .Hebrew v0_308 = 1293 := ⟨rfl, rfl⟩

/-- Psalms 23:1 (Pym 22, 943). -/
def v0_309 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Ayin, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Het, .Samekh, .Resh]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 22 ∧ verseTotal .Hebrew v0_309 = 943 := ⟨rfl, rfl⟩

/-- Psalms 23:2 (Pym 30, 1945). -/
def v0_310 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Alef, .Vav, .Tav],
    [.Dalet, .Shin, .Alef],
    [.Yod, .Resh, .Bet, .Yod, .Tsadi, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Mem, .Nun, .Het, .Vav, .Tav],
    [.Yod, .Nun, .He, .Lamed, .Nun, .Yod]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 30 ∧ verseTotal .Hebrew v0_310 = 1945 := ⟨rfl, rfl⟩

/-- Psalms 23:3 (Pym 30, 1773). -/
def v0_311 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin, .Yod],
    [.Yod, .Shin, .Vav, .Bet, .Bet],
    [.Yod, .Nun, .Het, .Nun, .Yod],
    [.Bet, .Mem, .Ayin, .Gimel, .Lamed, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 30 ∧ verseTotal .Hebrew v0_311 = 1773 := ⟨rfl, rfl⟩

/-- Psalms 23:4 (Pym 53, 3214). -/
def v0_312 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .KafFinal],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Resh, .Alef],
    [.Resh, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Shin, .Bet, .Tet, .KafFinal],
    [.Vav, .Mem, .Shin, .Ayin, .Nun, .Tav, .KafFinal],
    [.He, .Mem, .He],
    [.Yod, .Nun, .Het, .Mem, .Nun, .Yod]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 53 ∧ verseTotal .Hebrew v0_312 = 3214 := ⟨rfl, rfl⟩

/-- Psalms 23:5 (Pym 39, 3779). -/
def v0_313 : VerseOf .Hebrew := [
    [.Tav, .Ayin, .Resh, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.Nun, .Gimel, .Dalet],
    [.Tsadi, .Resh, .Resh, .Yod],
    [.Dalet, .Shin, .Nun, .Tav],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Kaf, .Vav, .Samekh, .Yod],
    [.Resh, .Vav, .Yod, .He]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 39 ∧ verseTotal .Hebrew v0_313 = 3779 := ⟨rfl, rfl⟩

/-- Psalms 23:6 (Pym 45, 2123). -/
def v0_314 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Het, .Samekh, .Dalet],
    [.Yod, .Resh, .Dalet, .Pe, .Vav, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod],
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 45 ∧ verseTotal .Hebrew v0_314 = 2123 := ⟨rfl, rfl⟩

/-- Psalms 24:1 (Pym 34, 1544). -/
def v0_315 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Vav, .Alef, .He],
    [.Tav, .Bet, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Bet, .He]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 34 ∧ verseTotal .Hebrew v0_315 = 1544 := ⟨rfl, rfl⟩

/-- Psalms 24:2 (Pym 29, 1229). -/
def v0_316 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Samekh, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Yod, .Kaf, .Vav, .Nun, .Nun, .He]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 29 ∧ verseTotal .Hebrew v0_316 = 1229 := ⟨rfl, rfl⟩

/-- Psalms 24:3 (Pym 29, 1208). -/
def v0_317 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .He, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Yod],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 29 ∧ verseTotal .Hebrew v0_317 = 1208 := ⟨rfl, rfl⟩

/-- Psalms 24:4 (Pym 41, 2986). -/
def v0_318 : VerseOf .Hebrew := [
    [.Nun, .Qof, .Yod],
    [.Kaf, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh],
    [.Lamed, .Bet, .Bet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.Lamed, .Shin, .Vav, .Alef],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Mem, .Resh, .Mem, .He]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 41 ∧ verseTotal .Hebrew v0_318 = 2986 := ⟨rfl, rfl⟩

/-- Psalms 24:5 (Pym 28, 1682). -/
def v0_319 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Alef],
    [.Bet, .Resh, .Kaf, .He],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Mem, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Vav]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 28 ∧ verseTotal .Hebrew v0_319 = 1682 := ⟨rfl, rfl⟩

/-- Psalms 24:6 (Pym 25, 1621). -/
def v0_320 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Dalet, .Vav, .Resh],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 25 ∧ verseTotal .Hebrew v0_320 = 1621 := ⟨rfl, rfl⟩

/-- Psalms 24:7 (Pym 41, 2662). -/
def v0_321 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Nun, .Shin, .Alef, .Vav],
    [.Pe, .Tav, .Het, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 41 ∧ verseTotal .Hebrew v0_321 = 2662 := ⟨rfl, rfl⟩

/-- Psalms 24:8 (Pym 38, 882). -/
def v0_322 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Vav, .Zayin],
    [.Vav, .Gimel, .Bet, .Vav, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 38 ∧ verseTotal .Hebrew v0_322 = 882 := ⟨rfl, rfl⟩

/-- Psalms 24:9 (Pym 38, 2601). -/
def v0_323 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Alef, .Vav],
    [.Pe, .Tav, .Het, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 38 ∧ verseTotal .Hebrew v0_323 = 2601 := ⟨rfl, rfl⟩

/-- Psalms 24:10 (Pym 38, 960). -/
def v0_324 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Zayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .Bet, .Vav, .Dalet],
    [.Samekh, .Lamed, .He]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 38 ∧ verseTotal .Hebrew v0_324 = 960 := ⟨rfl, rfl⟩

/-- Psalms 25:1 (Pym 19, 873). -/
def v0_325 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Shin, .Alef]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 19 ∧ verseTotal .Hebrew v0_325 = 873 := ⟨rfl, rfl⟩

/-- Psalms 25:2 (Pym 31, 1142). -/
def v0_326 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Bet, .KafFinal],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Vav, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Lamed, .Tsadi, .Vav],
    [.Alef, .Yod, .Bet, .Yod],
    [.Lamed, .Yod]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 31 ∧ verseTotal .Hebrew v0_326 = 1142 := ⟨rfl, rfl⟩

/-- Psalms 25:3 (Pym 29, 1316). -/
def v0_327 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Qof, .Vav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Shin, .Vav],
    [.Yod, .Bet, .Shin, .Vav],
    [.He, .Bet, .Vav, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 29 ∧ verseTotal .Hebrew v0_327 = 1316 := ⟨rfl, rfl⟩

/-- Psalms 25:4 (Pym 28, 1214). -/
def v0_328 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod],
    [.Alef, .Resh, .Het, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Dalet, .Nun, .Yod]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 28 ∧ verseTotal .Hebrew v0_328 = 1214 := ⟨rfl, rfl⟩

/-- Psalms 25:5 (Pym 46, 2838). -/
def v0_329 : VerseOf .Hebrew := [
    [.He, .Dalet, .Resh, .Yod, .Kaf, .Nun, .Yod],
    [.Bet, .Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .Lamed, .Mem, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Qof, .Vav, .Yod, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 46 ∧ verseTotal .Hebrew v0_329 = 2838 := ⟨rfl, rfl⟩

/-- Psalms 25:6 (Pym 28, 905). -/
def v0_330 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Resh, .Het, .Mem, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Samekh, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Mem, .He]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 28 ∧ verseTotal .Hebrew v0_330 = 905 := ⟨rfl, rfl⟩

/-- Psalms 25:7 (Pym 46, 2922). -/
def v0_331 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Nun, .Ayin, .Vav, .Resh, .Yod],
    [.Vav, .Pe, .Shin, .Ayin, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Zayin, .Kaf, .Resh],
    [.Kaf, .Het, .Samekh, .Dalet, .KafFinal],
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Tav, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tet, .Vav, .Bet, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 46 ∧ verseTotal .Hebrew v0_331 = 2922 := ⟨rfl, rfl⟩

/-- Psalms 25:8 (Pym 28, 1244). -/
def v0_332 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Vav, .Yod, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Vav, .Resh, .He],
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 28 ∧ verseTotal .Hebrew v0_332 = 1244 := ⟨rfl, rfl⟩

/-- Psalms 25:9 (Pym 28, 1337). -/
def v0_333 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Yod, .Lamed, .Mem, .Dalet],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Vav]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 28 ∧ verseTotal .Hebrew v0_333 = 1337 := ⟨rfl, rfl⟩

/-- Psalms 25:10 (Pym 34, 2704). -/
def v0_334 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Lamed, .Nun, .Tsadi, .Resh, .Yod],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Vav, .Ayin, .Dalet, .Tav, .Yod, .Vav]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 34 ∧ verseTotal .Hebrew v0_334 = 2704 := ⟨rfl, rfl⟩

/-- Psalms 25:11 (Pym 28, 1490). -/
def v0_335 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Lamed, .Ayin, .Vav, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.He, .Vav, .Alef]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 28 ∧ verseTotal .Hebrew v0_335 = 1490 := ⟨rfl, rfl⟩

/-- Psalms 25:12 (Pym 28, 1333). -/
def v0_336 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Vav, .Resh, .Nun, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Yod, .Bet, .Het, .Resh]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 28 ∧ verseTotal .Hebrew v0_336 = 1333 := ⟨rfl, rfl⟩

/-- Psalms 25:13 (Pym 24, 2045). -/
def v0_337 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .Tet, .Vav, .Bet],
    [.Tav, .Lamed, .Yod, .NunFinal],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Yod, .Yod, .Resh, .Shin],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 24 ∧ verseTotal .Hebrew v0_337 = 2045 := ⟨rfl, rfl⟩

/-- Psalms 25:14 (Pym 26, 1142). -/
def v0_338 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Resh, .Alef, .Yod, .Vav],
    [.Vav, .Bet, .Resh, .Yod, .Tav, .Vav],
    [.Lamed, .He, .Vav, .Dalet, .Yod, .Ayin, .MemFinal]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 26 ∧ verseTotal .Hebrew v0_338 = 1142 := ⟨rfl, rfl⟩

/-- Psalms 25:15 (Pym 32, 1993). -/
def v0_339 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef],
    [.Mem, .Resh, .Shin, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 32 ∧ verseTotal .Hebrew v0_339 = 1993 := ⟨rfl, rfl⟩

/-- Psalms 25:16 (Pym 24, 559). -/
def v0_340 : VerseOf .Hebrew := [
    [.Pe, .Nun, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Het, .Nun, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Het, .Yod, .Dalet],
    [.Vav, .Ayin, .Nun, .Yod],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 24 ∧ verseTotal .Hebrew v0_340 = 559 := ⟨rfl, rfl⟩

/-- Psalms 25:17 (Pym 29, 1835). -/
def v0_341 : VerseOf .Hebrew := [
    [.Tsadi, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .Bet, .Yod],
    [.He, .Resh, .Het, .Yod, .Bet, .Vav],
    [.Mem, .Mem, .Tsadi, .Vav, .Qof, .Vav, .Tav, .Yod],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Yod]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 29 ∧ verseTotal .Hebrew v0_341 = 1835 := ⟨rfl, rfl⟩

/-- Psalms 25:18 (Pym 24, 1323). -/
def v0_342 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Vav, .Ayin, .Mem, .Lamed, .Yod],
    [.Vav, .Shin, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav, .Yod]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 24 ∧ verseTotal .Hebrew v0_342 = 1323 := ⟨rfl, rfl⟩

/-- Psalms 25:19 (Pym 27, 1755). -/
def v0_343 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Vav],
    [.Vav, .Shin, .Nun, .Alef, .Tav],
    [.Het, .Mem, .Samekh],
    [.Shin, .Nun, .Alef, .Vav, .Nun, .Yod]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 27 ∧ verseTotal .Hebrew v0_343 = 1755 := ⟨rfl, rfl⟩

/-- Psalms 25:20 (Pym 30, 2066). -/
def v0_344 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Vav, .Shin],
    [.Kaf, .Yod],
    [.Het, .Samekh, .Yod, .Tav, .Yod],
    [.Bet, .KafFinal]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 30 ∧ verseTotal .Hebrew v0_344 = 2066 := ⟨rfl, rfl⟩

/-- Psalms 25:21 (Pym 20, 1898). -/
def v0_345 : VerseOf .Hebrew := [
    [.Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh],
    [.Yod, .Tsadi, .Resh, .Vav, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Qof, .Vav, .Yod, .Tav, .Yod, .KafFinal]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 20 ∧ verseTotal .Hebrew v0_345 = 1898 := ⟨rfl, rfl⟩

/-- Psalms 25:22 (Pym 24, 1919). -/
def v0_346 : VerseOf .Hebrew := [
    [.Pe, .Dalet, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Tsadi, .Resh, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 24 ∧ verseTotal .Hebrew v0_346 = 1919 := ⟨rfl, rfl⟩

/-- Psalms 26:1 (Pym 44, 2136). -/
def v0_347 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Shin, .Pe, .Tet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Bet, .Tav, .Mem, .Yod],
    [.He, .Lamed, .Kaf, .Tav, .Yod],
    [.Vav, .Bet, .Yod, .He, .Vav, .He],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Ayin, .Dalet]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 44 ∧ verseTotal .Hebrew v0_347 = 2136 := ⟨rfl, rfl⟩

/-- Psalms 26:2 (Pym 29, 1227). -/
def v0_348 : VerseOf .Hebrew := [
    [.Bet, .Het, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Samekh, .Nun, .Yod],
    [.Tsadi, .Resh, .Vav, .Pe, .He],
    [.Kaf, .Lamed, .Yod, .Vav, .Tav, .Yod],
    [.Vav, .Lamed, .Bet, .Yod]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 29 ∧ verseTotal .Hebrew v0_348 = 1227 := ⟨rfl, rfl⟩

/-- Psalms 26:3 (Pym 27, 1688). -/
def v0_349 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .He, .Tav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Bet, .Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 27 ∧ verseTotal .Hebrew v0_349 = 1688 := ⟨rfl, rfl⟩

/-- Psalms 26:4 (Pym 30, 2017). -/
def v0_350 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Mem, .Tav, .Yod],
    [.Shin, .Vav, .Alef],
    [.Vav, .Ayin, .MemFinal],
    [.Nun, .Ayin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Vav, .Alef]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 30 ∧ verseTotal .Hebrew v0_350 = 2017 := ⟨rfl, rfl⟩

/-- Psalms 26:5 (Pym 26, 2326). -/
def v0_351 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Qof, .He, .Lamed],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Bet]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 26 ∧ verseTotal .Hebrew v0_351 = 2326 := ⟨rfl, rfl⟩

/-- Psalms 26:6 (Pym 30, 1207). -/
def v0_352 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Het, .TsadiFinal],
    [.Bet, .Nun, .Qof, .Yod, .Vav, .NunFinal],
    [.Kaf, .Pe, .Yod],
    [.Vav, .Alef, .Samekh, .Bet, .Bet, .He],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 30 ∧ verseTotal .Hebrew v0_352 = 1207 := ⟨rfl, rfl⟩

/-- Psalms 26:7 (Pym 27, 2016). -/
def v0_353 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Tav, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Samekh, .Pe, .Resh],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 27 ∧ verseTotal .Hebrew v0_353 = 2016 := ⟨rfl, rfl⟩

/-- Psalms 26:8 (Pym 31, 1696). -/
def v0_354 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 31 ∧ verseTotal .Hebrew v0_354 = 1696 := ⟨rfl, rfl⟩

/-- Psalms 26:9 (Pym 31, 1789). -/
def v0_355 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .Samekh, .PeFinal],
    [.Ayin, .MemFinal],
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Ayin, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 31 ∧ verseTotal .Hebrew v0_355 = 1789 := ⟨rfl, rfl⟩

/-- Psalms 26:10 (Pym 25, 1168). -/
def v0_356 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Zayin, .Mem, .He],
    [.Vav, .Yod, .Mem, .Yod, .Nun, .MemFinal],
    [.Mem, .Lamed, .Alef, .He],
    [.Shin, .Het, .Dalet]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 25 ∧ verseTotal .Hebrew v0_356 = 1168 := ⟨rfl, rfl⟩

/-- Psalms 26:11 (Pym 20, 838). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Tav, .Mem, .Yod],
    [.Alef, .Lamed, .KafFinal],
    [.Pe, .Dalet, .Nun, .Yod],
    [.Vav, .Het, .Nun, .Nun, .Yod]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 20 ∧ verseTotal .Hebrew v0_357 = 838 := ⟨rfl, rfl⟩

/-- Psalms 26:12 (Pym 29, 1396). -/
def v0_358 : VerseOf .Hebrew := [
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Ayin, .Mem, .Dalet, .He],
    [.Bet, .Mem, .Yod, .Shin, .Vav, .Resh],
    [.Bet, .Mem, .Qof, .He, .Lamed, .Yod, .MemFinal],
    [.Alef, .Bet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 29 ∧ verseTotal .Hebrew v0_358 = 1396 := ⟨rfl, rfl⟩

/-- Psalms 27:1 (Pym 42, 1345). -/
def v0_359 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Resh, .Yod],
    [.Vav, .Yod, .Shin, .Ayin, .Yod],
    [.Mem, .Mem, .Yod],
    [.Alef, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Het, .Yod, .Yod],
    [.Mem, .Mem, .Yod],
    [.Alef, .Pe, .Het, .Dalet]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 42 ∧ verseTotal .Hebrew v0_359 = 1345 := ⟨rfl, rfl⟩

/-- Psalms 27:2 (Pym 44, 2715). -/
def v0_360 : VerseOf .Hebrew := [
    [.Bet, .Qof, .Resh, .Bet],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Yod],
    [.Tsadi, .Resh, .Yod],
    [.Vav, .Alef, .Yod, .Bet, .Yod],
    [.Lamed, .Yod],
    [.He, .Mem, .He],
    [.Kaf, .Shin, .Lamed, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Vav]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 44 ∧ verseTotal .Hebrew v0_360 = 2715 := ⟨rfl, rfl⟩

/-- Psalms 27:3 (Pym 47, 2327). -/
def v0_361 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Het, .Nun, .He],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Het, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Resh, .Alef],
    [.Lamed, .Bet, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Alef, .Nun, .Yod],
    [.Bet, .Vav, .Tet, .Het]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 47 ∧ verseTotal .Hebrew v0_361 = 2327 := ⟨rfl, rfl⟩

/-- Psalms 27:4 (Pym 67, 4772). -/
def v0_362 : VerseOf .Hebrew := [
    [.Alef, .Het, .Tav],
    [.Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .He],
    [.Alef, .Bet, .Qof, .Shin],
    [.Shin, .Bet, .Tav, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod],
    [.Lamed, .Het, .Zayin, .Vav, .Tav],
    [.Bet, .Nun, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Bet, .Qof, .Resh],
    [.Bet, .He, .Yod, .Kaf, .Lamed, .Vav]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 67 ∧ verseTotal .Hebrew v0_362 = 4772 := ⟨rfl, rfl⟩

/-- Psalms 27:5 (Pym 44, 2828). -/
def v0_363 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Pe, .Nun, .Nun, .Yod],
    [.Bet, .Samekh, .Kaf, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Yod, .Samekh, .Tav, .Resh, .Nun, .Yod],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Alef, .He, .Lamed, .Vav],
    [.Bet, .Tsadi, .Vav, .Resh],
    [.Yod, .Resh, .Vav, .Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 44 ∧ verseTotal .Hebrew v0_363 = 2828 := ⟨rfl, rfl⟩

/-- Psalms 27:6 (Pym 61, 3473). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Resh, .Vav, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Bet, .Yod],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod],
    [.Vav, .Alef, .Zayin, .Bet, .Het, .He],
    [.Bet, .Alef, .He, .Lamed, .Vav],
    [.Zayin, .Bet, .Het, .Yod],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Vav, .Alef, .Zayin, .Mem, .Resh, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 61 ∧ verseTotal .Hebrew v0_364 = 3473 := ⟨rfl, rfl⟩

/-- Psalms 27:7 (Pym 25, 1194). -/
def v0_365 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Alef, .Qof, .Resh, .Alef],
    [.Vav, .Het, .Nun, .Nun, .Yod],
    [.Vav, .Ayin, .Nun, .Nun, .Yod]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 25 ∧ verseTotal .Hebrew v0_365 = 1194 := ⟨rfl, rfl⟩

/-- Psalms 27:8 (Pym 29, 1871). -/
def v0_366 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Yod],
    [.Bet, .Qof, .Shin, .Vav],
    [.Pe, .Nun, .Yod],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Bet, .Qof, .Shin]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 29 ∧ verseTotal .Hebrew v0_366 = 1871 := ⟨rfl, rfl⟩

/-- Psalms 27:9 (Pym 58, 4934). -/
def v0_367 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Tet],
    [.Bet, .Alef, .PeFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Ayin, .Zayin, .Resh, .Tav, .Yod],
    [.He, .Yod, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Tet, .Shin, .Nun, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Yod]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 58 ∧ verseTotal .Hebrew v0_367 = 4934 := ⟨rfl, rfl⟩

/-- Psalms 27:10 (Pym 26, 488). -/
def v0_368 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Mem, .Yod],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Alef, .Samekh, .Pe, .Nun, .Yod]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 26 ∧ verseTotal .Hebrew v0_368 = 488 := ⟨rfl, rfl⟩

/-- Psalms 27:11 (Pym 36, 2338). -/
def v0_369 : VerseOf .Hebrew := [
    [.He, .Vav, .Resh, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Nun, .Het, .Nun, .Yod],
    [.Bet, .Alef, .Resh, .Het],
    [.Mem, .Yod, .Shin, .Vav, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Vav, .Resh, .Resh, .Yod]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 36 ∧ verseTotal .Hebrew v0_369 = 2338 := ⟨rfl, rfl⟩

/-- Psalms 27:12 (Pym 34, 2757). -/
def v0_370 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .Nun, .Nun, .Yod],
    [.Bet, .Nun, .Pe, .Shin],
    [.Tsadi, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Qof, .Mem, .Vav],
    [.Bet, .Yod],
    [.Ayin, .Dalet, .Yod],
    [.Shin, .Qof, .Resh],
    [.Vav, .Yod, .Pe, .Het],
    [.Het, .Mem, .Samekh]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 34 ∧ verseTotal .Hebrew v0_370 = 2757 := ⟨rfl, rfl⟩

/-- Psalms 27:13 (Pym 31, 1616). -/
def v0_371 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .Lamed, .Alef],
    [.He, .Alef, .Mem, .Nun, .Tav, .Yod],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Tet, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 31 ∧ verseTotal .Hebrew v0_371 = 1616 := ⟨rfl, rfl⟩

/-- Psalms 27:14 (Pym 30, 656). -/
def v0_372 : VerseOf .Hebrew := [
    [.Qof, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Het, .Zayin, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .TsadiFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Vav, .Qof, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 30 ∧ verseTotal .Hebrew v0_372 = 656 := ⟨rfl, rfl⟩

/-- Psalms 28:1 (Pym 57, 4185). -/
def v0_373 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Qof, .Resh, .Alef],
    [.Tsadi, .Vav, .Resh, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Het, .Resh, .Shin],
    [.Mem, .Mem, .Nun, .Yod],
    [.Pe, .NunFinal],
    [.Tav, .Het, .Shin, .He],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Nun, .Mem, .Shin, .Lamed, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 57 ∧ verseTotal .Hebrew v0_373 = 4185 := ⟨rfl, rfl⟩

/-- Psalms 28:2 (Pym 39, 2577). -/
def v0_374 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod],
    [.Bet, .Shin, .Vav, .Ayin, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Nun, .Shin, .Alef, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Yod, .Resh],
    [.Qof, .Dalet, .Shin, .KafFinal]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 39 ∧ verseTotal .Hebrew v0_374 = 2577 := ⟨rfl, rfl⟩

/-- Psalms 28:3 (Pym 49, 3328). -/
def v0_375 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Mem, .Shin, .Kaf, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Resh, .Ayin, .Yod, .He, .MemFinal],
    [.Vav, .Resh, .Ayin, .He],
    [.Bet, .Lamed, .Bet, .Bet, .MemFinal]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 49 ∧ verseTotal .Hebrew v0_375 = 3328 := ⟨rfl, rfl⟩

/-- Psalms 28:4 (Pym 47, 2816). -/
def v0_376 : VerseOf .Hebrew := [
    [.Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Pe, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.He, .Shin, .Bet],
    [.Gimel, .Mem, .Vav, .Lamed, .MemFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 47 ∧ verseTotal .Hebrew v0_376 = 2816 := ⟨rfl, rfl⟩

/-- Psalms 28:5 (Pym 42, 1712). -/
def v0_377 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Yod, .He, .Resh, .Samekh, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Nun, .MemFinal]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 42 ∧ verseTotal .Hebrew v0_377 = 1712 := ⟨rfl, rfl⟩

/-- Psalms 28:6 (Pym 22, 1354). -/
def v0_378 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 22 ∧ verseTotal .Hebrew v0_378 = 1354 := ⟨rfl, rfl⟩

/-- Psalms 28:7 (Pym 47, 1837). -/
def v0_379 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Yod],
    [.Vav, .Mem, .Gimel, .Nun, .Yod],
    [.Bet, .Vav],
    [.Bet, .Tet, .Het],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Nun, .Ayin, .Zayin, .Resh, .Tav, .Yod],
    [.Vav, .Yod, .Ayin, .Lamed, .Zayin],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Mem, .Shin, .Yod, .Resh, .Yod],
    [.Alef, .He, .Vav, .Dalet, .Nun, .Vav]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 47 ∧ verseTotal .Hebrew v0_379 = 1837 := ⟨rfl, rfl⟩

/-- Psalms 28:8 (Pym 28, 1476). -/
def v0_380 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Zayin],
    [.Lamed, .Mem, .Vav],
    [.Vav, .Mem, .Ayin, .Vav, .Zayin],
    [.Yod, .Shin, .Vav, .Ayin, .Vav, .Tav],
    [.Mem, .Shin, .Yod, .Het, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 28 ∧ verseTotal .Hebrew v0_380 = 1476 := ⟨rfl, rfl⟩

/-- Psalms 28:9 (Pym 38, 3002). -/
def v0_381 : VerseOf .Hebrew := [
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Vav, .Resh, .Ayin, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 38 ∧ verseTotal .Hebrew v0_381 = 3002 := ⟨rfl, rfl⟩

/-- Psalms 29:1 (Pym 39, 733). -/
def v0_382 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.He, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .MemFinal],
    [.He, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Ayin, .Zayin]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 39 ∧ verseTotal .Hebrew v0_382 = 733 := ⟨rfl, rfl⟩

/-- Psalms 29:2 (Pym 34, 2243). -/
def v0_383 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Shin, .Mem, .Vav],
    [.He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .He, .Dalet, .Resh, .Tav],
    [.Qof, .Dalet, .Shin]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 34 ∧ verseTotal .Hebrew v0_383 = 2243 := ⟨rfl, rfl⟩

/-- Psalms 29:3 (Pym 38, 1218). -/
def v0_384 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .Bet, .Vav, .Dalet],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 38 ∧ verseTotal .Hebrew v0_384 = 1218 := ⟨rfl, rfl⟩

/-- Psalms 29:4 (Pym 21, 565). -/
def v0_385 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Het],
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Dalet, .Resh]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 21 ∧ verseTotal .Hebrew v0_385 = 565 := ⟨rfl, rfl⟩

/-- Psalms 29:5 (Pym 36, 2228). -/
def v0_386 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Resh],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .Zayin, .Yod],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 36 ∧ verseTotal .Hebrew v0_386 = 2228 := ⟨rfl, rfl⟩

/-- Psalms 29:6 (Pym 33, 1652). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Qof, .Yod, .Dalet, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Ayin, .Gimel, .Lamed],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Shin, .Resh, .Yod, .NunFinal],
    [.Kaf, .Mem, .Vav],
    [.Bet, .NunFinal],
    [.Resh, .Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 33 ∧ verseTotal .Hebrew v0_387 = 1652 := ⟨rfl, rfl⟩

/-- Psalms 29:7 (Pym 17, 1006). -/
def v0_388 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Het, .Tsadi, .Bet],
    [.Lamed, .He, .Bet, .Vav, .Tav],
    [.Alef, .Shin]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 17 ∧ verseTotal .Hebrew v0_388 = 1006 := ⟨rfl, rfl⟩

/-- Psalms 29:8 (Pym 30, 1200). -/
def v0_389 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Yod, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Yod, .Het, .Yod, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Qof, .Dalet, .Shin]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 30 ∧ verseTotal .Hebrew v0_389 = 1200 := ⟨rfl, rfl⟩

/-- Psalms 29:9 (Pym 44, 2191). -/
def v0_390 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Vav, .Lamed, .Lamed],
    [.Alef, .Yod, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Shin, .PeFinal],
    [.Yod, .Ayin, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .He, .Yod, .Kaf, .Lamed, .Vav],
    [.Kaf, .Lamed, .Vav],
    [.Alef, .Mem, .Resh],
    [.Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 44 ∧ verseTotal .Hebrew v0_390 = 2191 := ⟨rfl, rfl⟩

/-- Psalms 29:10 (Pym 28, 1056). -/
def v0_391 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Bet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 28 ∧ verseTotal .Hebrew v0_391 = 1056 := ⟨rfl, rfl⟩

/-- Psalms 29:11 (Pym 31, 1862). -/
def v0_392 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Zayin],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 31 ∧ verseTotal .Hebrew v0_392 = 1862 := ⟨rfl, rfl⟩

/-- Psalms 30:1 (Pym 20, 1742). -/
def v0_393 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Shin, .Yod, .Resh],
    [.Het, .Nun, .Kaf, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 20 ∧ verseTotal .Hebrew v0_393 = 1742 := ⟨rfl, rfl⟩

/-- Psalms 30:2 (Pym 31, 1715). -/
def v0_394 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Mem, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Dalet, .Lamed, .Yod, .Tav, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Het, .Tav],
    [.Alef, .Yod, .Bet, .Yod],
    [.Lamed, .Yod]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 31 ∧ verseTotal .Hebrew v0_394 = 1715 := ⟨rfl, rfl⟩

/-- Psalms 30:3 (Pym 24, 1666). -/
def v0_395 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Tav, .Resh, .Pe, .Alef, .Nun, .Yod]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 24 ∧ verseTotal .Hebrew v0_395 = 1666 := ⟨rfl, rfl⟩

/-- Psalms 30:4 (Pym 34, 2374). -/
def v0_396 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Lamed, .Yod, .Tav],
    [.Mem, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Pe, .Shin, .Yod],
    [.Het, .Yod, .Yod, .Tav, .Nun, .Yod],
    [.Mem, .Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 34 ∧ verseTotal .Hebrew v0_396 = 2374 := ⟨rfl, rfl⟩

/-- Psalms 30:5 (Pym 28, 1101). -/
def v0_397 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Yod, .Dalet, .Yod, .Vav],
    [.Vav, .He, .Vav, .Dalet, .Vav],
    [.Lamed, .Zayin, .Kaf, .Resh],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 28 ∧ verseTotal .Hebrew v0_397 = 1101 := ⟨rfl, rfl⟩

/-- Psalms 30:6 (Pym 38, 1813). -/
def v0_398 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Gimel, .Ayin],
    [.Bet, .Alef, .Pe, .Vav],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Bet, .Resh, .Tsadi, .Vav, .Nun, .Vav],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Bet, .Kaf, .Yod],
    [.Vav, .Lamed, .Bet, .Qof, .Resh],
    [.Resh, .Nun, .He]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 38 ∧ verseTotal .Hebrew v0_398 = 1813 := ⟨rfl, rfl⟩

/-- Psalms 30:7 (Pym 25, 1330). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Bet, .Shin, .Lamed, .Vav, .Yod],
    [.Bet, .Lamed],
    [.Alef, .Mem, .Vav, .Tet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 25 ∧ verseTotal .Hebrew v0_399 = 1330 := ⟨rfl, rfl⟩
