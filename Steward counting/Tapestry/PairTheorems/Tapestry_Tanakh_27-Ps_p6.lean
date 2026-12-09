/-!
# The Tapestry — Tanakh 27-Ps, part 6 of 7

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


/-- Psalms 118:7 (Pym 24, 992). -/
def v5_0 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Bet, .Ayin, .Zayin, .Resh, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Resh, .Alef, .He],
    [.Bet, .Shin, .Nun, .Alef, .Yod]
  ]
theorem v5_0_pair : verseCount .Hebrew v5_0 = 24 ∧ verseTotal .Hebrew v5_0 = 992 := ⟨rfl, rfl⟩

/-- Psalms 118:8 (Pym 21, 655). -/
def v5_1 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Lamed, .Het, .Samekh, .Vav, .Tav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Tet, .Het],
    [.Bet, .Alef, .Dalet, .MemFinal]
  ]
theorem v5_1_pair : verseCount .Hebrew v5_1 = 21 ∧ verseTotal .Hebrew v5_1 = 655 := ⟨rfl, rfl⟩

/-- Psalms 118:9 (Pym 24, 726). -/
def v5_2 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Lamed, .Het, .Samekh, .Vav, .Tav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Tet, .Het],
    [.Bet, .Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal]
  ]
theorem v5_2_pair : verseCount .Hebrew v5_2 = 24 ∧ verseTotal .Hebrew v5_2 = 726 := ⟨rfl, rfl⟩

/-- Psalms 118:10 (Pym 26, 758). -/
def v5_3 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Samekh, .Bet, .Bet, .Vav, .Nun, .Yod],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Yod, .Lamed, .MemFinal]
  ]
theorem v5_3_pair : verseCount .Hebrew v5_3 = 26 ∧ verseTotal .Hebrew v5_3 = 758 := ⟨rfl, rfl⟩

/-- Psalms 118:11 (Pym 27, 820). -/
def v5_4 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Vav, .Nun, .Yod],
    [.Gimel, .MemFinal],
    [.Samekh, .Bet, .Bet, .Vav, .Nun, .Yod],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Yod, .Lamed, .MemFinal]
  ]
theorem v5_4_pair : verseCount .Hebrew v5_4 = 27 ∧ verseTotal .Hebrew v5_4 = 820 := ⟨rfl, rfl⟩

/-- Psalms 118:12 (Pym 38, 1596). -/
def v5_5 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Vav, .Nun, .Yod],
    [.Kaf, .Dalet, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Dalet, .Ayin, .Kaf, .Vav],
    [.Kaf, .Alef, .Shin],
    [.Qof, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Yod, .Lamed, .MemFinal]
  ]
theorem v5_5_pair : verseCount .Hebrew v5_5 = 38 ∧ verseTotal .Hebrew v5_5 = 1596 := ⟨rfl, rfl⟩

/-- Psalms 118:13 (Pym 23, 1058). -/
def v5_6 : VerseOf .Hebrew := [
    [.Dalet, .Het, .He],
    [.Dalet, .Het, .Yod, .Tav, .Nun, .Yod],
    [.Lamed, .Nun, .Pe, .Lamed],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Resh, .Nun, .Yod]
  ]
theorem v5_6_pair : verseCount .Hebrew v5_6 = 23 ∧ verseTotal .Hebrew v5_6 = 1058 := ⟨rfl, rfl⟩

/-- Psalms 118:14 (Pym 22, 1247). -/
def v5_7 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Yod],
    [.Vav, .Zayin, .Mem, .Resh, .Tav],
    [.Yod, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .He]
  ]
theorem v5_7_pair : verseCount .Hebrew v5_7 = 22 ∧ verseTotal .Hebrew v5_7 = 1247 := ⟨rfl, rfl⟩

/-- Psalms 118:15 (Pym 37, 1649). -/
def v5_8 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Resh, .Nun, .He],
    [.Vav, .Yod, .Shin, .Vav, .Ayin, .He],
    [.Bet, .Alef, .He, .Lamed, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Het, .Yod, .Lamed]
  ]
theorem v5_8_pair : verseCount .Hebrew v5_8 = 37 ∧ verseTotal .Hebrew v5_8 = 1649 := ⟨rfl, rfl⟩

/-- Psalms 118:16 (Pym 27, 986). -/
def v5_9 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Vav, .Mem, .Mem, .He],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Het, .Yod, .Lamed]
  ]
theorem v5_9_pair : verseCount .Hebrew v5_9 = 27 ∧ verseTotal .Hebrew v5_9 = 986 := ⟨rfl, rfl⟩

/-- Psalms 118:17 (Pym 23, 1314). -/
def v5_10 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Het, .Yod, .He],
    [.Vav, .Alef, .Samekh, .Pe, .Resh],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Yod, .He]
  ]
theorem v5_10_pair : verseCount .Hebrew v5_10 = 23 ∧ verseTotal .Hebrew v5_10 = 1314 := ⟨rfl, rfl⟩

/-- Psalms 118:18 (Pym 22, 1688). -/
def v5_11 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Resh],
    [.Yod, .Samekh, .Resh, .Nun, .Yod],
    [.Yod, .He],
    [.Vav, .Lamed, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Nun, .Yod]
  ]
theorem v5_11_pair : verseCount .Hebrew v5_11 = 22 ∧ verseTotal .Hebrew v5_11 = 1688 := ⟨rfl, rfl⟩

/-- Psalms 118:19 (Pym 24, 1385). -/
def v5_12 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het, .Vav],
    [.Lamed, .Yod],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Alef, .Bet, .Alef],
    [.Bet, .MemFinal],
    [.Alef, .Vav, .Dalet, .He],
    [.Yod, .He]
  ]
theorem v5_12_pair : verseCount .Hebrew v5_12 = 24 ∧ verseTotal .Hebrew v5_12 = 1385 := ⟨rfl, rfl⟩

/-- Psalms 118:20 (Pym 23, 924). -/
def v5_13 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.He, .Shin, .Ayin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Vav]
  ]
theorem v5_13_pair : verseCount .Hebrew v5_13 = 23 ∧ verseTotal .Hebrew v5_13 = 924 := ⟨rfl, rfl⟩

/-- Psalms 118:21 (Pym 24, 1533). -/
def v5_14 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Nun, .Yod, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .He]
  ]
theorem v5_14_pair : verseCount .Hebrew v5_14 = 24 ∧ verseTotal .Hebrew v5_14 = 1533 := ⟨rfl, rfl⟩

/-- Psalms 118:22 (Pym 24, 1359). -/
def v5_15 : VerseOf .Hebrew := [
    [.Alef, .Bet, .NunFinal],
    [.Mem, .Alef, .Samekh, .Vav],
    [.He, .Bet, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Pe, .Nun, .He]
  ]
theorem v5_15_pair : verseCount .Hebrew v5_15 = 24 ∧ verseTotal .Hebrew v5_15 = 1359 := ⟨rfl, rfl⟩

/-- Psalms 118:23 (Pym 29, 2070). -/
def v5_16 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.He, .Yod, .Alef],
    [.Nun, .Pe, .Lamed, .Alef, .Tav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v5_16_pair : verseCount .Hebrew v5_16 = 29 ∧ verseTotal .Hebrew v5_16 = 2070 := ⟨rfl, rfl⟩

/-- Psalms 118:24 (Pym 26, 989). -/
def v5_17 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Gimel, .Yod, .Lamed, .He],
    [.Vav, .Nun, .Shin, .Mem, .Het, .He],
    [.Bet, .Vav]
  ]
theorem v5_17_pair : verseCount .Hebrew v5_17 = 26 ∧ verseTotal .Hebrew v5_17 = 989 := ⟨rfl, rfl⟩

/-- Psalms 118:25 (Pym 30, 802). -/
def v5_18 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Alef],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Nun, .Alef],
    [.Alef, .Nun, .Alef],
    [.Yod, .He, .Vav, .He],
    [.He, .Tsadi, .Lamed, .Yod, .Het, .He],
    [.Nun, .Alef]
  ]
theorem v5_18_pair : verseCount .Hebrew v5_18 = 30 ∧ verseTotal .Hebrew v5_18 = 802 := ⟨rfl, rfl⟩

/-- Psalms 118:26 (Pym 29, 1420). -/
def v5_19 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.He, .Bet, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Kaf, .Nun, .Vav, .Kaf, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_19_pair : verseCount .Hebrew v5_19 = 29 ∧ verseTotal .Hebrew v5_19 = 1420 := ⟨rfl, rfl⟩

/-- Psalms 118:27 (Pym 37, 2054). -/
def v5_20 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Samekh, .Resh, .Vav],
    [.Het, .Gimel],
    [.Bet, .Ayin, .Bet, .Tav, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Qof, .Resh, .Nun, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v5_20_pair : verseCount .Hebrew v5_20 = 37 ∧ verseTotal .Hebrew v5_20 = 2054 := ⟨rfl, rfl⟩

/-- Psalms 118:28 (Pym 21, 837). -/
def v5_21 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Vav, .Dalet, .KafFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Resh, .Vav, .Mem, .Mem, .KafFinal]
  ]
theorem v5_21_pair : verseCount .Hebrew v5_21 = 21 ∧ verseTotal .Hebrew v5_21 = 837 := ⟨rfl, rfl⟩

/-- Psalms 118:29 (Pym 25, 408). -/
def v5_22 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_22_pair : verseCount .Hebrew v5_22 = 25 ∧ verseTotal .Hebrew v5_22 = 408 := ⟨rfl, rfl⟩

/-- Psalms 119:1 (Pym 27, 2379). -/
def v5_23 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Tav, .Mem, .Yod, .Mem, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_23_pair : verseCount .Hebrew v5_23 = 27 ∧ verseTotal .Hebrew v5_23 = 2379 := ⟨rfl, rfl⟩

/-- Psalms 119:2 (Pym 25, 1966). -/
def v5_24 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Nun, .Tsadi, .Resh, .Yod],
    [.Ayin, .Dalet, .Tav, .Yod, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet],
    [.Yod, .Dalet, .Resh, .Shin, .Vav, .He, .Vav]
  ]
theorem v5_24_pair : verseCount .Hebrew v5_24 = 25 ∧ verseTotal .Hebrew v5_24 = 1966 := ⟨rfl, rfl⟩

/-- Psalms 119:3 (Pym 22, 712). -/
def v5_25 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Lamed, .Alef],
    [.Pe, .Ayin, .Lamed, .Vav],
    [.Ayin, .Vav, .Lamed, .He],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.He, .Lamed, .Kaf, .Vav]
  ]
theorem v5_25_pair : verseCount .Hebrew v5_25 = 22 ∧ verseTotal .Hebrew v5_25 = 712 := ⟨rfl, rfl⟩

/-- Psalms 119:4 (Pym 20, 1746). -/
def v5_26 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Tsadi, .Vav, .Yod, .Tav, .He],
    [.Pe, .Qof, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Alef, .Dalet]
  ]
theorem v5_26_pair : verseCount .Hebrew v5_26 = 20 ∧ verseTotal .Hebrew v5_26 = 1746 := ⟨rfl, rfl⟩

/-- Psalms 119:5 (Pym 20, 1077). -/
def v5_27 : VerseOf .Hebrew := [
    [.Alef, .Het, .Lamed, .Yod],
    [.Yod, .Kaf, .Nun, .Vav],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Het, .Qof, .Yod, .KafFinal]
  ]
theorem v5_27_pair : verseCount .Hebrew v5_27 = 20 ∧ verseTotal .Hebrew v5_27 = 1077 := ⟨rfl, rfl⟩

/-- Psalms 119:6 (Pym 24, 1033). -/
def v5_28 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Vav, .Shin],
    [.Bet, .He, .Bet, .Yod, .Tet, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v5_28_pair : verseCount .Hebrew v5_28 = 24 ∧ verseTotal .Hebrew v5_28 = 1033 := ⟨rfl, rfl⟩

/-- Psalms 119:7 (Pym 25, 1316). -/
def v5_29 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Bet, .Yod, .Shin, .Resh],
    [.Lamed, .Bet, .Bet],
    [.Bet, .Lamed, .Mem, .Dalet, .Yod],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tsadi, .Dalet, .Qof, .KafFinal]
  ]
theorem v5_29_pair : verseCount .Hebrew v5_29 = 25 ∧ verseTotal .Hebrew v5_29 = 1316 := ⟨rfl, rfl⟩

/-- Psalms 119:8 (Pym 23, 1769). -/
def v5_30 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Het, .Qof, .Yod, .KafFinal],
    [.Alef, .Shin, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v5_30_pair : verseCount .Hebrew v5_30 = 23 ∧ verseTotal .Hebrew v5_30 = 1769 := ⟨rfl, rfl⟩

/-- Psalms 119:9 (Pym 25, 1841). -/
def v5_31 : VerseOf .Hebrew := [
    [.Bet, .Mem, .He],
    [.Yod, .Zayin, .Kaf, .He],
    [.Nun, .Ayin, .Resh],
    [.Alef, .Tav],
    [.Alef, .Resh, .Het, .Vav],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v5_31_pair : verseCount .Hebrew v5_31 = 25 ∧ verseTotal .Hebrew v5_31 = 1841 := ⟨rfl, rfl⟩

/-- Psalms 119:10 (Pym 26, 2428). -/
def v5_32 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Dalet, .Resh, .Shin, .Tav, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Gimel, .Nun, .Yod],
    [.Mem, .Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v5_32_pair : verseCount .Hebrew v5_32 = 26 ∧ verseTotal .Hebrew v5_32 = 2428 := ⟨rfl, rfl⟩

/-- Psalms 119:11 (Pym 26, 1625). -/
def v5_33 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Bet, .Yod],
    [.Tsadi, .Pe, .Nun, .Tav, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Lamed, .Alef],
    [.Alef, .Het, .Tet, .Alef],
    [.Lamed, .KafFinal]
  ]
theorem v5_33_pair : verseCount .Hebrew v5_33 = 26 ∧ verseTotal .Hebrew v5_33 = 1625 := ⟨rfl, rfl⟩

/-- Psalms 119:12 (Pym 20, 932). -/
def v5_34 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Dalet, .Nun, .Yod],
    [.Het, .Qof, .Yod, .KafFinal]
  ]
theorem v5_34_pair : verseCount .Hebrew v5_34 = 20 ∧ verseTotal .Hebrew v5_34 = 932 := ⟨rfl, rfl⟩

/-- Psalms 119:13 (Pym 20, 2141). -/
def v5_35 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Pe, .Tav, .Yod],
    [.Samekh, .Pe, .Resh, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Pe, .Yod, .KafFinal]
  ]
theorem v5_35_pair : verseCount .Hebrew v5_35 = 20 ∧ verseTotal .Hebrew v5_35 = 2141 := ⟨rfl, rfl⟩

/-- Psalms 119:14 (Pym 22, 1977). -/
def v5_36 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Shin, .Shin, .Tav, .Yod],
    [.Kaf, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Vav, .NunFinal]
  ]
theorem v5_36_pair : verseCount .Hebrew v5_36 = 22 ∧ verseTotal .Hebrew v5_36 = 1977 := ⟨rfl, rfl⟩

/-- Psalms 119:15 (Pym 23, 1212). -/
def v5_37 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Qof, .Dalet, .Yod, .KafFinal],
    [.Alef, .Shin, .Yod, .Het, .He],
    [.Vav, .Alef, .Bet, .Yod, .Tet, .He],
    [.Alef, .Resh, .Het, .Tav, .Yod, .KafFinal]
  ]
theorem v5_37_pair : verseCount .Hebrew v5_37 = 23 ∧ verseTotal .Hebrew v5_37 = 1212 := ⟨rfl, rfl⟩

/-- Psalms 119:16 (Pym 22, 2267). -/
def v5_38 : VerseOf .Hebrew := [
    [.Bet, .Het, .Qof, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Tav, .Ayin, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Kaf, .Het],
    [.Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v5_38_pair : verseCount .Hebrew v5_38 = 22 ∧ verseTotal .Hebrew v5_38 = 2267 := ⟨rfl, rfl⟩

/-- Psalms 119:17 (Pym 23, 1071). -/
def v5_39 : VerseOf .Hebrew := [
    [.Gimel, .Mem, .Lamed],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Het, .Yod, .He],
    [.Vav, .Alef, .Shin, .Mem, .Resh, .He],
    [.Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v5_39_pair : verseCount .Hebrew v5_39 = 23 ∧ verseTotal .Hebrew v5_39 = 1071 := ⟨rfl, rfl⟩

/-- Psalms 119:18 (Pym 24, 1839). -/
def v5_40 : VerseOf .Hebrew := [
    [.Gimel, .Lamed],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Tet, .He],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Mem, .Tav, .Vav, .Resh, .Tav, .KafFinal]
  ]
theorem v5_40_pair : verseCount .Hebrew v5_40 = 24 ∧ verseTotal .Hebrew v5_40 = 1839 := ⟨rfl, rfl⟩

/-- Psalms 119:19 (Pym 26, 2374). -/
def v5_41 : VerseOf .Hebrew := [
    [.Gimel, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed],
    [.Tav, .Samekh, .Tav, .Resh],
    [.Mem, .Mem, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v5_41_pair : verseCount .Hebrew v5_41 = 26 ∧ verseTotal .Hebrew v5_41 = 2374 := ⟨rfl, rfl⟩

/-- Psalms 119:20 (Pym 26, 2158). -/
def v5_42 : VerseOf .Hebrew := [
    [.Gimel, .Resh, .Samekh, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Tav, .Alef, .Bet, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav]
  ]
theorem v5_42_pair : verseCount .Hebrew v5_42 = 26 ∧ verseTotal .Hebrew v5_42 = 2158 := ⟨rfl, rfl⟩

/-- Psalms 119:21 (Pym 26, 2155). -/
def v5_43 : VerseOf .Hebrew := [
    [.Gimel, .Ayin, .Resh, .Tav],
    [.Zayin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.He, .Shin, .Gimel, .Yod, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v5_43_pair : verseCount .Hebrew v5_43 = 26 ∧ verseTotal .Hebrew v5_43 = 2155 := ⟨rfl, rfl⟩

/-- Psalms 119:22 (Pym 26, 1781). -/
def v5_44 : VerseOf .Hebrew := [
    [.Gimel, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Het, .Resh, .Pe, .He],
    [.Vav, .Bet, .Vav, .Zayin],
    [.Kaf, .Yod],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal],
    [.Nun, .Tsadi, .Resh, .Tav, .Yod]
  ]
theorem v5_44_pair : verseCount .Hebrew v5_44 = 26 ∧ verseTotal .Hebrew v5_44 = 1781 := ⟨rfl, rfl⟩

/-- Psalms 119:23 (Pym 30, 1749). -/
def v5_45 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod],
    [.Nun, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Shin, .Yod, .Het],
    [.Bet, .Het, .Qof, .Yod, .KafFinal]
  ]
theorem v5_45_pair : verseCount .Hebrew v5_45 = 30 ∧ verseTotal .Hebrew v5_45 = 1749 := ⟨rfl, rfl⟩

/-- Psalms 119:24 (Pym 20, 2228). -/
def v5_46 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal],
    [.Shin, .Ayin, .Shin, .Ayin, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .Tsadi, .Tav, .Yod]
  ]
theorem v5_46_pair : verseCount .Hebrew v5_46 = 20 ∧ verseTotal .Hebrew v5_46 = 2228 := ⟨rfl, rfl⟩

/-- Psalms 119:25 (Pym 21, 1255). -/
def v5_47 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Qof, .He],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.Nun, .Pe, .Shin, .Yod],
    [.Het, .Yod, .Nun, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v5_47_pair : verseCount .Hebrew v5_47 = 21 ∧ verseTotal .Hebrew v5_47 = 1255 := ⟨rfl, rfl⟩

/-- Psalms 119:26 (Pym 24, 1842). -/
def v5_48 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Samekh, .Pe, .Resh, .Tav, .Yod],
    [.Vav, .Tav, .Ayin, .Nun, .Nun, .Yod],
    [.Lamed, .Mem, .Dalet, .Nun, .Yod],
    [.Het, .Qof, .Yod, .KafFinal]
  ]
theorem v5_48_pair : verseCount .Hebrew v5_48 = 24 ∧ verseTotal .Hebrew v5_48 = 1842 := ⟨rfl, rfl⟩

/-- Psalms 119:27 (Pym 30, 1500). -/
def v5_49 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal],
    [.He, .Bet, .Yod, .Nun, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Yod, .Het, .He],
    [.Bet, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v5_49_pair : verseCount .Hebrew v5_49 = 30 ∧ verseTotal .Hebrew v5_49 = 1500 := ⟨rfl, rfl⟩

/-- Psalms 119:28 (Pym 23, 1469). -/
def v5_50 : VerseOf .Hebrew := [
    [.Dalet, .Lamed, .Pe, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Tav, .Vav, .Gimel, .He],
    [.Qof, .Yod, .Mem, .Nun, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v5_50_pair : verseCount .Hebrew v5_50 = 23 ∧ verseTotal .Hebrew v5_50 = 1469 := ⟨rfl, rfl⟩

/-- Psalms 119:29 (Pym 23, 2379). -/
def v5_51 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Qof, .Resh],
    [.He, .Samekh, .Resh],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Het, .Nun, .Nun, .Yod]
  ]
theorem v5_51_pair : verseCount .Hebrew v5_51 = 23 ∧ verseTotal .Hebrew v5_51 = 2379 := ⟨rfl, rfl⟩

/-- Psalms 119:30 (Pym 24, 2131). -/
def v5_52 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Mem, .Vav, .Nun, .He],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Shin, .Vav, .Yod, .Tav, .Yod]
  ]
theorem v5_52_pair : verseCount .Hebrew v5_52 = 24 ∧ verseTotal .Hebrew v5_52 = 2131 := ⟨rfl, rfl⟩

/-- Psalms 119:31 (Pym 24, 1857). -/
def v5_53 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Qof, .Tav, .Yod],
    [.Bet, .Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Yod, .Shin, .Nun, .Yod]
  ]
theorem v5_53_pair : verseCount .Hebrew v5_53 = 24 ∧ verseTotal .Hebrew v5_53 = 1857 := ⟨rfl, rfl⟩

/-- Psalms 119:32 (Pym 23, 1779). -/
def v5_54 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Resh, .Vav, .TsadiFinal],
    [.Kaf, .Yod],
    [.Tav, .Resh, .Het, .Yod, .Bet],
    [.Lamed, .Bet, .Yod]
  ]
theorem v5_54_pair : verseCount .Hebrew v5_54 = 23 ∧ verseTotal .Hebrew v5_54 = 1779 := ⟨rfl, rfl⟩

/-- Psalms 119:33 (Pym 25, 1183). -/
def v5_55 : VerseOf .Hebrew := [
    [.He, .Vav, .Resh, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Het, .Qof, .Yod, .KafFinal],
    [.Vav, .Alef, .Tsadi, .Resh, .Nun, .He],
    [.Ayin, .Qof, .Bet]
  ]
theorem v5_55_pair : verseCount .Hebrew v5_55 = 25 ∧ verseTotal .Hebrew v5_55 = 1183 := ⟨rfl, rfl⟩

/-- Psalms 119:34 (Pym 28, 2141). -/
def v5_56 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Nun, .Nun, .Yod],
    [.Vav, .Alef, .Tsadi, .Resh, .He],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Vav, .Alef, .Shin, .Mem, .Resh, .Nun, .He],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet]
  ]
theorem v5_56_pair : verseCount .Hebrew v5_56 = 28 ∧ verseTotal .Hebrew v5_56 = 2141 := ⟨rfl, rfl⟩

/-- Psalms 119:35 (Pym 27, 1955). -/
def v5_57 : VerseOf .Hebrew := [
    [.He, .Dalet, .Resh, .Yod, .Kaf, .Nun, .Yod],
    [.Bet, .Nun, .Tav, .Yod, .Bet],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Vav],
    [.Het, .Pe, .Tsadi, .Tav, .Yod]
  ]
theorem v5_57_pair : verseCount .Hebrew v5_57 = 27 ∧ verseTotal .Hebrew v5_57 = 1955 := ⟨rfl, rfl⟩

/-- Psalms 119:36 (Pym 21, 827). -/
def v5_58 : VerseOf .Hebrew := [
    [.He, .Tet],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Lamed],
    [.Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Tsadi, .Ayin]
  ]
theorem v5_58_pair : verseCount .Hebrew v5_58 = 21 ∧ verseTotal .Hebrew v5_58 = 827 := ⟨rfl, rfl⟩

/-- Psalms 119:37 (Pym 25, 1695). -/
def v5_59 : VerseOf .Hebrew := [
    [.He, .Ayin, .Bet, .Resh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Resh, .Alef, .Vav, .Tav],
    [.Shin, .Vav, .Alef],
    [.Bet, .Dalet, .Resh, .Kaf, .KafFinal],
    [.Het, .Yod, .Nun, .Yod]
  ]
theorem v5_59_pair : verseCount .Hebrew v5_59 = 25 ∧ verseTotal .Hebrew v5_59 = 1695 := ⟨rfl, rfl⟩

/-- Psalms 119:38 (Pym 22, 2094). -/
def v5_60 : VerseOf .Hebrew := [
    [.He, .Qof, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .Resh, .Alef, .Tav, .KafFinal]
  ]
theorem v5_60_pair : verseCount .Hebrew v5_60 = 22 ∧ verseTotal .Hebrew v5_60 = 2094 := ⟨rfl, rfl⟩

/-- Psalms 119:39 (Pym 30, 2655). -/
def v5_61 : VerseOf .Hebrew := [
    [.He, .Ayin, .Bet, .Resh],
    [.Het, .Resh, .Pe, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Resh, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v5_61_pair : verseCount .Hebrew v5_61 = 30 ∧ verseTotal .Hebrew v5_61 = 2655 := ⟨rfl, rfl⟩

/-- Psalms 119:40 (Pym 24, 1811). -/
def v5_62 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Tav, .Alef, .Bet, .Tav, .Yod],
    [.Lamed, .Pe, .Qof, .Dalet, .Yod, .KafFinal],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Het, .Yod, .Nun, .Yod]
  ]
theorem v5_62_pair : verseCount .Hebrew v5_62 = 24 ∧ verseTotal .Hebrew v5_62 = 1811 := ⟨rfl, rfl⟩

/-- Psalms 119:41 (Pym 26, 2074). -/
def v5_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Nun, .Yod],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Kaf, .Alef, .Mem, .Resh, .Tav, .KafFinal]
  ]
theorem v5_63_pair : verseCount .Hebrew v5_63 = 26 ∧ verseTotal .Hebrew v5_63 = 2074 := ⟨rfl, rfl⟩

/-- Psalms 119:42 (Pym 24, 1323). -/
def v5_64 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Nun, .He],
    [.Het, .Resh, .Pe, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Bet, .Tet, .Het, .Tav, .Yod],
    [.Bet, .Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v5_64_pair : verseCount .Hebrew v5_64 = 24 ∧ verseTotal .Hebrew v5_64 = 1323 := ⟨rfl, rfl⟩

/-- Psalms 119:43 (Pym 33, 2420). -/
def v5_65 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tsadi, .Lamed],
    [.Mem, .Pe, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Mem, .Tav],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Tet, .KafFinal],
    [.Yod, .Het, .Lamed, .Tav, .Yod]
  ]
theorem v5_65_pair : verseCount .Hebrew v5_65 = 33 ∧ verseTotal .Hebrew v5_65 = 2420 := ⟨rfl, rfl⟩

/-- Psalms 119:44 (Pym 23, 2288). -/
def v5_66 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Mem, .Resh, .He],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v5_66_pair : verseCount .Hebrew v5_66 = 23 ∧ verseTotal .Hebrew v5_66 = 2288 := ⟨rfl, rfl⟩

/-- Psalms 119:45 (Pym 24, 1842). -/
def v5_67 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He, .Lamed, .Kaf, .He],
    [.Bet, .Resh, .Het, .Bet, .He],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Dalet, .Yod, .KafFinal],
    [.Dalet, .Resh, .Shin, .Tav, .Yod]
  ]
theorem v5_67_pair : verseCount .Hebrew v5_67 = 24 ∧ verseTotal .Hebrew v5_67 = 1842 := ⟨rfl, rfl⟩

/-- Psalms 119:46 (Pym 27, 1267). -/
def v5_68 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Bet, .Ayin, .Dalet, .Tav, .Yod, .KafFinal],
    [.Nun, .Gimel, .Dalet],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Vav, .Shin]
  ]
theorem v5_68_pair : verseCount .Hebrew v5_68 = 27 ∧ verseTotal .Hebrew v5_68 = 1267 := ⟨rfl, rfl⟩

/-- Psalms 119:47 (Pym 22, 2634). -/
def v5_69 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Tav, .Ayin, .Shin, .Ayin],
    [.Bet, .Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet, .Tav, .Yod]
  ]
theorem v5_69_pair : verseCount .Hebrew v5_69 = 22 ∧ verseTotal .Hebrew v5_69 = 2634 := ⟨rfl, rfl⟩

/-- Psalms 119:48 (Pym 34, 2404). -/
def v5_70 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Alef],
    [.Kaf, .Pe, .Yod],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Yod, .Het, .He],
    [.Bet, .Het, .Qof, .Yod, .KafFinal]
  ]
theorem v5_70_pair : verseCount .Hebrew v5_70 = 34 ∧ verseTotal .Hebrew v5_70 = 2404 := ⟨rfl, rfl⟩

/-- Psalms 119:49 (Pym 22, 1668). -/
def v5_71 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Lamed, .Tav, .Nun, .Yod]
  ]
theorem v5_71_pair : verseCount .Hebrew v5_71 = 22 ∧ verseTotal .Hebrew v5_71 = 1668 := ⟨rfl, rfl⟩

/-- Psalms 119:50 (Pym 25, 2227). -/
def v5_72 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Mem, .Tav, .Yod],
    [.Bet, .Ayin, .Nun, .Yod, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Het, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v5_72_pair : verseCount .Hebrew v5_72 = 25 ∧ verseTotal .Hebrew v5_72 = 2227 := ⟨rfl, rfl⟩

/-- Psalms 119:51 (Pym 28, 1951). -/
def v5_73 : VerseOf .Hebrew := [
    [.Zayin, .Dalet, .Yod, .MemFinal],
    [.He, .Lamed, .Yod, .Tsadi, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Nun, .Tet, .Yod, .Tav, .Yod]
  ]
theorem v5_73_pair : verseCount .Hebrew v5_73 = 28 ∧ verseTotal .Hebrew v5_73 = 1951 := ⟨rfl, rfl⟩

/-- Psalms 119:52 (Pym 26, 1813). -/
def v5_74 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav, .Nun, .Het, .MemFinal]
  ]
theorem v5_74_pair : verseCount .Hebrew v5_74 = 26 ∧ verseTotal .Hebrew v5_74 = 1813 := ⟨rfl, rfl⟩

/-- Psalms 119:53 (Pym 26, 2443). -/
def v5_75 : VerseOf .Hebrew := [
    [.Zayin, .Lamed, .Ayin, .Pe, .He],
    [.Alef, .Het, .Zayin, .Tav, .Nun, .Yod],
    [.Mem, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Bet, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal]
  ]
theorem v5_75_pair : verseCount .Hebrew v5_75 = 26 ∧ verseTotal .Hebrew v5_75 = 2443 := ⟨rfl, rfl⟩

/-- Psalms 119:54 (Pym 23, 1525). -/
def v5_76 : VerseOf .Hebrew := [
    [.Zayin, .Mem, .Resh, .Vav, .Tav],
    [.He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Het, .Qof, .Yod, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Mem, .Gimel, .Vav, .Resh, .Yod]
  ]
theorem v5_76_pair : verseCount .Hebrew v5_76 = 23 ∧ verseTotal .Hebrew v5_76 = 1525 := ⟨rfl, rfl⟩

/-- Psalms 119:55 (Pym 28, 2678). -/
def v5_77 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Shin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Shin, .Mem, .Resh, .He],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal]
  ]
theorem v5_77_pair : verseCount .Hebrew v5_77 = 28 ∧ verseTotal .Hebrew v5_77 = 2678 := ⟨rfl, rfl⟩

/-- Psalms 119:56 (Pym 21, 1862). -/
def v5_78 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Dalet, .Yod, .KafFinal],
    [.Nun, .Tsadi, .Resh, .Tav, .Yod]
  ]
theorem v5_78_pair : verseCount .Hebrew v5_78 = 21 ∧ verseTotal .Hebrew v5_78 = 1862 := ⟨rfl, rfl⟩

/-- Psalms 119:57 (Pym 22, 1631). -/
def v5_79 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Qof, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal]
  ]
theorem v5_79_pair : verseCount .Hebrew v5_79 = 22 ∧ verseTotal .Hebrew v5_79 = 1631 := ⟨rfl, rfl⟩

/-- Psalms 119:58 (Pym 24, 1501). -/
def v5_80 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Yod, .Tav, .Yod],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet],
    [.Het, .Nun, .Nun, .Yod],
    [.Kaf, .Alef, .Mem, .Resh, .Tav, .KafFinal]
  ]
theorem v5_80_pair : verseCount .Hebrew v5_80 = 24 ∧ verseTotal .Hebrew v5_80 = 1501 := ⟨rfl, rfl⟩

/-- Psalms 119:59 (Pym 26, 2056). -/
def v5_81 : VerseOf .Hebrew := [
    [.Het, .Shin, .Bet, .Tav, .Yod],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Vav, .Alef, .Shin, .Yod, .Bet, .He],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal]
  ]
theorem v5_81_pair : verseCount .Hebrew v5_81 = 26 ∧ verseTotal .Hebrew v5_81 = 2056 := ⟨rfl, rfl⟩

/-- Psalms 119:60 (Pym 25, 2796). -/
def v5_82 : VerseOf .Hebrew := [
    [.Het, .Shin, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Tav, .Mem, .He, .Mem, .He, .Tav, .Yod],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v5_82_pair : verseCount .Hebrew v5_82 = 25 ∧ verseTotal .Hebrew v5_82 = 2796 := ⟨rfl, rfl⟩

/-- Psalms 119:61 (Pym 26, 2605). -/
def v5_83 : VerseOf .Hebrew := [
    [.Het, .Bet, .Lamed, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Vav, .Dalet, .Nun, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Het, .Tav, .Yod]
  ]
theorem v5_83_pair : verseCount .Hebrew v5_83 = 26 ∧ verseTotal .Hebrew v5_83 = 2605 := ⟨rfl, rfl⟩

/-- Psalms 119:62 (Pym 31, 1980). -/
def v5_84 : VerseOf .Hebrew := [
    [.Het, .Tsadi, .Vav, .Tav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Alef, .Qof, .Vav, .MemFinal],
    [.Lamed, .He, .Vav, .Dalet, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tsadi, .Dalet, .Qof, .KafFinal]
  ]
theorem v5_84_pair : verseCount .Hebrew v5_84 = 31 ∧ verseTotal .Hebrew v5_84 = 1980 := ⟨rfl, rfl⟩

/-- Psalms 119:63 (Pym 29, 1895). -/
def v5_85 : VerseOf .Hebrew := [
    [.Het, .Bet, .Resh],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Alef, .Vav, .KafFinal],
    [.Vav, .Lamed, .Shin, .Mem, .Resh, .Yod],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal]
  ]
theorem v5_85_pair : verseCount .Hebrew v5_85 = 29 ∧ verseTotal .Hebrew v5_85 = 1895 := ⟨rfl, rfl⟩

/-- Psalms 119:64 (Pym 25, 762). -/
def v5_86 : VerseOf .Hebrew := [
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Het, .Qof, .Yod, .KafFinal],
    [.Lamed, .Mem, .Dalet, .Nun, .Yod]
  ]
theorem v5_86_pair : verseCount .Hebrew v5_86 = 25 ∧ verseTotal .Hebrew v5_86 = 762 := ⟨rfl, rfl⟩

/-- Psalms 119:65 (Pym 22, 1275). -/
def v5_87 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v5_87_pair : verseCount .Hebrew v5_87 = 22 ∧ verseTotal .Hebrew v5_87 = 1275 := ⟨rfl, rfl⟩

/-- Psalms 119:66 (Pym 30, 1854). -/
def v5_88 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Tet, .Ayin, .MemFinal],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Lamed, .Mem, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.He, .Alef, .Mem, .Nun, .Tav, .Yod]
  ]
theorem v5_88_pair : verseCount .Hebrew v5_88 = 30 ∧ verseTotal .Hebrew v5_88 = 1854 := ⟨rfl, rfl⟩

/-- Psalms 119:67 (Pym 27, 2834). -/
def v5_89 : VerseOf .Hebrew := [
    [.Tet, .Resh, .MemFinal],
    [.Alef, .Ayin, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Shin, .Gimel, .Gimel],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Shin, .Mem, .Resh, .Tav, .Yod]
  ]
theorem v5_89_pair : verseCount .Hebrew v5_89 = 27 ∧ verseTotal .Hebrew v5_89 = 2834 := ⟨rfl, rfl⟩

/-- Psalms 119:68 (Pym 20, 762). -/
def v5_90 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Alef, .Tav, .He],
    [.Vav, .Mem, .Tet, .Yod, .Bet],
    [.Lamed, .Mem, .Dalet, .Nun, .Yod],
    [.Het, .Qof, .Yod, .KafFinal]
  ]
theorem v5_90_pair : verseCount .Hebrew v5_90 = 20 ∧ verseTotal .Hebrew v5_90 = 762 := ⟨rfl, rfl⟩

/-- Psalms 119:69 (Pym 31, 1552). -/
def v5_91 : VerseOf .Hebrew := [
    [.Tet, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Shin, .Qof, .Resh],
    [.Zayin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet],
    [.Alef, .Tsadi, .Resh],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal]
  ]
theorem v5_91_pair : verseCount .Hebrew v5_91 = 31 ∧ verseTotal .Hebrew v5_91 = 1552 := ⟨rfl, rfl⟩

/-- Psalms 119:70 (Pym 24, 2758). -/
def v5_92 : VerseOf .Hebrew := [
    [.Tet, .Pe, .Shin],
    [.Kaf, .Het, .Lamed, .Bet],
    [.Lamed, .Bet, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Shin, .Ayin, .Shin, .Ayin, .Tav, .Yod]
  ]
theorem v5_92_pair : verseCount .Hebrew v5_92 = 24 ∧ verseTotal .Hebrew v5_92 = 2758 := ⟨rfl, rfl⟩

/-- Psalms 119:71 (Pym 24, 1030). -/
def v5_93 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Lamed, .Mem, .Dalet],
    [.Het, .Qof, .Yod, .KafFinal]
  ]
theorem v5_93_pair : verseCount .Hebrew v5_93 = 24 ∧ verseTotal .Hebrew v5_93 = 1030 := ⟨rfl, rfl⟩

/-- Psalms 119:72 (Pym 24, 1514). -/
def v5_94 : VerseOf .Hebrew := [
    [.Tet, .Vav, .Bet],
    [.Lamed, .Yod],
    [.Tav, .Vav, .Resh, .Tav],
    [.Pe, .Yod, .KafFinal],
    [.Mem, .Alef, .Lamed, .Pe, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal]
  ]
theorem v5_94_pair : verseCount .Hebrew v5_94 = 24 ∧ verseTotal .Hebrew v5_94 = 1514 := ⟨rfl, rfl⟩

/-- Psalms 119:73 (Pym 36, 1467). -/
def v5_95 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Ayin, .Shin, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Kaf, .Vav, .Nun, .Nun, .Vav, .Nun, .Yod],
    [.He, .Bet, .Yod, .Nun, .Nun, .Yod],
    [.Vav, .Alef, .Lamed, .Mem, .Dalet, .He],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v5_95_pair : verseCount .Hebrew v5_95 = 36 ∧ verseTotal .Hebrew v5_95 = 1467 := ⟨rfl, rfl⟩

/-- Psalms 119:74 (Pym 29, 1632). -/
def v5_96 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Alef, .Yod, .KafFinal],
    [.Yod, .Resh, .Alef, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh, .KafFinal],
    [.Yod, .Het, .Lamed, .Tav, .Yod]
  ]
theorem v5_96_pair : verseCount .Hebrew v5_96 = 29 ∧ verseTotal .Hebrew v5_96 = 1632 := ⟨rfl, rfl⟩

/-- Psalms 119:75 (Pym 32, 1901). -/
def v5_97 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Nun, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v5_97_pair : verseCount .Hebrew v5_97 = 32 ∧ verseTotal .Hebrew v5_97 = 1901 := ⟨rfl, rfl⟩

/-- Psalms 119:76 (Pym 26, 1163). -/
def v5_98 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Nun, .Alef],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Lamed, .Nun, .Het, .Mem, .Nun, .Yod],
    [.Kaf, .Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v5_98_pair : verseCount .Hebrew v5_98 = 26 ∧ verseTotal .Hebrew v5_98 = 1163 := ⟨rfl, rfl⟩

/-- Psalms 119:77 (Pym 28, 2193). -/
def v5_99 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Alef, .Vav, .Nun, .Yod],
    [.Resh, .Het, .Mem, .Yod, .KafFinal],
    [.Vav, .Alef, .Het, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Shin, .Ayin, .Shin, .Ayin, .Yod]
  ]
theorem v5_99_pair : verseCount .Hebrew v5_99 = 28 ∧ verseTotal .Hebrew v5_99 = 2193 := ⟨rfl, rfl⟩

/-- Psalms 119:78 (Pym 33, 2153). -/
def v5_100 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Zayin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Resh],
    [.Ayin, .Vav, .Tav, .Vav, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Shin, .Yod, .Het],
    [.Bet, .Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal]
  ]
theorem v5_100_pair : verseCount .Hebrew v5_100 = 33 ∧ verseTotal .Hebrew v5_100 = 2153 := ⟨rfl, rfl⟩

/-- Psalms 119:79 (Pym 22, 1205). -/
def v5_101 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Yod],
    [.Yod, .Resh, .Alef, .Yod, .KafFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal]
  ]
theorem v5_101_pair : verseCount .Hebrew v5_101 = 22 ∧ verseTotal .Hebrew v5_101 = 1205 := ⟨rfl, rfl⟩

/-- Psalms 119:80 (Pym 25, 1227). -/
def v5_102 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Lamed, .Bet, .Yod],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Bet, .Het, .Qof, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Vav, .Shin]
  ]
theorem v5_102_pair : verseCount .Hebrew v5_102 = 25 ∧ verseTotal .Hebrew v5_102 = 1227 := ⟨rfl, rfl⟩

/-- Psalms 119:81 (Pym 25, 2835). -/
def v5_103 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .Tav, .He],
    [.Lamed, .Tav, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh, .KafFinal],
    [.Yod, .Het, .Lamed, .Tav, .Yod]
  ]
theorem v5_103_pair : verseCount .Hebrew v5_103 = 25 ∧ verseTotal .Hebrew v5_103 = 2835 := ⟨rfl, rfl⟩

/-- Psalms 119:82 (Pym 26, 2166). -/
def v5_104 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Tav, .Yod],
    [.Tav, .Nun, .Het, .Mem, .Nun, .Yod]
  ]
theorem v5_104_pair : verseCount .Hebrew v5_104 = 26 ∧ verseTotal .Hebrew v5_104 = 2166 := ⟨rfl, rfl⟩

/-- Psalms 119:83 (Pym 28, 1774). -/
def v5_105 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Nun, .Alef, .Dalet],
    [.Bet, .Qof, .Yod, .Tet, .Vav, .Resh],
    [.Het, .Qof, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Het, .Tav, .Yod]
  ]
theorem v5_105_pair : verseCount .Hebrew v5_105 = 28 ∧ verseTotal .Hebrew v5_105 = 1774 := ⟨rfl, rfl⟩

/-- Psalms 119:84 (Pym 26, 2171). -/
def v5_106 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .He],
    [.Yod, .Mem, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Mem, .Tav, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Resh, .Dalet, .Pe, .Yod],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v5_106_pair : verseCount .Hebrew v5_106 = 26 ∧ verseTotal .Hebrew v5_106 = 2171 := ⟨rfl, rfl⟩

/-- Psalms 119:85 (Pym 25, 2629). -/
def v5_107 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Vav],
    [.Lamed, .Yod],
    [.Zayin, .Dalet, .Yod, .MemFinal],
    [.Shin, .Yod, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Tav, .Vav, .Resh, .Tav, .KafFinal]
  ]
theorem v5_107_pair : verseCount .Hebrew v5_107 = 25 ∧ verseTotal .Hebrew v5_107 = 2629 := ⟨rfl, rfl⟩

/-- Psalms 119:86 (Pym 27, 2005). -/
def v5_108 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Mem, .Vav, .Nun, .He],
    [.Shin, .Qof, .Resh],
    [.Resh, .Dalet, .Pe, .Vav, .Nun, .Yod],
    [.Ayin, .Zayin, .Resh, .Nun, .Yod]
  ]
theorem v5_108_pair : verseCount .Hebrew v5_108 = 27 ∧ verseTotal .Hebrew v5_108 = 2005 := ⟨rfl, rfl⟩

/-- Psalms 119:87 (Pym 30, 1355). -/
def v5_109 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Kaf, .Lamed, .Vav, .Nun, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Tav, .Yod],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal]
  ]
theorem v5_109_pair : verseCount .Hebrew v5_109 = 30 ∧ verseTotal .Hebrew v5_109 = 1355 := ⟨rfl, rfl⟩

/-- Psalms 119:88 (Pym 22, 1332). -/
def v5_110 : VerseOf .Hebrew := [
    [.Kaf, .Het, .Samekh, .Dalet, .KafFinal],
    [.Het, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Mem, .Resh, .He],
    [.Ayin, .Dalet, .Vav, .Tav],
    [.Pe, .Yod, .KafFinal]
  ]
theorem v5_110_pair : verseCount .Hebrew v5_110 = 22 ∧ verseTotal .Hebrew v5_110 = 1332 := ⟨rfl, rfl⟩

/-- Psalms 119:89 (Pym 21, 962). -/
def v5_111 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Nun, .Tsadi, .Bet],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v5_111_pair : verseCount .Hebrew v5_111 = 21 ∧ verseTotal .Hebrew v5_111 = 962 := ⟨rfl, rfl⟩

/-- Psalms 119:90 (Pym 25, 2298). -/
def v5_112 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh],
    [.Alef, .Mem, .Vav, .Nun, .Tav, .KafFinal],
    [.Kaf, .Vav, .Nun, .Nun, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet]
  ]
theorem v5_112_pair : verseCount .Hebrew v5_112 = 25 ∧ verseTotal .Hebrew v5_112 = 2298 := ⟨rfl, rfl⟩

/-- Psalms 119:91 (Pym 25, 861). -/
def v5_113 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal]
  ]
theorem v5_113_pair : verseCount .Hebrew v5_113 = 25 ∧ verseTotal .Hebrew v5_113 = 861 := ⟨rfl, rfl⟩

/-- Psalms 119:92 (Pym 26, 2419). -/
def v5_114 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Shin, .Ayin, .Shin, .Ayin, .Yod],
    [.Alef, .Zayin],
    [.Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Bet, .Ayin, .Nun, .Yod, .Yod]
  ]
theorem v5_114_pair : verseCount .Hebrew v5_114 = 26 ∧ verseTotal .Hebrew v5_114 = 2419 := ⟨rfl, rfl⟩

/-- Psalms 119:93 (Pym 27, 1316). -/
def v5_115 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Kaf, .Het],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .MemFinal],
    [.Het, .Yod, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v5_115_pair : verseCount .Hebrew v5_115 = 27 ∧ verseTotal .Hebrew v5_115 = 1316 := ⟨rfl, rfl⟩

/-- Psalms 119:94 (Pym 25, 1726). -/
def v5_116 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal],
    [.Dalet, .Resh, .Shin, .Tav, .Yod]
  ]
theorem v5_116_pair : verseCount .Hebrew v5_116 = 25 ∧ verseTotal .Hebrew v5_116 = 1726 := ⟨rfl, rfl⟩

/-- Psalms 119:95 (Pym 27, 1882). -/
def v5_117 : VerseOf .Hebrew := [
    [.Lamed, .Yod],
    [.Qof, .Vav, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Alef, .Bet, .Dalet, .Nun, .Yod],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal],
    [.Alef, .Tav, .Bet, .Vav, .Nun, .NunFinal]
  ]
theorem v5_117_pair : verseCount .Hebrew v5_117 = 27 ∧ verseTotal .Hebrew v5_117 = 1882 := ⟨rfl, rfl⟩

/-- Psalms 119:96 (Pym 26, 2162). -/
def v5_118 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Lamed],
    [.Tav, .Kaf, .Lamed, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Qof, .TsadiFinal],
    [.Resh, .Het, .Bet, .He],
    [.Mem, .Tsadi, .Vav, .Tav, .KafFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v5_118_pair : verseCount .Hebrew v5_118 = 26 ∧ verseTotal .Hebrew v5_118 = 2162 := ⟨rfl, rfl⟩

/-- Psalms 119:97 (Pym 26, 2344). -/
def v5_119 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Yod, .Alef],
    [.Shin, .Yod, .Het, .Tav, .Yod]
  ]
theorem v5_119_pair : verseCount .Hebrew v5_119 = 26 ∧ verseTotal .Hebrew v5_119 = 2344 := ⟨rfl, rfl⟩

/-- Psalms 119:98 (Pym 28, 1409). -/
def v5_120 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Yod, .Bet, .Yod],
    [.Tav, .Het, .Kaf, .Mem, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Yod, .Alef],
    [.Lamed, .Yod]
  ]
theorem v5_120_pair : verseCount .Hebrew v5_120 = 28 ∧ verseTotal .Hebrew v5_120 = 1409 := ⟨rfl, rfl⟩

/-- Psalms 119:99 (Pym 28, 1882). -/
def v5_121 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Lamed, .Mem, .Dalet, .Yod],
    [.He, .Shin, .Kaf, .Lamed, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Shin, .Yod, .Het, .He],
    [.Lamed, .Yod]
  ]
theorem v5_121_pair : verseCount .Hebrew v5_121 = 28 ∧ verseTotal .Hebrew v5_121 = 1882 := ⟨rfl, rfl⟩

/-- Psalms 119:100 (Pym 25, 1756). -/
def v5_122 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav, .Bet, .Vav, .Nun, .NunFinal],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal],
    [.Nun, .Tsadi, .Resh, .Tav, .Yod]
  ]
theorem v5_122_pair : verseCount .Hebrew v5_122 = 25 ∧ verseTotal .Hebrew v5_122 = 1756 := ⟨rfl, rfl⟩

/-- Psalms 119:101 (Pym 29, 2230). -/
def v5_123 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Resh, .Het],
    [.Resh, .Ayin],
    [.Kaf, .Lamed, .Alef, .Tav, .Yod],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Mem, .Resh],
    [.Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v5_123_pair : verseCount .Hebrew v5_123 = 29 ∧ verseTotal .Hebrew v5_123 = 2230 := ⟨rfl, rfl⟩

/-- Psalms 119:102 (Pym 24, 2307). -/
def v5_124 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Vav, .Resh, .Tav, .Nun, .Yod]
  ]
theorem v5_124_pair : verseCount .Hebrew v5_124 = 24 ∧ verseTotal .Hebrew v5_124 = 2307 := ⟨rfl, rfl⟩

/-- Psalms 119:103 (Pym 23, 1456). -/
def v5_125 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Nun, .Mem, .Lamed, .Tsadi, .Vav],
    [.Lamed, .Het, .Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Mem, .Dalet, .Bet, .Shin],
    [.Lamed, .Pe, .Yod]
  ]
theorem v5_125_pair : verseCount .Hebrew v5_125 = 23 ∧ verseTotal .Hebrew v5_125 = 1456 := ⟨rfl, rfl⟩

/-- Psalms 119:104 (Pym 30, 2559). -/
def v5_126 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal],
    [.Alef, .Tav, .Bet, .Vav, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Het],
    [.Shin, .Qof, .Resh]
  ]
theorem v5_126_pair : verseCount .Hebrew v5_126 = 30 ∧ verseTotal .Hebrew v5_126 = 2559 := ⟨rfl, rfl⟩

/-- Psalms 119:105 (Pym 22, 1864). -/
def v5_127 : VerseOf .Hebrew := [
    [.Nun, .Resh],
    [.Lamed, .Resh, .Gimel, .Lamed, .Yod],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Vav, .Alef, .Vav, .Resh],
    [.Lamed, .Nun, .Tav, .Yod, .Bet, .Tav, .Yod]
  ]
theorem v5_127_pair : verseCount .Hebrew v5_127 = 22 ∧ verseTotal .Hebrew v5_127 = 1864 := ⟨rfl, rfl⟩

/-- Psalms 119:106 (Pym 25, 2217). -/
def v5_128 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Vav, .Alef, .Qof, .Yod, .Mem, .He],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tsadi, .Dalet, .Qof, .KafFinal]
  ]
theorem v5_128_pair : verseCount .Hebrew v5_128 = 25 ∧ verseTotal .Hebrew v5_128 = 2217 := ⟨rfl, rfl⟩

/-- Psalms 119:107 (Pym 24, 1059). -/
def v5_129 : VerseOf .Hebrew := [
    [.Nun, .Ayin, .Nun, .Yod, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Het, .Yod, .Nun, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v5_129_pair : verseCount .Hebrew v5_129 = 24 ∧ verseTotal .Hebrew v5_129 = 1059 := ⟨rfl, rfl⟩

/-- Psalms 119:108 (Pym 28, 1523). -/
def v5_130 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Bet, .Vav, .Tav],
    [.Pe, .Yod],
    [.Resh, .Tsadi, .He],
    [.Nun, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Lamed, .Mem, .Dalet, .Nun, .Yod]
  ]
theorem v5_130_pair : verseCount .Hebrew v5_130 = 28 ∧ verseTotal .Hebrew v5_130 = 1523 := ⟨rfl, rfl⟩

/-- Psalms 119:109 (Pym 25, 2807). -/
def v5_131 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Kaf, .Pe, .Yod],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Het, .Tav, .Yod]
  ]
theorem v5_131_pair : verseCount .Hebrew v5_131 = 25 ∧ verseTotal .Hebrew v5_131 = 2807 := ⟨rfl, rfl⟩

/-- Psalms 119:110 (Pym 28, 2441). -/
def v5_132 : VerseOf .Hebrew := [
    [.Nun, .Tav, .Nun, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Pe, .Het],
    [.Lamed, .Yod],
    [.Vav, .Mem, .Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Yod, .Tav, .Yod]
  ]
theorem v5_132_pair : verseCount .Hebrew v5_132 = 28 ∧ verseTotal .Hebrew v5_132 = 2441 := ⟨rfl, rfl⟩

/-- Psalms 119:111 (Pym 28, 1962). -/
def v5_133 : VerseOf .Hebrew := [
    [.Nun, .Het, .Lamed, .Tav, .Yod],
    [.Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Lamed, .Bet, .Yod],
    [.He, .Mem, .He]
  ]
theorem v5_133_pair : verseCount .Hebrew v5_133 = 28 ∧ verseTotal .Hebrew v5_133 = 1962 := ⟨rfl, rfl⟩

/-- Psalms 119:112 (Pym 25, 1813). -/
def v5_134 : VerseOf .Hebrew := [
    [.Nun, .Tet, .Yod, .Tav, .Yod],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Het, .Qof, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Qof, .Bet]
  ]
theorem v5_134_pair : verseCount .Hebrew v5_134 = 25 ∧ verseTotal .Hebrew v5_134 = 1813 := ⟨rfl, rfl⟩

/-- Psalms 119:113 (Pym 21, 2471). -/
def v5_135 : VerseOf .Hebrew := [
    [.Samekh, .Ayin, .Pe, .Yod, .MemFinal],
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Alef, .He, .Bet, .Tav, .Yod]
  ]
theorem v5_135_pair : verseCount .Hebrew v5_135 = 21 ∧ verseTotal .Hebrew v5_135 = 2471 := ⟨rfl, rfl⟩

/-- Psalms 119:114 (Pym 22, 1899). -/
def v5_136 : VerseOf .Hebrew := [
    [.Samekh, .Tav, .Resh, .Yod],
    [.Vav, .Mem, .Gimel, .Nun, .Yod],
    [.Alef, .Tav, .He],
    [.Lamed, .Dalet, .Bet, .Resh, .KafFinal],
    [.Yod, .Het, .Lamed, .Tav, .Yod]
  ]
theorem v5_136_pair : verseCount .Hebrew v5_136 = 22 ∧ verseTotal .Hebrew v5_136 = 1899 := ⟨rfl, rfl⟩

/-- Psalms 119:115 (Pym 26, 1656). -/
def v5_137 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Yod],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Resh, .He],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v5_137_pair : verseCount .Hebrew v5_137 = 26 ∧ verseTotal .Hebrew v5_137 = 1656 := ⟨rfl, rfl⟩

/-- Psalms 119:116 (Pym 30, 2252). -/
def v5_138 : VerseOf .Hebrew := [
    [.Samekh, .Mem, .Kaf, .Nun, .Yod],
    [.Kaf, .Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Vav, .Alef, .Het, .Yod, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Bet, .Yod, .Shin, .Nun, .Yod],
    [.Mem, .Shin, .Bet, .Resh, .Yod]
  ]
theorem v5_138_pair : verseCount .Hebrew v5_138 = 30 ∧ verseTotal .Hebrew v5_138 = 2252 := ⟨rfl, rfl⟩

/-- Psalms 119:117 (Pym 25, 1558). -/
def v5_139 : VerseOf .Hebrew := [
    [.Samekh, .Ayin, .Dalet, .Nun, .Yod],
    [.Vav, .Alef, .Vav, .Shin, .Ayin, .He],
    [.Vav, .Alef, .Shin, .Ayin, .He],
    [.Bet, .Het, .Qof, .Yod, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v5_139_pair : verseCount .Hebrew v5_139 = 25 ∧ verseTotal .Hebrew v5_139 = 1558 := ⟨rfl, rfl⟩

/-- Psalms 119:118 (Pym 27, 2807). -/
def v5_140 : VerseOf .Hebrew := [
    [.Samekh, .Lamed, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Vav, .Gimel, .Yod, .MemFinal],
    [.Mem, .Het, .Qof, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Resh],
    [.Tav, .Resh, .Mem, .Yod, .Tav, .MemFinal]
  ]
theorem v5_140_pair : verseCount .Hebrew v5_140 = 27 ∧ verseTotal .Hebrew v5_140 = 2807 := ⟨rfl, rfl⟩

/-- Psalms 119:119 (Pym 30, 2763). -/
def v5_141 : VerseOf .Hebrew := [
    [.Samekh, .Gimel, .Yod, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Shin, .Ayin, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal]
  ]
theorem v5_141_pair : verseCount .Hebrew v5_141 = 30 ∧ verseTotal .Hebrew v5_141 = 2763 := ⟨rfl, rfl⟩

/-- Psalms 119:120 (Pym 25, 2090). -/
def v5_142 : VerseOf .Hebrew := [
    [.Samekh, .Mem, .Resh],
    [.Mem, .Pe, .Het, .Dalet, .KafFinal],
    [.Bet, .Shin, .Resh, .Yod],
    [.Vav, .Mem, .Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Yod, .Resh, .Alef, .Tav, .Yod]
  ]
theorem v5_142_pair : verseCount .Hebrew v5_142 = 25 ∧ verseTotal .Hebrew v5_142 = 2090 := ⟨rfl, rfl⟩

/-- Psalms 119:121 (Pym 26, 2489). -/
def v5_143 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof],
    [.Bet, .Lamed],
    [.Tav, .Nun, .Yod, .Het, .Nun, .Yod],
    [.Lamed, .Ayin, .Shin, .Qof, .Yod]
  ]
theorem v5_143_pair : verseCount .Hebrew v5_143 = 26 ∧ verseTotal .Hebrew v5_143 = 2489 := ⟨rfl, rfl⟩

/-- Psalms 119:122 (Pym 23, 1047). -/
def v5_144 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Bet],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Shin, .Qof, .Nun, .Yod],
    [.Zayin, .Dalet, .Yod, .MemFinal]
  ]
theorem v5_144_pair : verseCount .Hebrew v5_144 = 23 ∧ verseTotal .Hebrew v5_144 = 1047 := ⟨rfl, rfl⟩

/-- Psalms 119:123 (Pym 24, 1923). -/
def v5_145 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed, .Vav],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Vav, .Lamed, .Alef, .Mem, .Resh, .Tav],
    [.Tsadi, .Dalet, .Qof, .KafFinal]
  ]
theorem v5_145_pair : verseCount .Hebrew v5_145 = 24 ∧ verseTotal .Hebrew v5_145 = 1923 := ⟨rfl, rfl⟩

/-- Psalms 119:124 (Pym 24, 971). -/
def v5_146 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Het, .Qof, .Yod, .KafFinal],
    [.Lamed, .Mem, .Dalet, .Nun, .Yod]
  ]
theorem v5_146_pair : verseCount .Hebrew v5_146 = 24 ∧ verseTotal .Hebrew v5_146 = 971 := ⟨rfl, rfl⟩

/-- Psalms 119:125 (Pym 23, 874). -/
def v5_147 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.He, .Bet, .Yod, .Nun, .Nun, .Yod],
    [.Vav, .Alef, .Dalet, .Ayin, .He],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal]
  ]
theorem v5_147_pair : verseCount .Hebrew v5_147 = 23 ∧ verseTotal .Hebrew v5_147 = 874 := ⟨rfl, rfl⟩

/-- Psalms 119:126 (Pym 21, 2649). -/
def v5_148 : VerseOf .Hebrew := [
    [.Ayin, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Pe, .Resh, .Vav],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal]
  ]
theorem v5_148_pair : verseCount .Hebrew v5_148 = 21 ∧ verseTotal .Hebrew v5_148 = 2649 := ⟨rfl, rfl⟩

/-- Psalms 119:127 (Pym 23, 1341). -/
def v5_149 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Mem, .Zayin, .He, .Bet],
    [.Vav, .Mem, .Pe, .Zayin]
  ]
theorem v5_149_pair : verseCount .Hebrew v5_149 = 23 ∧ verseTotal .Hebrew v5_149 = 1341 := ⟨rfl, rfl⟩

/-- Psalms 119:128 (Pym 31, 3010). -/
def v5_150 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Kaf, .Lamed],
    [.Pe, .Qof, .Vav, .Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Het],
    [.Shin, .Qof, .Resh],
    [.Shin, .Nun, .Alef, .Tav, .Yod]
  ]
theorem v5_150_pair : verseCount .Hebrew v5_150 = 31 ∧ verseTotal .Hebrew v5_150 = 3010 := ⟨rfl, rfl⟩

/-- Psalms 119:129 (Pym 24, 2417). -/
def v5_151 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Nun, .Tsadi, .Resh, .Tav, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v5_151_pair : verseCount .Hebrew v5_151 = 24 ∧ verseTotal .Hebrew v5_151 = 2417 := ⟨rfl, rfl⟩

/-- Psalms 119:130 (Pym 21, 1587). -/
def v5_152 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Yod, .Alef, .Yod, .Resh],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Pe, .Tav, .Yod, .Yod, .MemFinal]
  ]
theorem v5_152_pair : verseCount .Hebrew v5_152 = 21 ∧ verseTotal .Hebrew v5_152 = 1587 := ⟨rfl, rfl⟩

/-- Psalms 119:131 (Pym 27, 2292). -/
def v5_153 : VerseOf .Hebrew := [
    [.Pe, .Yod],
    [.Pe, .Ayin, .Resh, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Alef, .Pe, .He],
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Yod, .Alef, .Bet, .Tav, .Yod]
  ]
theorem v5_153_pair : verseCount .Hebrew v5_153 = 27 ∧ verseTotal .Hebrew v5_153 = 2292 := ⟨rfl, rfl⟩

/-- Psalms 119:132 (Pym 24, 1157). -/
def v5_154 : VerseOf .Hebrew := [
    [.Pe, .Nun, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Het, .Nun, .Nun, .Yod],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Alef, .He, .Bet, .Yod],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v5_154_pair : verseCount .Hebrew v5_154 = 24 ∧ verseTotal .Hebrew v5_154 = 1157 := ⟨rfl, rfl⟩

/-- Psalms 119:133 (Pym 27, 1833). -/
def v5_155 : VerseOf .Hebrew := [
    [.Pe, .Ayin, .Mem, .Yod],
    [.He, .Kaf, .NunFinal],
    [.Bet, .Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Tet],
    [.Bet, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v5_155_pair : verseCount .Hebrew v5_155 = 27 ∧ verseTotal .Hebrew v5_155 = 1833 := ⟨rfl, rfl⟩

/-- Psalms 119:134 (Pym 23, 1471). -/
def v5_156 : VerseOf .Hebrew := [
    [.Pe, .Dalet, .Nun, .Yod],
    [.Mem, .Ayin, .Shin, .Qof],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Shin, .Mem, .Resh, .He],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal]
  ]
theorem v5_156_pair : verseCount .Hebrew v5_156 = 23 ∧ verseTotal .Hebrew v5_156 = 1471 := ⟨rfl, rfl⟩

/-- Psalms 119:135 (Pym 24, 1143). -/
def v5_157 : VerseOf .Hebrew := [
    [.Pe, .Nun, .Yod, .KafFinal],
    [.He, .Alef, .Resh],
    [.Bet, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Lamed, .Mem, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Het, .Qof, .Yod, .KafFinal]
  ]
theorem v5_157_pair : verseCount .Hebrew v5_157 = 24 ∧ verseTotal .Hebrew v5_157 = 1143 := ⟨rfl, rfl⟩

/-- Psalms 119:136 (Pym 28, 2276). -/
def v5_158 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Gimel, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Vav],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal]
  ]
theorem v5_158_pair : verseCount .Hebrew v5_158 = 28 ∧ verseTotal .Hebrew v5_158 = 2276 := ⟨rfl, rfl⟩

/-- Psalms 119:137 (Pym 21, 1611). -/
def v5_159 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Resh],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal]
  ]
theorem v5_159_pair : verseCount .Hebrew v5_159 = 21 ∧ verseTotal .Hebrew v5_159 = 1611 := ⟨rfl, rfl⟩

/-- Psalms 119:138 (Pym 21, 1357). -/
def v5_160 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .Yod, .Tav],
    [.Tsadi, .Dalet, .Qof],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Vav, .Nun, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v5_160_pair : verseCount .Hebrew v5_160 = 21 ∧ verseTotal .Hebrew v5_160 = 1357 := ⟨rfl, rfl⟩

/-- Psalms 119:139 (Pym 25, 2451). -/
def v5_161 : VerseOf .Hebrew := [
    [.Tsadi, .Mem, .Tav, .Tav, .Nun, .Yod],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Shin, .Kaf, .Het, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Tsadi, .Resh, .Yod]
  ]
theorem v5_161_pair : verseCount .Hebrew v5_161 = 25 ∧ verseTotal .Hebrew v5_161 = 2451 := ⟨rfl, rfl⟩

/-- Psalms 119:140 (Pym 22, 1202). -/
def v5_162 : VerseOf .Hebrew := [
    [.Tsadi, .Resh, .Vav, .Pe, .He],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .He, .Bet, .He]
  ]
theorem v5_162_pair : verseCount .Hebrew v5_162 = 22 ∧ verseTotal .Hebrew v5_162 = 1202 := ⟨rfl, rfl⟩

/-- Psalms 119:141 (Pym 25, 1504). -/
def v5_163 : VerseOf .Hebrew := [
    [.Tsadi, .Ayin, .Yod, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Nun, .Bet, .Zayin, .He],
    [.Pe, .Qof, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Het, .Tav, .Yod]
  ]
theorem v5_163_pair : verseCount .Hebrew v5_163 = 25 ∧ verseTotal .Hebrew v5_163 = 1504 := ⟨rfl, rfl⟩

/-- Psalms 119:142 (Pym 22, 2457). -/
def v5_164 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Tsadi, .Dalet, .Qof],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Alef, .Mem, .Tav]
  ]
theorem v5_164_pair : verseCount .Hebrew v5_164 = 22 ∧ verseTotal .Hebrew v5_164 = 2457 := ⟨rfl, rfl⟩

/-- Psalms 119:143 (Pym 24, 2045). -/
def v5_165 : VerseOf .Hebrew := [
    [.Tsadi, .Resh],
    [.Vav, .Mem, .Tsadi, .Vav, .Qof],
    [.Mem, .Tsadi, .Alef, .Vav, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Shin, .Ayin, .Shin, .Ayin, .Yod]
  ]
theorem v5_165_pair : verseCount .Hebrew v5_165 = 24 ∧ verseTotal .Hebrew v5_165 = 2045 := ⟨rfl, rfl⟩

/-- Psalms 119:144 (Pym 25, 1037). -/
def v5_166 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof],
    [.Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Bet, .Yod, .Nun, .Nun, .Yod],
    [.Vav, .Alef, .Het, .Yod, .He]
  ]
theorem v5_166_pair : verseCount .Hebrew v5_166 = 25 ∧ verseTotal .Hebrew v5_166 = 1037 := ⟨rfl, rfl⟩

/-- Psalms 119:145 (Pym 26, 1435). -/
def v5_167 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Qof, .Yod, .KafFinal],
    [.Alef, .Tsadi, .Resh, .He]
  ]
theorem v5_167_pair : verseCount .Hebrew v5_167 = 26 ∧ verseTotal .Hebrew v5_167 = 1435 := ⟨rfl, rfl⟩

/-- Psalms 119:146 (Pym 24, 2238). -/
def v5_168 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Mem, .Resh, .He],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal]
  ]
theorem v5_168_pair : verseCount .Hebrew v5_168 = 24 ∧ verseTotal .Hebrew v5_168 = 2238 := ⟨rfl, rfl⟩

/-- Psalms 119:147 (Pym 26, 2098). -/
def v5_169 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Mem, .Tav, .Yod],
    [.Bet, .Nun, .Shin, .PeFinal],
    [.Vav, .Alef, .Shin, .Vav, .Ayin, .He],
    [.Lamed, .Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Yod, .Het, .Lamed, .Tav, .Yod]
  ]
theorem v5_169_pair : verseCount .Hebrew v5_169 = 26 ∧ verseTotal .Hebrew v5_169 = 2098 := ⟨rfl, rfl⟩

/-- Psalms 119:148 (Pym 24, 2248). -/
def v5_170 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Mem, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Shin, .Mem, .Resh, .Vav, .Tav],
    [.Lamed, .Shin, .Yod, .Het],
    [.Bet, .Alef, .Mem, .Resh, .Tav, .KafFinal]
  ]
theorem v5_170_pair : verseCount .Hebrew v5_170 = 24 ∧ verseTotal .Hebrew v5_170 = 2248 := ⟨rfl, rfl⟩

/-- Psalms 119:149 (Pym 27, 1246). -/
def v5_171 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed, .Yod],
    [.Shin, .Mem, .Ayin, .He],
    [.Kaf, .Het, .Samekh, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .KafFinal],
    [.Het, .Yod, .Nun, .Yod]
  ]
theorem v5_171_pair : verseCount .Hebrew v5_171 = 27 ∧ verseTotal .Hebrew v5_171 = 1246 := ⟨rfl, rfl⟩

/-- Psalms 119:150 (Pym 21, 2034). -/
def v5_172 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Vav],
    [.Resh, .Dalet, .Pe, .Yod],
    [.Zayin, .Mem, .He],
    [.Mem, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Resh, .Het, .Qof, .Vav]
  ]
theorem v5_172_pair : verseCount .Hebrew v5_172 = 21 ∧ verseTotal .Hebrew v5_172 = 2034 := ⟨rfl, rfl⟩

/-- Psalms 119:151 (Pym 23, 1803). -/
def v5_173 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Vav, .Bet],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Mem, .Tav]
  ]
theorem v5_173_pair : verseCount .Hebrew v5_173 = 23 ∧ verseTotal .Hebrew v5_173 = 1803 := ⟨rfl, rfl⟩

/-- Psalms 119:152 (Pym 26, 1902). -/
def v5_174 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Mem, .Ayin, .Dalet, .Tav, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Samekh, .Dalet, .Tav, .MemFinal]
  ]
theorem v5_174_pair : verseCount .Hebrew v5_174 = 26 ∧ verseTotal .Hebrew v5_174 = 1902 := ⟨rfl, rfl⟩

/-- Psalms 119:153 (Pym 27, 2365). -/
def v5_175 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Vav, .Het, .Lamed, .Tsadi, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Het, .Tav, .Yod]
  ]
theorem v5_175_pair : verseCount .Hebrew v5_175 = 27 ∧ verseTotal .Hebrew v5_175 = 2365 := ⟨rfl, rfl⟩

/-- Psalms 119:154 (Pym 24, 1308). -/
def v5_176 : VerseOf .Hebrew := [
    [.Resh, .Yod, .Bet, .He],
    [.Resh, .Yod, .Bet, .Yod],
    [.Vav, .Gimel, .Alef, .Lamed, .Nun, .Yod],
    [.Lamed, .Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Het, .Yod, .Nun, .Yod]
  ]
theorem v5_176_pair : verseCount .Hebrew v5_176 = 24 ∧ verseTotal .Hebrew v5_176 = 1308 := ⟨rfl, rfl⟩

/-- Psalms 119:155 (Pym 27, 2074). -/
def v5_177 : VerseOf .Hebrew := [
    [.Resh, .Het, .Vav, .Qof],
    [.Mem, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Shin, .Vav, .Ayin, .He],
    [.Kaf, .Yod],
    [.Het, .Qof, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .Shin, .Vav]
  ]
theorem v5_177_pair : verseCount .Hebrew v5_177 = 27 ∧ verseTotal .Hebrew v5_177 = 2074 := ⟨rfl, rfl⟩

/-- Psalms 119:156 (Pym 24, 1113). -/
def v5_178 : VerseOf .Hebrew := [
    [.Resh, .Het, .Mem, .Yod, .KafFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Het, .Yod, .Nun, .Yod]
  ]
theorem v5_178_pair : verseCount .Hebrew v5_178 = 24 ∧ verseTotal .Hebrew v5_178 = 1113 := ⟨rfl, rfl⟩

/-- Psalms 119:157 (Pym 26, 1912). -/
def v5_179 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Resh, .Dalet, .Pe, .Yod],
    [.Vav, .Tsadi, .Resh, .Yod],
    [.Mem, .Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Nun, .Tet, .Yod, .Tav, .Yod]
  ]
theorem v5_179_pair : verseCount .Hebrew v5_179 = 26 ∧ verseTotal .Hebrew v5_179 = 1912 := ⟨rfl, rfl⟩

/-- Psalms 119:158 (Pym 32, 2955). -/
def v5_180 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .Qof, .Vav, .Tet, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Vav]
  ]
theorem v5_180_pair : verseCount .Hebrew v5_180 = 32 ∧ verseTotal .Hebrew v5_180 = 2955 := ⟨rfl, rfl⟩

/-- Psalms 119:159 (Pym 29, 1090). -/
def v5_181 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Het, .Samekh, .Dalet, .KafFinal],
    [.Het, .Yod, .Nun, .Yod]
  ]
theorem v5_181_pair : verseCount .Hebrew v5_181 = 29 ∧ verseTotal .Hebrew v5_181 = 1090 := ⟨rfl, rfl⟩

/-- Psalms 119:160 (Pym 26, 2043). -/
def v5_182 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Alef, .Mem, .Tav],
    [.Vav, .Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Tet],
    [.Tsadi, .Dalet, .Qof, .KafFinal]
  ]
theorem v5_182_pair : verseCount .Hebrew v5_182 = 26 ∧ verseTotal .Hebrew v5_182 = 2043 := ⟨rfl, rfl⟩

/-- Psalms 119:161 (Pym 26, 1414). -/
def v5_183 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Resh, .Dalet, .Pe, .Vav, .Nun, .Yod],
    [.Het, .Nun, .MemFinal],
    [.Vav, .Mem, .Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Pe, .Het, .Dalet],
    [.Lamed, .Bet, .Yod]
  ]
theorem v5_183_pair : verseCount .Hebrew v5_183 = 26 ∧ verseTotal .Hebrew v5_183 = 1414 := ⟨rfl, rfl⟩

/-- Psalms 119:162 (Pym 23, 2161). -/
def v5_184 : VerseOf .Hebrew := [
    [.Shin, .Shin],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Kaf, .Mem, .Vav, .Tsadi, .Alef],
    [.Shin, .Lamed, .Lamed],
    [.Resh, .Bet]
  ]
theorem v5_184_pair : verseCount .Hebrew v5_184 = 23 ∧ verseTotal .Hebrew v5_184 = 2161 := ⟨rfl, rfl⟩

/-- Psalms 119:163 (Pym 24, 3289). -/
def v5_185 : VerseOf .Hebrew := [
    [.Shin, .Qof, .Resh],
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .Ayin, .Bet, .He],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Alef, .He, .Bet, .Tav, .Yod]
  ]
theorem v5_185_pair : verseCount .Hebrew v5_185 = 24 ∧ verseTotal .Hebrew v5_185 = 3289 := ⟨rfl, rfl⟩

/-- Psalms 119:164 (Pym 24, 1678). -/
def v5_186 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Lamed, .Lamed, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tsadi, .Dalet, .Qof, .KafFinal]
  ]
theorem v5_186_pair : verseCount .Hebrew v5_186 = 24 ∧ verseTotal .Hebrew v5_186 = 1678 := ⟨rfl, rfl⟩

/-- Psalms 119:165 (Pym 28, 2191). -/
def v5_187 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Resh, .Bet],
    [.Lamed, .Alef, .He, .Bet, .Yod],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Mem, .Vav],
    [.Mem, .Kaf, .Shin, .Vav, .Lamed]
  ]
theorem v5_187_pair : verseCount .Hebrew v5_187 = 28 ∧ verseTotal .Hebrew v5_187 = 2191 := ⟨rfl, rfl⟩

/-- Psalms 119:166 (Pym 28, 3136). -/
def v5_188 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Resh, .Tav, .Yod],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod]
  ]
theorem v5_188_pair : verseCount .Hebrew v5_188 = 28 ∧ verseTotal .Hebrew v5_188 = 3136 := ⟨rfl, rfl⟩

/-- Psalms 119:167 (Pym 21, 1588). -/
def v5_189 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Ayin, .Dalet, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .He, .Bet, .MemFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v5_189_pair : verseCount .Hebrew v5_189 = 21 ∧ verseTotal .Hebrew v5_189 = 1588 := ⟨rfl, rfl⟩

/-- Psalms 119:168 (Pym 29, 2071). -/
def v5_190 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh, .Tav, .Yod],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal],
    [.Vav, .Ayin, .Dalet, .Tav, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Nun, .Gimel, .Dalet, .KafFinal]
  ]
theorem v5_190_pair : verseCount .Hebrew v5_190 = 29 ∧ verseTotal .Hebrew v5_190 = 2071 := ⟨rfl, rfl⟩

/-- Psalms 119:169 (Pym 28, 1951). -/
def v5_191 : VerseOf .Hebrew := [
    [.Tav, .Qof, .Resh, .Bet],
    [.Resh, .Nun, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal],
    [.He, .Bet, .Yod, .Nun, .Nun, .Yod]
  ]
theorem v5_191_pair : verseCount .Hebrew v5_191 = 28 ∧ verseTotal .Hebrew v5_191 = 1951 := ⟨rfl, rfl⟩

/-- Psalms 119:170 (Pym 26, 2343). -/
def v5_192 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Vav, .Alef],
    [.Tav, .Het, .Nun, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod]
  ]
theorem v5_192_pair : verseCount .Hebrew v5_192 = 26 ∧ verseTotal .Hebrew v5_192 = 2343 := ⟨rfl, rfl⟩

/-- Psalms 119:171 (Pym 25, 2459). -/
def v5_193 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Ayin, .Nun, .He],
    [.Shin, .Pe, .Tav, .Yod],
    [.Tav, .He, .Lamed, .He],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .Mem, .Dalet, .Nun, .Yod],
    [.Het, .Qof, .Yod, .KafFinal]
  ]
theorem v5_193_pair : verseCount .Hebrew v5_193 = 25 ∧ verseTotal .Hebrew v5_193 = 2459 := ⟨rfl, rfl⟩

/-- Psalms 119:172 (Pym 26, 2417). -/
def v5_194 : VerseOf .Hebrew := [
    [.Tav, .Ayin, .NunFinal],
    [.Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Tsadi, .Dalet, .Qof]
  ]
theorem v5_194_pair : verseCount .Hebrew v5_194 = 26 ∧ verseTotal .Hebrew v5_194 = 2417 := ⟨rfl, rfl⟩

/-- Psalms 119:173 (Pym 25, 1686). -/
def v5_195 : VerseOf .Hebrew := [
    [.Tav, .He, .Yod],
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .Ayin, .Zayin, .Resh, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Vav, .Dalet, .Yod, .KafFinal],
    [.Bet, .Het, .Resh, .Tav, .Yod]
  ]
theorem v5_195_pair : verseCount .Hebrew v5_195 = 25 ∧ verseTotal .Hebrew v5_195 = 1686 := ⟨rfl, rfl⟩

/-- Psalms 119:174 (Pym 27, 3457). -/
def v5_196 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Bet, .Tav, .Yod],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Shin, .Ayin, .Shin, .Ayin, .Yod]
  ]
theorem v5_196_pair : verseCount .Hebrew v5_196 = 27 ∧ verseTotal .Hebrew v5_196 = 3457 := ⟨rfl, rfl⟩

/-- Psalms 119:175 (Pym 25, 2151). -/
def v5_197 : VerseOf .Hebrew := [
    [.Tav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Tav, .He, .Lamed, .Lamed, .KafFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .KafFinal],
    [.Yod, .Ayin, .Zayin, .Resh, .Nun, .Yod]
  ]
theorem v5_197_pair : verseCount .Hebrew v5_197 = 25 ∧ verseTotal .Hebrew v5_197 = 2151 := ⟨rfl, rfl⟩

/-- Psalms 119:176 (Pym 33, 3085). -/
def v5_198 : VerseOf .Hebrew := [
    [.Tav, .Ayin, .Yod, .Tav, .Yod],
    [.Kaf, .Shin, .He],
    [.Alef, .Bet, .Dalet],
    [.Bet, .Qof, .Shin],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Het, .Tav, .Yod]
  ]
theorem v5_198_pair : verseCount .Hebrew v5_198 = 33 ∧ verseTotal .Hebrew v5_198 = 3085 := ⟨rfl, rfl⟩

/-- Psalms 120:1 (Pym 33, 2762). -/
def v5_199 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Resh, .Tav, .He],
    [.Lamed, .Yod],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Yod, .Ayin, .Nun, .Nun, .Yod]
  ]
theorem v5_199_pair : verseCount .Hebrew v5_199 = 33 ∧ verseTotal .Hebrew v5_199 = 2762 := ⟨rfl, rfl⟩

/-- Psalms 120:2 (Pym 29, 2707). -/
def v5_200 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.He, .Tsadi, .Yod, .Lamed, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Shin, .Pe, .Tav],
    [.Shin, .Qof, .Resh],
    [.Mem, .Lamed, .Shin, .Vav, .NunFinal],
    [.Resh, .Mem, .Yod, .He]
  ]
theorem v5_200_pair : verseCount .Hebrew v5_200 = 29 ∧ verseTotal .Hebrew v5_200 = 2707 := ⟨rfl, rfl⟩

/-- Psalms 120:3 (Pym 24, 1457). -/
def v5_201 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .He],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Resh, .Mem, .Yod, .He]
  ]
theorem v5_201_pair : verseCount .Hebrew v5_201 = 24 ∧ verseTotal .Hebrew v5_201 = 1457 := ⟨rfl, rfl⟩

/-- Psalms 120:4 (Pym 24, 1626). -/
def v5_202 : VerseOf .Hebrew := [
    [.Het, .Tsadi, .Yod],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Shin, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Gimel, .Het, .Lamed, .Yod],
    [.Resh, .Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v5_202_pair : verseCount .Hebrew v5_202 = 24 ∧ verseTotal .Hebrew v5_202 = 1626 := ⟨rfl, rfl⟩

/-- Psalms 120:5 (Pym 29, 2305). -/
def v5_203 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod, .He],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Gimel, .Resh, .Tav, .Yod],
    [.Mem, .Shin, .KafFinal],
    [.Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Alef, .He, .Lamed, .Yod],
    [.Qof, .Dalet, .Resh]
  ]
theorem v5_203_pair : verseCount .Hebrew v5_203 = 29 ∧ verseTotal .Hebrew v5_203 = 2305 := ⟨rfl, rfl⟩

/-- Psalms 120:6 (Pym 23, 2295). -/
def v5_204 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Tav],
    [.Shin, .Kaf, .Nun, .He],
    [.Lamed, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Ayin, .MemFinal],
    [.Shin, .Vav, .Nun, .Alef],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v5_204_pair : verseCount .Hebrew v5_204 = 23 ∧ verseTotal .Hebrew v5_204 = 2295 := ⟨rfl, rfl⟩

/-- Psalms 120:7 (Pym 23, 883). -/
def v5_205 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Kaf, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.He, .Mem, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v5_205_pair : verseCount .Hebrew v5_205 = 23 ∧ verseTotal .Hebrew v5_205 = 883 := ⟨rfl, rfl⟩

/-- Psalms 121:1 (Pym 34, 2220). -/
def v5_206 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.Lamed, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Bet, .Alef],
    [.Ayin, .Zayin, .Resh, .Yod]
  ]
theorem v5_206_pair : verseCount .Hebrew v5_206 = 34 ∧ verseTotal .Hebrew v5_206 = 2220 := ⟨rfl, rfl⟩

/-- Psalms 121:2 (Pym 22, 1525). -/
def v5_207 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Resh, .Yod],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal]
  ]
theorem v5_207_pair : verseCount .Hebrew v5_207 = 22 ∧ verseTotal .Hebrew v5_207 = 1525 := ⟨rfl, rfl⟩

/-- Psalms 121:3 (Pym 23, 1526). -/
def v5_208 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Mem, .Vav, .Tet],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Nun, .Vav, .MemFinal],
    [.Shin, .Mem, .Resh, .KafFinal]
  ]
theorem v5_208_pair : verseCount .Hebrew v5_208 = 23 ∧ verseTotal .Hebrew v5_208 = 1526 := ⟨rfl, rfl⟩

/-- Psalms 121:4 (Pym 25, 1691). -/
def v5_209 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Yod, .Shin, .NunFinal],
    [.Shin, .Vav, .Mem, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v5_209_pair : verseCount .Hebrew v5_209 = 25 ∧ verseTotal .Hebrew v5_209 = 1691 := ⟨rfl, rfl⟩

/-- Psalms 121:5 (Pym 24, 996). -/
def v5_210 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal]
  ]
theorem v5_210_pair : verseCount .Hebrew v5_210 = 24 ∧ verseTotal .Hebrew v5_210 = 996 := ⟨rfl, rfl⟩

/-- Psalms 121:6 (Pym 23, 1128). -/
def v5_211 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Mem, .MemFinal],
    [.He, .Shin, .Mem, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Kaf, .He],
    [.Vav, .Yod, .Resh, .Het],
    [.Bet, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v5_211_pair : verseCount .Hebrew v5_211 = 23 ∧ verseTotal .Hebrew v5_211 = 1128 := ⟨rfl, rfl⟩

/-- Psalms 121:7 (Pym 24, 2357). -/
def v5_212 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Mem, .Resh, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.Resh, .Ayin],
    [.Yod, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v5_212_pair : verseCount .Hebrew v5_212 = 24 ∧ verseTotal .Hebrew v5_212 = 2357 := ⟨rfl, rfl⟩

/-- Psalms 121:8 (Pym 28, 1863). -/
def v5_213 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Mem, .Resh],
    [.Tsadi, .Alef, .Tav, .KafFinal],
    [.Vav, .Bet, .Vav, .Alef, .KafFinal],
    [.Mem, .Ayin, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v5_213_pair : verseCount .Hebrew v5_213 = 28 ∧ verseTotal .Hebrew v5_213 = 1863 := ⟨rfl, rfl⟩

/-- Psalms 122:1 (Pym 36, 2734). -/
def v5_214 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Shin, .Mem, .Het, .Tav, .Yod],
    [.Bet, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Lamed, .KafFinal]
  ]
theorem v5_214_pair : verseCount .Hebrew v5_214 = 36 ∧ verseTotal .Hebrew v5_214 = 2734 := ⟨rfl, rfl⟩

/-- Psalms 122:2 (Pym 26, 2028). -/
def v5_215 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Dalet, .Vav, .Tav],
    [.He, .Yod, .Vav],
    [.Resh, .Gimel, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v5_215_pair : verseCount .Hebrew v5_215 = 26 ∧ verseTotal .Hebrew v5_215 = 2028 := ⟨rfl, rfl⟩

/-- Psalms 122:3 (Pym 27, 1542). -/
def v5_216 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Bet, .Nun, .Vav, .Yod, .He],
    [.Kaf, .Ayin, .Yod, .Resh],
    [.Shin, .Het, .Bet, .Resh, .He],
    [.Lamed, .He],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v5_216_pair : verseCount .Hebrew v5_216 = 27 ∧ verseTotal .Hebrew v5_216 = 1542 := ⟨rfl, rfl⟩

/-- Psalms 122:4 (Pym 39, 3335). -/
def v5_217 : VerseOf .Hebrew := [
    [.Shin, .Shin, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Shin, .Bet, .Tet, .Yod, .MemFinal],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .He],
    [.Ayin, .Dalet, .Vav, .Tav],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Dalet, .Vav, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_217_pair : verseCount .Hebrew v5_217 = 39 ∧ verseTotal .Hebrew v5_217 = 3335 := ⟨rfl, rfl⟩

/-- Psalms 122:5 (Pym 32, 2592). -/
def v5_218 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .He],
    [.Yod, .Shin, .Bet, .Vav],
    [.Kaf, .Samekh, .Alef, .Vav, .Tav],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Kaf, .Samekh, .Alef, .Vav, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v5_218_pair : verseCount .Hebrew v5_218 = 32 ∧ verseTotal .Hebrew v5_218 = 2592 := ⟨rfl, rfl⟩

/-- Psalms 122:6 (Pym 24, 1693). -/
def v5_219 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Lamed, .Vav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Shin, .Lamed, .Yod, .Vav],
    [.Alef, .He, .Bet, .Yod, .KafFinal]
  ]
theorem v5_219_pair : verseCount .Hebrew v5_219 = 24 ∧ verseTotal .Hebrew v5_219 = 1693 := ⟨rfl, rfl⟩

/-- Psalms 122:7 (Pym 25, 1541). -/
def v5_220 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Het, .Yod, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Vav, .He],
    [.Bet, .Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v5_220_pair : verseCount .Hebrew v5_220 = 25 ∧ verseTotal .Hebrew v5_220 = 1541 := ⟨rfl, rfl⟩

/-- Psalms 122:8 (Pym 24, 1156). -/
def v5_221 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Vav, .Resh, .Ayin, .Yod],
    [.Alef, .Dalet, .Bet, .Resh, .He],
    [.Nun, .Alef],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .KafFinal]
  ]
theorem v5_221_pair : verseCount .Hebrew v5_221 = 24 ∧ verseTotal .Hebrew v5_221 = 1156 := ⟨rfl, rfl⟩

/-- Psalms 122:9 (Pym 27, 1205). -/
def v5_222 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Bet, .Qof, .Shin, .He],
    [.Tet, .Vav, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v5_222_pair : verseCount .Hebrew v5_222 = 27 ∧ verseTotal .Hebrew v5_222 = 1205 := ⟨rfl, rfl⟩

/-- Psalms 123:1 (Pym 34, 3143). -/
def v5_223 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.He, .Yod, .Shin, .Bet, .Yod],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v5_223_pair : verseCount .Hebrew v5_223 = 34 ∧ verseTotal .Hebrew v5_223 = 3143 := ⟨rfl, rfl⟩

/-- Psalms 123:2 (Pym 70, 2638). -/
def v5_224 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Kaf, .Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Dalet],
    [.Alef, .Dalet, .Vav, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Pe, .Het, .He],
    [.Alef, .Lamed],
    [.Yod, .Dalet],
    [.Gimel, .Bet, .Resh, .Tav, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .Yod, .Het, .Nun, .Nun, .Vav]
  ]
theorem v5_224_pair : verseCount .Hebrew v5_224 = 70 ∧ verseTotal .Hebrew v5_224 = 2638 := ⟨rfl, rfl⟩

/-- Psalms 123:3 (Pym 24, 929). -/
def v5_225 : VerseOf .Hebrew := [
    [.Het, .Nun, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Het, .Nun, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.Shin, .Bet, .Ayin, .Nun, .Vav],
    [.Bet, .Vav, .Zayin]
  ]
theorem v5_225_pair : verseCount .Hebrew v5_225 = 24 ∧ verseTotal .Hebrew v5_225 = 929 := ⟨rfl, rfl⟩

/-- Psalms 123:4 (Pym 37, 2234). -/
def v5_226 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Tav],
    [.Shin, .Bet, .Ayin, .He],
    [.Lamed, .He],
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.He, .Lamed, .Ayin, .Gimel],
    [.He, .Shin, .Alef, .Nun, .Nun, .Yod, .MemFinal],
    [.He, .Bet, .Vav, .Zayin],
    [.Lamed, .Gimel, .Alef, .Yod, .Vav, .Nun, .Yod, .MemFinal]
  ]
theorem v5_226_pair : verseCount .Hebrew v5_226 = 37 ∧ verseTotal .Hebrew v5_226 = 2234 := ⟨rfl, rfl⟩

/-- Psalms 124:1 (Pym 39, 2456). -/
def v5_227 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.Yod, .Alef, .Mem, .Resh],
    [.Nun, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v5_227_pair : verseCount .Hebrew v5_227 = 39 ∧ verseTotal .Hebrew v5_227 = 2456 := ⟨rfl, rfl⟩

/-- Psalms 124:2 (Pym 27, 867). -/
def v5_228 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Qof, .Vav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v5_228_pair : verseCount .Hebrew v5_228 = 27 ∧ verseTotal .Hebrew v5_228 = 867 := ⟨rfl, rfl⟩

/-- Psalms 124:3 (Pym 24, 1045). -/
def v5_229 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Yod],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Bet, .Lamed, .Ayin, .Vav, .Nun, .Vav],
    [.Bet, .Het, .Resh, .Vav, .Tav],
    [.Alef, .Pe, .MemFinal],
    [.Bet, .Nun, .Vav]
  ]
theorem v5_229_pair : verseCount .Hebrew v5_229 = 24 ∧ verseTotal .Hebrew v5_229 = 1045 := ⟨rfl, rfl⟩

/-- Psalms 124:4 (Pym 27, 1515). -/
def v5_230 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Yod],
    [.He, .Mem, .Yod, .MemFinal],
    [.Shin, .Tet, .Pe, .Vav, .Nun, .Vav],
    [.Nun, .Het, .Lamed, .He],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Nun, .Vav]
  ]
theorem v5_230_pair : verseCount .Hebrew v5_230 = 27 ∧ verseTotal .Hebrew v5_230 = 1515 := ⟨rfl, rfl⟩

/-- Psalms 124:5 (Pym 25, 1103). -/
def v5_231 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Yod],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Zayin, .Yod, .Dalet, .Vav, .Nun, .Yod, .MemFinal]
  ]
theorem v5_231_pair : verseCount .Hebrew v5_231 = 25 ∧ verseTotal .Hebrew v5_231 = 1103 := ⟨rfl, rfl⟩

/-- Psalms 124:6 (Pym 25, 1865). -/
def v5_232 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Nun, .Vav],
    [.Tet, .Resh, .PeFinal],
    [.Lamed, .Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v5_232_pair : verseCount .Hebrew v5_232 = 25 ∧ verseTotal .Hebrew v5_232 = 1865 := ⟨rfl, rfl⟩

/-- Psalms 124:7 (Pym 43, 2561). -/
def v5_233 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.Kaf, .Tsadi, .Pe, .Vav, .Resh],
    [.Nun, .Mem, .Lamed, .Tet, .He],
    [.Mem, .Pe, .Het],
    [.Yod, .Vav, .Qof, .Shin, .Yod, .MemFinal],
    [.He, .Pe, .Het],
    [.Nun, .Shin, .Bet, .Resh],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Mem, .Lamed, .Tet, .Nun, .Vav]
  ]
theorem v5_233_pair : verseCount .Hebrew v5_233 = 43 ∧ verseTotal .Hebrew v5_233 = 2561 := ⟨rfl, rfl⟩

/-- Psalms 124:8 (Pym 23, 1763). -/
def v5_234 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Resh, .Nun, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal]
  ]
theorem v5_234_pair : verseCount .Hebrew v5_234 = 23 ∧ verseTotal .Hebrew v5_234 = 1763 := ⟨rfl, rfl⟩

/-- Psalms 125:1 (Pym 41, 2128). -/
def v5_235 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Kaf, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Shin, .Bet]
  ]
theorem v5_235_pair : verseCount .Hebrew v5_235 = 41 ∧ verseTotal .Hebrew v5_235 = 2128 := ⟨rfl, rfl⟩

/-- Psalms 125:2 (Pym 40, 1943). -/
def v5_236 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.Mem, .Ayin, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v5_236_pair : verseCount .Hebrew v5_236 = 40 ∧ verseTotal .Hebrew v5_236 = 1943 := ⟨rfl, rfl⟩

/-- Psalms 125:3 (Pym 57, 3035). -/
def v5_237 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Vav, .Het],
    [.Shin, .Bet, .Tet],
    [.He, .Resh, .Shin, .Ayin],
    [.Ayin, .Lamed],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.He, .Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Lamed, .Het, .Vav],
    [.He, .Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Ayin, .Vav, .Lamed, .Tav, .He],
    [.Yod, .Dalet, .Yod, .He, .MemFinal]
  ]
theorem v5_237_pair : verseCount .Hebrew v5_237 = 57 ∧ verseTotal .Hebrew v5_237 = 3035 := ⟨rfl, rfl⟩

/-- Psalms 125:4 (Pym 29, 1240). -/
def v5_238 : VerseOf .Hebrew := [
    [.He, .Yod, .Tet, .Yod, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Lamed, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v5_238_pair : verseCount .Hebrew v5_238 = 29 ∧ verseTotal .Hebrew v5_238 = 1240 := ⟨rfl, rfl⟩

/-- Psalms 125:5 (Pym 45, 2698). -/
def v5_239 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Tet, .Yod, .MemFinal],
    [.Ayin, .Qof, .Lamed, .Qof, .Lamed, .Vav, .Tav, .MemFinal],
    [.Yod, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.He, .Alef, .Vav, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v5_239_pair : verseCount .Hebrew v5_239 = 45 ∧ verseTotal .Hebrew v5_239 = 2698 := ⟨rfl, rfl⟩

/-- Psalms 126:1 (Pym 38, 2895). -/
def v5_240 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Shin, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Shin, .Yod, .Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Kaf, .Het, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v5_240_pair : verseCount .Hebrew v5_240 = 38 ∧ verseTotal .Hebrew v5_240 = 2895 := ⟨rfl, rfl⟩

/-- Psalms 126:2 (Pym 55, 2708). -/
def v5_241 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Shin, .Het, .Vav, .Qof],
    [.Pe, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .Nun, .Vav],
    [.Resh, .Nun, .He],
    [.Alef, .Zayin],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He]
  ]
theorem v5_241_pair : verseCount .Hebrew v5_241 = 55 ∧ verseTotal .Hebrew v5_241 = 2708 := ⟨rfl, rfl⟩

/-- Psalms 126:3 (Pym 28, 1529). -/
def v5_242 : VerseOf .Hebrew := [
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Mem, .Nun, .Vav],
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Shin, .Mem, .Het, .Yod, .MemFinal]
  ]
theorem v5_242_pair : verseCount .Hebrew v5_242 = 28 ∧ verseTotal .Hebrew v5_242 = 1529 := ⟨rfl, rfl⟩

/-- Psalms 126:4 (Pym 27, 1822). -/
def v5_243 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav, .Nun, .Vav],
    [.Kaf, .Alef, .Pe, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Nun, .Gimel, .Bet]
  ]
theorem v5_243_pair : verseCount .Hebrew v5_243 = 27 ∧ verseTotal .Hebrew v5_243 = 1822 := ⟨rfl, rfl⟩

/-- Psalms 126:5 (Pym 20, 1116). -/
def v5_244 : VerseOf .Hebrew := [
    [.He, .Zayin, .Resh, .Ayin, .Yod, .MemFinal],
    [.Bet, .Dalet, .Mem, .Ayin, .He],
    [.Bet, .Resh, .Nun, .He],
    [.Yod, .Qof, .Tsadi, .Resh, .Vav]
  ]
theorem v5_244_pair : verseCount .Hebrew v5_244 = 20 ∧ verseTotal .Hebrew v5_244 = 1116 := ⟨rfl, rfl⟩

/-- Psalms 126:6 (Pym 40, 2264). -/
def v5_245 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .KafFinal],
    [.Yod, .Lamed, .KafFinal],
    [.Vav, .Bet, .Kaf, .He],
    [.Nun, .Shin, .Alef],
    [.Mem, .Shin, .KafFinal],
    [.He, .Zayin, .Resh, .Ayin],
    [.Bet, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Bet, .Resh, .Nun, .He],
    [.Nun, .Shin, .Alef],
    [.Alef, .Lamed, .Mem, .Tav, .Yod, .Vav]
  ]
theorem v5_245_pair : verseCount .Hebrew v5_245 = 40 ∧ verseTotal .Hebrew v5_245 = 2264 := ⟨rfl, rfl⟩

/-- Psalms 127:1 (Pym 68, 4763). -/
def v5_246 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Shin, .Vav, .Alef],
    [.Ayin, .Mem, .Lamed, .Vav],
    [.Bet, .Vav, .Nun, .Yod, .Vav],
    [.Bet, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Resh],
    [.Ayin, .Yod, .Resh],
    [.Shin, .Vav, .Alef],
    [.Shin, .Qof, .Dalet],
    [.Shin, .Vav, .Mem, .Resh]
  ]
theorem v5_246_pair : verseCount .Hebrew v5_246 = 68 ∧ verseTotal .Hebrew v5_246 = 4763 := ⟨rfl, rfl⟩

/-- Psalms 127:2 (Pym 50, 3225). -/
def v5_247 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Shin, .Kaf, .Yod, .Mem, .Yod],
    [.Qof, .Vav, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Shin, .Bet, .Tav],
    [.Alef, .Kaf, .Lamed, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.He, .Ayin, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Yod, .Dalet, .Yod, .Dalet, .Vav],
    [.Shin, .Nun, .Alef]
  ]
theorem v5_247_pair : verseCount .Hebrew v5_247 = 50 ∧ verseTotal .Hebrew v5_247 = 3225 := ⟨rfl, rfl⟩

/-- Psalms 127:3 (Pym 25, 1552). -/
def v5_248 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Het, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Kaf, .Resh],
    [.Pe, .Resh, .Yod],
    [.He, .Bet, .Tet, .NunFinal]
  ]
theorem v5_248_pair : verseCount .Hebrew v5_248 = 25 ∧ verseTotal .Hebrew v5_248 = 1552 := ⟨rfl, rfl⟩

/-- Psalms 127:4 (Pym 24, 908). -/
def v5_249 : VerseOf .Hebrew := [
    [.Kaf, .Het, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Nun, .Ayin, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v5_249_pair : verseCount .Hebrew v5_249 = 24 ∧ verseTotal .Hebrew v5_249 = 908 := ⟨rfl, rfl⟩

/-- Psalms 127:5 (Pym 49, 4209). -/
def v5_250 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Gimel, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Pe, .Tav, .Vav],
    [.Mem, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh]
  ]
theorem v5_250_pair : verseCount .Hebrew v5_250 = 49 ∧ verseTotal .Hebrew v5_250 = 4209 := ⟨rfl, rfl⟩

/-- Psalms 128:1 (Pym 32, 2161). -/
def v5_251 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.He, .He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav]
  ]
theorem v5_251_pair : verseCount .Hebrew v5_251 = 32 ∧ verseTotal .Hebrew v5_251 = 2161 := ⟨rfl, rfl⟩

/-- Psalms 128:2 (Pym 25, 1308). -/
def v5_252 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Yod, .Ayin],
    [.Kaf, .Pe, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh, .Yod, .KafFinal],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v5_252_pair : verseCount .Hebrew v5_252 = 25 ∧ verseTotal .Hebrew v5_252 = 1308 := ⟨rfl, rfl⟩

/-- Psalms 128:3 (Pym 46, 4064). -/
def v5_253 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Kaf, .Gimel, .Pe, .NunFinal],
    [.Pe, .Resh, .Yod, .He],
    [.Bet, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Kaf, .Shin, .Tav, .Lamed, .Yod],
    [.Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Shin, .Lamed, .Het, .Nun, .KafFinal]
  ]
theorem v5_253_pair : verseCount .Hebrew v5_253 = 46 ∧ verseTotal .Hebrew v5_253 = 4064 := ⟨rfl, rfl⟩

/-- Psalms 128:4 (Pym 21, 834). -/
def v5_254 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Gimel, .Bet, .Resh],
    [.Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_254_pair : verseCount .Hebrew v5_254 = 21 ∧ verseTotal .Hebrew v5_254 = 834 := ⟨rfl, rfl⟩

/-- Psalms 128:5 (Pym 37, 1449). -/
def v5_255 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Bet, .Tet, .Vav, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .KafFinal]
  ]
theorem v5_255_pair : verseCount .Hebrew v5_255 = 37 ∧ verseTotal .Hebrew v5_255 = 1449 := ⟨rfl, rfl⟩

/-- Psalms 128:6 (Pym 24, 1443). -/
def v5_256 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v5_256_pair : verseCount .Hebrew v5_256 = 24 ∧ verseTotal .Hebrew v5_256 = 1443 := ⟨rfl, rfl⟩

/-- Psalms 129:1 (Pym 35, 3438). -/
def v5_257 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Resh, .Bet, .Tav],
    [.Tsadi, .Resh, .Resh, .Vav, .Nun, .Yod],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.Nun, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v5_257_pair : verseCount .Hebrew v5_257 = 35 ∧ verseTotal .Hebrew v5_257 = 3438 := ⟨rfl, rfl⟩

/-- Psalms 129:2 (Pym 25, 1714). -/
def v5_258 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Tav],
    [.Tsadi, .Resh, .Resh, .Vav, .Nun, .Yod],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod],
    [.Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .Yod]
  ]
theorem v5_258_pair : verseCount .Hebrew v5_258 = 25 ∧ verseTotal .Hebrew v5_258 = 1714 := ⟨rfl, rfl⟩

/-- Psalms 129:3 (Pym 27, 2065). -/
def v5_259 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Yod],
    [.Het, .Resh, .Shin, .Vav],
    [.Het, .Resh, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Resh, .Yod, .Kaf, .Vav],
    [.Lamed, .Mem, .Ayin, .Nun, .Vav, .Tav, .MemFinal]
  ]
theorem v5_259_pair : verseCount .Hebrew v5_259 = 27 ∧ verseTotal .Hebrew v5_259 = 2065 := ⟨rfl, rfl⟩

/-- Psalms 129:4 (Pym 20, 1608). -/
def v5_260 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Qof, .Tsadi, .TsadiFinal],
    [.Ayin, .Bet, .Vav, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v5_260_pair : verseCount .Hebrew v5_260 = 20 ∧ verseTotal .Hebrew v5_260 = 1608 := ⟨rfl, rfl⟩

/-- Psalms 129:5 (Pym 23, 1185). -/
def v5_261 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Yod, .Samekh, .Gimel, .Vav],
    [.Alef, .Het, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Shin, .Nun, .Alef, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v5_261_pair : verseCount .Hebrew v5_261 = 23 ∧ verseTotal .Hebrew v5_261 = 1185 := ⟨rfl, rfl⟩

/-- Psalms 129:6 (Pym 24, 2337). -/
def v5_262 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Het, .Tsadi, .Yod, .Resh],
    [.Gimel, .Gimel, .Vav, .Tav],
    [.Shin, .Qof, .Dalet, .Mem, .Tav],
    [.Shin, .Lamed, .PeFinal],
    [.Yod, .Bet, .Shin]
  ]
theorem v5_262_pair : verseCount .Hebrew v5_262 = 24 ∧ verseTotal .Hebrew v5_262 = 2337 := ⟨rfl, rfl⟩

/-- Psalms 129:7 (Pym 22, 1414). -/
def v5_263 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Alef],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .Pe, .Vav],
    [.Qof, .Vav, .Tsadi, .Resh],
    [.Vav, .Het, .Tsadi, .Nun, .Vav],
    [.Mem, .Ayin, .Mem, .Resh]
  ]
theorem v5_263_pair : verseCount .Hebrew v5_263 = 22 ∧ verseTotal .Hebrew v5_263 = 1414 := ⟨rfl, rfl⟩

/-- Psalms 129:8 (Pym 42, 2467). -/
def v5_264 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Resh, .Kaf, .Nun, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_264_pair : verseCount .Hebrew v5_264 = 42 ∧ verseTotal .Hebrew v5_264 = 2467 := ⟨rfl, rfl⟩

/-- Psalms 130:1 (Pym 26, 2158). -/
def v5_265 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .Mem, .Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_265_pair : verseCount .Hebrew v5_265 = 26 ∧ verseTotal .Hebrew v5_265 = 2158 := ⟨rfl, rfl⟩

/-- Psalms 130:2 (Pym 39, 2694). -/
def v5_266 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .He],
    [.Bet, .Qof, .Vav, .Lamed, .Yod],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Qof, .Shin, .Bet, .Vav, .Tav],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod]
  ]
theorem v5_266_pair : verseCount .Hebrew v5_266 = 39 ∧ verseTotal .Hebrew v5_266 = 2694 := ⟨rfl, rfl⟩

/-- Psalms 130:3 (Pym 23, 1767). -/
def v5_267 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Vav, .Nun, .Vav, .Tav],
    [.Tav, .Shin, .Mem, .Resh],
    [.Yod, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Yod],
    [.Yod, .Ayin, .Mem, .Dalet]
  ]
theorem v5_267_pair : verseCount .Hebrew v5_267 = 23 ∧ verseTotal .Hebrew v5_267 = 1767 := ⟨rfl, rfl⟩

/-- Psalms 130:4 (Pym 19, 1075). -/
def v5_268 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Samekh, .Lamed, .Yod, .Het, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Vav, .Resh, .Alef]
  ]
theorem v5_268_pair : verseCount .Hebrew v5_268 = 19 ∧ verseTotal .Hebrew v5_268 = 1075 := ⟨rfl, rfl⟩

/-- Psalms 130:5 (Pym 29, 2210). -/
def v5_269 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Yod, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Tav, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Lamed, .Dalet, .Bet, .Resh, .Vav],
    [.He, .Vav, .Het, .Lamed, .Tav, .Yod]
  ]
theorem v5_269_pair : verseCount .Hebrew v5_269 = 29 ∧ verseTotal .Hebrew v5_269 = 2210 := ⟨rfl, rfl⟩

/-- Psalms 130:6 (Pym 28, 2419). -/
def v5_270 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Resh]
  ]
theorem v5_270_pair : verseCount .Hebrew v5_270 = 28 ∧ verseTotal .Hebrew v5_270 = 2419 := ⟨rfl, rfl⟩

/-- Psalms 130:7 (Pym 38, 1713). -/
def v5_271 : VerseOf .Hebrew := [
    [.Yod, .Het, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Het, .Samekh, .Dalet],
    [.Vav, .He, .Resh, .Bet, .He],
    [.Ayin, .Mem, .Vav],
    [.Pe, .Dalet, .Vav, .Tav]
  ]
theorem v5_271_pair : verseCount .Hebrew v5_271 = 38 ∧ verseTotal .Hebrew v5_271 = 1713 := ⟨rfl, rfl⟩

/-- Psalms 130:8 (Pym 24, 1691). -/
def v5_272 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Pe, .Dalet, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .Vav]
  ]
theorem v5_272_pair : verseCount .Hebrew v5_272 = 24 ∧ verseTotal .Hebrew v5_272 = 1691 := ⟨rfl, rfl⟩

/-- Psalms 131:1 (Pym 61, 3299). -/
def v5_273 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Gimel, .Bet, .He],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Mem, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Tav, .Yod],
    [.Bet, .Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Bet, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v5_273_pair : verseCount .Hebrew v5_273 = 61 ∧ verseTotal .Hebrew v5_273 = 3299 := ⟨rfl, rfl⟩

/-- Psalms 131:2 (Pym 41, 2637). -/
def v5_274 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Vav, .Yod, .Tav, .Yod],
    [.Vav, .Dalet, .Vav, .Mem, .Mem, .Tav, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Gimel, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Mem, .Vav],
    [.Kaf, .Gimel, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v5_274_pair : verseCount .Hebrew v5_274 = 41 ∧ verseTotal .Hebrew v5_274 = 2637 := ⟨rfl, rfl⟩

/-- Psalms 131:3 (Pym 25, 1387). -/
def v5_275 : VerseOf .Hebrew := [
    [.Yod, .Het, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v5_275_pair : verseCount .Hebrew v5_275 = 25 ∧ verseTotal .Hebrew v5_275 = 1387 := ⟨rfl, rfl⟩

/-- Psalms 132:1 (Pym 30, 2347). -/
def v5_276 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Nun, .Vav, .Tav, .Vav]
  ]
theorem v5_276_pair : verseCount .Hebrew v5_276 = 30 ∧ verseTotal .Hebrew v5_276 = 2347 := ⟨rfl, rfl⟩

/-- Psalms 132:2 (Pym 24, 1658). -/
def v5_277 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Nun, .Dalet, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .Resh],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v5_277_pair : verseCount .Hebrew v5_277 = 24 ∧ verseTotal .Hebrew v5_277 = 1658 := ⟨rfl, rfl⟩

/-- Psalms 132:3 (Pym 29, 1508). -/
def v5_278 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Bet, .Alef],
    [.Bet, .Alef, .He, .Lamed],
    [.Bet, .Yod, .Tav, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Resh, .Shin],
    [.Yod, .Tsadi, .Vav, .Ayin, .Yod]
  ]
theorem v5_278_pair : verseCount .Hebrew v5_278 = 29 ∧ verseTotal .Hebrew v5_278 = 1508 := ⟨rfl, rfl⟩

/-- Psalms 132:4 (Pym 24, 2253). -/
def v5_279 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Tav, .NunFinal],
    [.Shin, .Nun, .Tav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Ayin, .Pe, .Ayin, .Pe, .Yod],
    [.Tav, .Nun, .Vav, .Mem, .He]
  ]
theorem v5_279_pair : verseCount .Hebrew v5_279 = 24 ∧ verseTotal .Hebrew v5_279 = 2253 := ⟨rfl, rfl⟩

/-- Psalms 132:5 (Pym 30, 1689). -/
def v5_280 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav],
    [.Lamed, .Alef, .Bet, .Yod, .Resh],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v5_280_pair : verseCount .Hebrew v5_280 = 30 ∧ verseTotal .Hebrew v5_280 = 1689 := ⟨rfl, rfl⟩

/-- Psalms 132:6 (Pym 28, 2007). -/
def v5_281 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Shin, .Mem, .Ayin, .Nun, .Vav, .He],
    [.Bet, .Alef, .Pe, .Resh, .Tav, .He],
    [.Mem, .Tsadi, .Alef, .Nun, .Vav, .He],
    [.Bet, .Shin, .Dalet, .Yod],
    [.Yod, .Ayin, .Resh]
  ]
theorem v5_281_pair : verseCount .Hebrew v5_281 = 28 ∧ verseTotal .Hebrew v5_281 = 2007 := ⟨rfl, rfl⟩

/-- Psalms 132:7 (Pym 29, 2023). -/
def v5_282 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Vav, .Alef, .He],
    [.Lamed, .Mem, .Shin, .Kaf, .Nun, .Vav, .Tav, .Yod, .Vav],
    [.Nun, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .He, .Dalet, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v5_282_pair : verseCount .Hebrew v5_282 = 29 ∧ verseTotal .Hebrew v5_282 = 2023 := ⟨rfl, rfl⟩

/-- Psalms 132:8 (Pym 26, 1497). -/
def v5_283 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Nun, .Vav, .Het, .Tav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Resh, .Vav, .NunFinal],
    [.Ayin, .Zayin, .KafFinal]
  ]
theorem v5_283_pair : verseCount .Hebrew v5_283 = 26 ∧ verseTotal .Hebrew v5_283 = 1497 := ⟨rfl, rfl⟩

/-- Psalms 132:9 (Pym 25, 1081). -/
def v5_284 : VerseOf .Hebrew := [
    [.Kaf, .He, .Nun, .Yod, .KafFinal],
    [.Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Het, .Samekh, .Yod, .Dalet, .Yod, .KafFinal],
    [.Yod, .Resh, .Nun, .Nun, .Vav]
  ]
theorem v5_284_pair : verseCount .Hebrew v5_284 = 25 ∧ verseTotal .Hebrew v5_284 = 1081 := ⟨rfl, rfl⟩

/-- Psalms 132:10 (Pym 25, 1641). -/
def v5_285 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Bet],
    [.Pe, .Nun, .Yod],
    [.Mem, .Shin, .Yod, .Het, .KafFinal]
  ]
theorem v5_285_pair : verseCount .Hebrew v5_285 = 25 ∧ verseTotal .Hebrew v5_285 = 1641 := ⟨rfl, rfl⟩

/-- Psalms 132:11 (Pym 43, 2700). -/
def v5_286 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Mem, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Mem, .Mem, .Nun, .He],
    [.Mem, .Pe, .Resh, .Yod],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Alef, .Shin, .Yod, .Tav],
    [.Lamed, .Kaf, .Samekh, .Alef],
    [.Lamed, .KafFinal]
  ]
theorem v5_286_pair : verseCount .Hebrew v5_286 = 43 ∧ verseTotal .Hebrew v5_286 = 2700 := ⟨rfl, rfl⟩

/-- Psalms 132:12 (Pym 50, 2706). -/
def v5_287 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Vav, .Ayin, .Dalet, .Tav, .Yod],
    [.Zayin, .Vav],
    [.Alef, .Lamed, .Mem, .Dalet, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Ayin, .Dalet],
    [.Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Kaf, .Samekh, .Alef],
    [.Lamed, .KafFinal]
  ]
theorem v5_287_pair : verseCount .Hebrew v5_287 = 50 ∧ verseTotal .Hebrew v5_287 = 2706 := ⟨rfl, rfl⟩

/-- Psalms 132:13 (Pym 24, 850). -/
def v5_288 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Vav, .He],
    [.Lamed, .Mem, .Vav, .Shin, .Bet],
    [.Lamed, .Vav]
  ]
theorem v5_288_pair : verseCount .Hebrew v5_288 = 24 ∧ verseTotal .Hebrew v5_288 = 850 := ⟨rfl, rfl⟩

/-- Psalms 132:14 (Pym 26, 1920). -/
def v5_289 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Mem, .Nun, .Vav, .Het, .Tav, .Yod],
    [.Ayin, .Dalet, .Yod],
    [.Ayin, .Dalet],
    [.Pe, .He],
    [.Alef, .Shin, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Vav, .Tav, .Yod, .He]
  ]
theorem v5_289_pair : verseCount .Hebrew v5_289 = 26 ∧ verseTotal .Hebrew v5_289 = 1920 := ⟨rfl, rfl⟩

/-- Psalms 132:15 (Pym 26, 1099). -/
def v5_290 : VerseOf .Hebrew := [
    [.Tsadi, .Yod, .Dalet, .He],
    [.Bet, .Resh, .KafFinal],
    [.Alef, .Bet, .Resh, .KafFinal],
    [.Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .He],
    [.Alef, .Shin, .Bet, .Yod, .Ayin],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v5_290_pair : verseCount .Hebrew v5_290 = 26 ∧ verseTotal .Hebrew v5_290 = 1099 := ⟨rfl, rfl⟩

/-- Psalms 132:16 (Pym 29, 1538). -/
def v5_291 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .He, .Nun, .Yod, .He],
    [.Alef, .Lamed, .Bet, .Yod, .Shin],
    [.Yod, .Shin, .Ayin],
    [.Vav, .Het, .Samekh, .Yod, .Dalet, .Yod, .He],
    [.Resh, .Nun, .NunFinal],
    [.Yod, .Resh, .Nun, .Nun, .Vav]
  ]
theorem v5_291_pair : verseCount .Hebrew v5_291 = 29 ∧ verseTotal .Hebrew v5_291 = 1538 := ⟨rfl, rfl⟩

/-- Psalms 132:17 (Pym 27, 2231). -/
def v5_292 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Alef, .Tsadi, .Mem, .Yod, .Het],
    [.Qof, .Resh, .NunFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Ayin, .Resh, .Kaf, .Tav, .Yod],
    [.Nun, .Resh],
    [.Lamed, .Mem, .Shin, .Yod, .Het, .Yod]
  ]
theorem v5_292_pair : verseCount .Hebrew v5_292 = 27 ∧ verseTotal .Hebrew v5_292 = 2231 := ⟨rfl, rfl⟩

/-- Psalms 132:18 (Pym 27, 1665). -/
def v5_293 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Vav],
    [.Alef, .Lamed, .Bet, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Vav, .Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Tsadi, .Yod, .TsadiFinal],
    [.Nun, .Zayin, .Resh, .Vav]
  ]
theorem v5_293_pair : verseCount .Hebrew v5_293 = 27 ∧ verseTotal .Hebrew v5_293 = 1665 := ⟨rfl, rfl⟩

/-- Psalms 133:1 (Pym 40, 2274). -/
def v5_294 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.He, .Nun, .He],
    [.Mem, .He],
    [.Tet, .Vav, .Bet],
    [.Vav, .Mem, .He],
    [.Nun, .Ayin, .Yod, .MemFinal],
    [.Shin, .Bet, .Tav],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Yod, .Het, .Dalet]
  ]
theorem v5_294_pair : verseCount .Hebrew v5_294 = 40 ∧ verseTotal .Hebrew v5_294 = 2274 := ⟨rfl, rfl⟩

/-- Psalms 133:2 (Pym 44, 3097). -/
def v5_295 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Mem, .NunFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Ayin, .Lamed],
    [.He, .Resh, .Alef, .Shin],
    [.Yod, .Resh, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Zayin, .Qof, .NunFinal],
    [.Zayin, .Qof, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Shin, .Yod, .Resh, .Dalet],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Mem, .Dalet, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v5_295_pair : verseCount .Hebrew v5_295 = 44 ∧ verseTotal .Hebrew v5_295 = 3097 := ⟨rfl, rfl⟩

/-- Psalms 133:3 (Pym 51, 2971). -/
def v5_296 : VerseOf .Hebrew := [
    [.Kaf, .Tet, .Lamed],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Shin, .Yod, .Resh, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Resh, .Resh, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v5_296_pair : verseCount .Hebrew v5_296 = 51 ∧ verseTotal .Hebrew v5_296 = 2971 := ⟨rfl, rfl⟩

/-- Psalms 134:1 (Pym 52, 3025). -/
def v5_297 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Nun, .He],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Lamed, .Yod, .Lamed, .Vav, .Tav]
  ]
theorem v5_297_pair : verseCount .Hebrew v5_297 = 52 ∧ verseTotal .Hebrew v5_297 = 3025 := ⟨rfl, rfl⟩

/-- Psalms 134:2 (Pym 21, 1446). -/
def v5_298 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Yod, .Dalet, .Kaf, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_298_pair : verseCount .Hebrew v5_298 = 21 ∧ verseTotal .Hebrew v5_298 = 1446 := ⟨rfl, rfl⟩

/-- Psalms 134:3 (Pym 25, 1536). -/
def v5_299 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal]
  ]
theorem v5_299_pair : verseCount .Hebrew v5_299 = 25 ∧ verseTotal .Hebrew v5_299 = 1536 := ⟨rfl, rfl⟩

/-- Psalms 135:1 (Pym 30, 1107). -/
def v5_300 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_300_pair : verseCount .Hebrew v5_300 = 30 ∧ verseTotal .Hebrew v5_300 = 1107 := ⟨rfl, rfl⟩

/-- Psalms 135:2 (Pym 29, 2124). -/
def v5_301 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v5_301_pair : verseCount .Hebrew v5_301 = 29 ∧ verseTotal .Hebrew v5_301 = 2124 := ⟨rfl, rfl⟩

/-- Psalms 135:3 (Pym 29, 988). -/
def v5_302 : VerseOf .Hebrew := [
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Shin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Yod, .MemFinal]
  ]
theorem v5_302_pair : verseCount .Hebrew v5_302 = 29 ∧ verseTotal .Hebrew v5_302 = 988 := ⟨rfl, rfl⟩

/-- Psalms 135:4 (Pym 24, 1543). -/
def v5_303 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Het, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Samekh, .Gimel, .Lamed, .Tav, .Vav]
  ]
theorem v5_303_pair : verseCount .Hebrew v5_303 = 24 ∧ verseTotal .Hebrew v5_303 = 1543 := ⟨rfl, rfl⟩

/-- Psalms 135:5 (Pym 35, 987). -/
def v5_304 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v5_304_pair : verseCount .Hebrew v5_304 = 35 ∧ verseTotal .Hebrew v5_304 = 987 := ⟨rfl, rfl⟩

/-- Psalms 135:6 (Pym 39, 2836). -/
def v5_305 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Tav, .He, .Vav, .Mem, .Vav, .Tav]
  ]
theorem v5_305_pair : verseCount .Hebrew v5_305 = 39 ∧ verseTotal .Hebrew v5_305 = 2836 := ⟨rfl, rfl⟩

/-- Psalms 135:7 (Pym 45, 3193). -/
def v5_306 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Lamed, .He],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Resh, .Qof, .Yod, .MemFinal],
    [.Lamed, .Mem, .Tet, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Vav, .Tsadi, .Alef],
    [.Resh, .Vav, .Het],
    [.Mem, .Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v5_306_pair : verseCount .Hebrew v5_306 = 45 ∧ verseTotal .Hebrew v5_306 = 3193 := ⟨rfl, rfl⟩

/-- Psalms 135:8 (Pym 24, 1159). -/
def v5_307 : VerseOf .Hebrew := [
    [.Shin, .He, .Kaf, .He],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .He, .Mem, .He]
  ]
theorem v5_307_pair : verseCount .Hebrew v5_307 = 24 ∧ verseTotal .Hebrew v5_307 = 1159 := ⟨rfl, rfl⟩

/-- Psalms 135:9 (Pym 38, 3066). -/
def v5_308 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav, .Vav, .Tav],
    [.Vav, .Mem, .Pe, .Tav, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v5_308_pair : verseCount .Hebrew v5_308 = 38 ∧ verseTotal .Hebrew v5_308 = 3066 := ⟨rfl, rfl⟩

/-- Psalms 135:10 (Pym 27, 1251). -/
def v5_309 : VerseOf .Hebrew := [
    [.Shin, .He, .Kaf, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Gimel],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v5_309_pair : verseCount .Hebrew v5_309 = 27 ∧ verseTotal .Hebrew v5_309 = 1251 := ⟨rfl, rfl⟩

/-- Psalms 135:11 (Pym 40, 1884). -/
def v5_310 : VerseOf .Hebrew := [
    [.Lamed, .Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Lamed, .Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v5_310_pair : verseCount .Hebrew v5_310 = 40 ∧ verseTotal .Hebrew v5_310 = 1884 := ⟨rfl, rfl⟩

/-- Psalms 135:12 (Pym 25, 1710). -/
def v5_311 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Nun, .Het, .Lamed, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v5_311_pair : verseCount .Hebrew v5_311 = 25 ∧ verseTotal .Hebrew v5_311 = 1710 := ⟨rfl, rfl⟩

/-- Psalms 135:13 (Pym 26, 1279). -/
def v5_312 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh, .KafFinal],
    [.Lamed, .Dalet, .Resh],
    [.Vav, .Dalet, .Resh]
  ]
theorem v5_312_pair : verseCount .Hebrew v5_312 = 26 ∧ verseTotal .Hebrew v5_312 = 1279 := ⟨rfl, rfl⟩

/-- Psalms 135:14 (Pym 26, 952). -/
def v5_313 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Yod, .Tav, .Nun, .Het, .MemFinal]
  ]
theorem v5_313_pair : verseCount .Hebrew v5_313 = 26 ∧ verseTotal .Hebrew v5_313 = 952 := ⟨rfl, rfl⟩

/-- Psalms 135:15 (Pym 26, 900). -/
def v5_314 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .Bet, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v5_314_pair : verseCount .Hebrew v5_314 = 26 ∧ verseTotal .Hebrew v5_314 = 900 := ⟨rfl, rfl⟩

/-- Psalms 135:16 (Pym 28, 928). -/
def v5_315 : VerseOf .Hebrew := [
    [.Pe, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav]
  ]
theorem v5_315_pair : verseCount .Hebrew v5_315 = 28 ∧ verseTotal .Hebrew v5_315 = 928 := ⟨rfl, rfl⟩

/-- Psalms 135:17 (Pym 32, 1107). -/
def v5_316 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Alef, .PeFinal],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .Shin],
    [.Resh, .Vav, .Het],
    [.Bet, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v5_316_pair : verseCount .Hebrew v5_316 = 32 ∧ verseTotal .Hebrew v5_316 = 1107 := ⟨rfl, rfl⟩

/-- Psalms 135:18 (Pym 25, 1184). -/
def v5_317 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Vav, .He, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tet, .Het],
    [.Bet, .He, .MemFinal]
  ]
theorem v5_317_pair : verseCount .Hebrew v5_317 = 25 ∧ verseTotal .Hebrew v5_317 = 1184 := ⟨rfl, rfl⟩

/-- Psalms 135:19 (Pym 35, 2931). -/
def v5_318 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_318_pair : verseCount .Hebrew v5_318 = 35 ∧ verseTotal .Hebrew v5_318 = 2931 := ⟨rfl, rfl⟩

/-- Psalms 135:20 (Pym 35, 2020). -/
def v5_319 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.He, .Lamed, .Vav, .Yod],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Resh, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_319_pair : verseCount .Hebrew v5_319 = 35 ∧ verseTotal .Hebrew v5_319 = 2020 := ⟨rfl, rfl⟩

/-- Psalms 135:21 (Pym 28, 1492). -/
def v5_320 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Shin, .Kaf, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Lamed, .Lamed, .Vav],
    [.Yod, .He]
  ]
theorem v5_320_pair : verseCount .Hebrew v5_320 = 28 ∧ verseTotal .Hebrew v5_320 = 1492 := ⟨rfl, rfl⟩

/-- Psalms 136:1 (Pym 25, 408). -/
def v5_321 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_321_pair : verseCount .Hebrew v5_321 = 25 ∧ verseTotal .Hebrew v5_321 = 408 := ⟨rfl, rfl⟩

/-- Psalms 136:2 (Pym 26, 472). -/
def v5_322 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_322_pair : verseCount .Hebrew v5_322 = 26 ∧ verseTotal .Hebrew v5_322 = 472 := ⟨rfl, rfl⟩

/-- Psalms 136:3 (Pym 25, 504). -/
def v5_323 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_323_pair : verseCount .Hebrew v5_323 = 25 ∧ verseTotal .Hebrew v5_323 = 504 := ⟨rfl, rfl⟩

/-- Psalms 136:4 (Pym 30, 1741). -/
def v5_324 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Shin, .He],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_324_pair : verseCount .Hebrew v5_324 = 30 ∧ verseTotal .Hebrew v5_324 = 1741 := ⟨rfl, rfl⟩

/-- Psalms 136:5 (Pym 26, 1549). -/
def v5_325 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Shin, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Tav, .Bet, .Vav, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_325_pair : verseCount .Hebrew v5_325 = 26 ∧ verseTotal .Hebrew v5_325 = 1549 := ⟨rfl, rfl⟩

/-- Psalms 136:6 (Pym 25, 1175). -/
def v5_326 : VerseOf .Hebrew := [
    [.Lamed, .Resh, .Qof, .Ayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_326_pair : verseCount .Hebrew v5_326 = 25 ∧ verseTotal .Hebrew v5_326 = 1175 := ⟨rfl, rfl⟩

/-- Psalms 136:7 (Pym 25, 1033). -/
def v5_327 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Resh, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_327_pair : verseCount .Hebrew v5_327 = 25 ∧ verseTotal .Hebrew v5_327 = 1033 := ⟨rfl, rfl⟩

/-- Psalms 136:8 (Pym 27, 2228). -/
def v5_328 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Lamed, .Mem, .Mem, .Shin, .Lamed, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_328_pair : verseCount .Hebrew v5_328 = 27 ∧ verseTotal .Hebrew v5_328 = 2228 := ⟨rfl, rfl⟩

/-- Psalms 136:9 (Pym 36, 1935). -/
def v5_329 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Het],
    [.Vav, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Mem, .Shin, .Lamed, .Vav, .Tav],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_329_pair : verseCount .Hebrew v5_329 = 36 ∧ verseTotal .Hebrew v5_329 = 1935 := ⟨rfl, rfl⟩

/-- Psalms 136:10 (Pym 28, 1044). -/
def v5_330 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Kaf, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Bet, .Kaf, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_330_pair : verseCount .Hebrew v5_330 = 28 ∧ verseTotal .Hebrew v5_330 = 1044 := ⟨rfl, rfl⟩

/-- Psalms 136:11 (Pym 26, 1444). -/
def v5_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Tav, .Vav, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_331_pair : verseCount .Hebrew v5_331 = 26 ∧ verseTotal .Hebrew v5_331 = 1444 := ⟨rfl, rfl⟩

/-- Psalms 136:12 (Pym 29, 791). -/
def v5_332 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_332_pair : verseCount .Hebrew v5_332 = 29 ∧ verseTotal .Hebrew v5_332 = 791 := ⟨rfl, rfl⟩

/-- Psalms 136:13 (Pym 26, 1010). -/
def v5_333 : VerseOf .Hebrew := [
    [.Lamed, .Gimel, .Zayin, .Resh],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Lamed, .Gimel, .Zayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_333_pair : verseCount .Hebrew v5_333 = 26 ∧ verseTotal .Hebrew v5_333 = 1010 := ⟨rfl, rfl⟩

/-- Psalms 136:14 (Pym 27, 1552). -/
def v5_334 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tav, .Vav, .Kaf, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_334_pair : verseCount .Hebrew v5_334 = 27 ∧ verseTotal .Hebrew v5_334 = 1552 := ⟨rfl, rfl⟩

/-- Psalms 136:15 (Pym 30, 1223). -/
def v5_335 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Ayin, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Het, .Yod, .Lamed, .Vav],
    [.Bet, .Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_335_pair : verseCount .Hebrew v5_335 = 30 ∧ verseTotal .Hebrew v5_335 = 1223 := ⟨rfl, rfl⟩

/-- Psalms 136:16 (Pym 25, 784). -/
def v5_336 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Vav, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Mem, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_336_pair : verseCount .Hebrew v5_336 = 25 ∧ verseTotal .Hebrew v5_336 = 784 := ⟨rfl, rfl⟩

/-- Psalms 136:17 (Pym 25, 606). -/
def v5_337 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Kaf, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_337_pair : verseCount .Hebrew v5_337 = 25 ∧ verseTotal .Hebrew v5_337 = 606 := ⟨rfl, rfl⟩

/-- Psalms 136:18 (Pym 27, 913). -/
def v5_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Dalet, .Yod, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_338_pair : verseCount .Hebrew v5_338 = 27 ∧ verseTotal .Hebrew v5_338 = 913 := ⟨rfl, rfl⟩

/-- Psalms 136:19 (Pym 25, 794). -/
def v5_339 : VerseOf .Hebrew := [
    [.Lamed, .Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_339_pair : verseCount .Hebrew v5_339 = 25 ∧ verseTotal .Hebrew v5_339 = 794 := ⟨rfl, rfl⟩

/-- Psalms 136:20 (Pym 23, 846). -/
def v5_340 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_340_pair : verseCount .Hebrew v5_340 = 23 ∧ verseTotal .Hebrew v5_340 = 846 := ⟨rfl, rfl⟩

/-- Psalms 136:21 (Pym 24, 1244). -/
def v5_341 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_341_pair : verseCount .Hebrew v5_341 = 24 ∧ verseTotal .Hebrew v5_341 = 1244 := ⟨rfl, rfl⟩

/-- Psalms 136:22 (Pym 25, 1030). -/
def v5_342 : VerseOf .Hebrew := [
    [.Nun, .Het, .Lamed, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_342_pair : verseCount .Hebrew v5_342 = 25 ∧ verseTotal .Hebrew v5_342 = 1030 := ⟨rfl, rfl⟩

/-- Psalms 136:23 (Pym 24, 1365). -/
def v5_343 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Shin, .Pe, .Lamed, .Nun, .Vav],
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_343_pair : verseCount .Hebrew v5_343 = 24 ∧ verseTotal .Hebrew v5_343 = 1365 := ⟨rfl, rfl⟩

/-- Psalms 136:24 (Pym 24, 1132). -/
def v5_344 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Resh, .Qof, .Nun, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_344_pair : verseCount .Hebrew v5_344 = 24 ∧ verseTotal .Hebrew v5_344 = 1132 := ⟨rfl, rfl⟩

/-- Psalms 136:25 (Pym 23, 1444). -/
def v5_345 : VerseOf .Hebrew := [
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_345_pair : verseCount .Hebrew v5_345 = 23 ∧ verseTotal .Hebrew v5_345 = 1444 := ⟨rfl, rfl⟩

/-- Psalms 136:26 (Pym 23, 761). -/
def v5_346 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Alef, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v5_346_pair : verseCount .Hebrew v5_346 = 23 ∧ verseTotal .Hebrew v5_346 = 761 := ⟨rfl, rfl⟩

/-- Psalms 137:1 (Pym 36, 2476). -/
def v5_347 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Shin, .MemFinal],
    [.Yod, .Shin, .Bet, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Kaf, .Yod, .Nun, .Vav],
    [.Bet, .Zayin, .Kaf, .Resh, .Nun, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v5_347_pair : verseCount .Hebrew v5_347 = 36 ∧ verseTotal .Hebrew v5_347 = 2476 := ⟨rfl, rfl⟩

/-- Psalms 137:2 (Pym 25, 2093). -/
def v5_348 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Tav, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Nun, .Resh, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v5_348_pair : verseCount .Hebrew v5_348 = 25 ∧ verseTotal .Hebrew v5_348 = 2093 := ⟨rfl, rfl⟩

/-- Psalms 137:3 (Pym 50, 4062). -/
def v5_349 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Shin, .Alef, .Lamed, .Vav, .Nun, .Vav],
    [.Shin, .Vav, .Bet, .Yod, .Nun, .Vav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Yod, .Resh],
    [.Vav, .Tav, .Vav, .Lamed, .Lamed, .Yod, .Nun, .Vav],
    [.Shin, .Mem, .Het, .He],
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Shin, .Yod, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v5_349_pair : verseCount .Hebrew v5_349 = 50 ∧ verseTotal .Hebrew v5_349 = 4062 := ⟨rfl, rfl⟩

/-- Psalms 137:4 (Pym 25, 2343). -/
def v5_350 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Nun, .Shin, .Yod, .Resh],
    [.Alef, .Tav],
    [.Shin, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Nun, .Kaf, .Resh]
  ]
theorem v5_350_pair : verseCount .Hebrew v5_350 = 25 ∧ verseTotal .Hebrew v5_350 = 2343 := ⟨rfl, rfl⟩

/-- Psalms 137:5 (Pym 22, 1824). -/
def v5_351 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Shin, .Kaf, .Het, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .Shin, .Kaf, .Het],
    [.Yod, .Mem, .Yod, .Nun, .Yod]
  ]
theorem v5_351_pair : verseCount .Hebrew v5_351 = 22 ∧ verseTotal .Hebrew v5_351 = 1824 := ⟨rfl, rfl⟩

/-- Psalms 137:6 (Pym 49, 3824). -/
def v5_352 : VerseOf .Hebrew := [
    [.Tav, .Dalet, .Bet, .Qof],
    [.Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Lamed, .Het, .Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Zayin, .Kaf, .Resh, .Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Shin, .Mem, .Het, .Tav, .Yod]
  ]
theorem v5_352_pair : verseCount .Hebrew v5_352 = 49 ∧ verseTotal .Hebrew v5_352 = 3824 := ⟨rfl, rfl⟩

/-- Psalms 137:7 (Pym 47, 2453). -/
def v5_353 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Ayin, .Resh, .Vav],
    [.Ayin, .Resh, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Samekh, .Vav, .Dalet],
    [.Bet, .He]
  ]
theorem v5_353_pair : verseCount .Hebrew v5_353 = 47 ∧ verseTotal .Hebrew v5_353 = 2453 := ⟨rfl, rfl⟩

/-- Psalms 137:8 (Pym 37, 3360). -/
def v5_354 : VerseOf .Hebrew := [
    [.Bet, .Tav],
    [.Bet, .Bet, .Lamed],
    [.He, .Shin, .Dalet, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh, .Yod],
    [.Shin, .Yod, .Shin, .Lamed, .MemFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Gimel, .Mem, .Vav, .Lamed, .KafFinal],
    [.Shin, .Gimel, .Mem, .Lamed, .Tav],
    [.Lamed, .Nun, .Vav]
  ]
theorem v5_354_pair : verseCount .Hebrew v5_354 = 37 ∧ verseTotal .Hebrew v5_354 = 3360 := ⟨rfl, rfl⟩

/-- Psalms 137:9 (Pym 26, 1820). -/
def v5_355 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Shin, .Yod, .Alef, .Het, .Zayin],
    [.Vav, .Nun, .Pe, .TsadiFinal],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Samekh, .Lamed, .Ayin]
  ]
theorem v5_355_pair : verseCount .Hebrew v5_355 = 26 ∧ verseTotal .Hebrew v5_355 = 1820 := ⟨rfl, rfl⟩

/-- Psalms 138:1 (Pym 27, 580). -/
def v5_356 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Nun, .Gimel, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Zayin, .Mem, .Resh, .KafFinal]
  ]
theorem v5_356_pair : verseCount .Hebrew v5_356 = 27 ∧ verseTotal .Hebrew v5_356 = 580 := ⟨rfl, rfl⟩

/-- Psalms 138:2 (Pym 58, 4425). -/
def v5_357 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Tav, .Het, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Yod, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Vav, .Alef, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Lamed],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Gimel, .Dalet, .Lamed, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal]
  ]
theorem v5_357_pair : verseCount .Hebrew v5_357 = 58 ∧ verseTotal .Hebrew v5_357 = 4425 := ⟨rfl, rfl⟩

/-- Psalms 138:3 (Pym 28, 2541). -/
def v5_358 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Tav, .Ayin, .Nun, .Nun, .Yod],
    [.Tav, .Resh, .He, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Pe, .Shin, .Yod],
    [.Ayin, .Zayin]
  ]
theorem v5_358_pair : verseCount .Hebrew v5_358 = 28 ∧ verseTotal .Hebrew v5_358 = 2541 := ⟨rfl, rfl⟩

/-- Psalms 138:4 (Pym 31, 1320). -/
def v5_359 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Dalet, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod, .KafFinal]
  ]
theorem v5_359_pair : verseCount .Hebrew v5_359 = 31 ∧ verseTotal .Hebrew v5_359 = 1320 := ⟨rfl, rfl⟩

/-- Psalms 138:5 (Pym 29, 925). -/
def v5_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Resh, .Vav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v5_360_pair : verseCount .Hebrew v5_360 = 29 ∧ verseTotal .Hebrew v5_360 = 925 := ⟨rfl, rfl⟩

/-- Psalms 138:6 (Pym 29, 1426). -/
def v5_361 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Pe, .Lamed],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Gimel, .Bet, .He],
    [.Mem, .Mem, .Resh, .Het, .Qof],
    [.Yod, .Yod, .Dalet, .Ayin]
  ]
theorem v5_361_pair : verseCount .Hebrew v5_361 = 29 ∧ verseTotal .Hebrew v5_361 = 1426 := ⟨rfl, rfl⟩

/-- Psalms 138:7 (Pym 45, 3127). -/
def v5_362 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Lamed, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.Tsadi, .Resh, .He],
    [.Tav, .Het, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .PeFinal],
    [.Alef, .Yod, .Bet, .Yod],
    [.Tav, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Tav, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal]
  ]
theorem v5_362_pair : verseCount .Hebrew v5_362 = 45 ∧ verseTotal .Hebrew v5_362 = 3127 := ⟨rfl, rfl⟩

/-- Psalms 138:8 (Pym 38, 1834). -/
def v5_363 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Gimel, .Mem, .Resh],
    [.Bet, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Resh, .PeFinal]
  ]
theorem v5_363_pair : verseCount .Hebrew v5_363 = 38 ∧ verseTotal .Hebrew v5_363 = 1834 := ⟨rfl, rfl⟩

/-- Psalms 139:1 (Pym 28, 1829). -/
def v5_364 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Het, .Qof, .Resh, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .Dalet, .Ayin]
  ]
theorem v5_364_pair : verseCount .Hebrew v5_364 = 28 ∧ verseTotal .Hebrew v5_364 = 1829 := ⟨rfl, rfl⟩

/-- Psalms 139:2 (Pym 29, 2885). -/
def v5_365 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Shin, .Bet, .Tav, .Yod],
    [.Vav, .Qof, .Vav, .Mem, .Yod],
    [.Bet, .Nun, .Tav, .He],
    [.Lamed, .Resh, .Ayin, .Yod],
    [.Mem, .Resh, .Het, .Vav, .Qof]
  ]
theorem v5_365_pair : verseCount .Hebrew v5_365 = 29 ∧ verseTotal .Hebrew v5_365 = 2885 := ⟨rfl, rfl⟩

/-- Psalms 139:3 (Pym 26, 1954). -/
def v5_366 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Het, .Yod],
    [.Vav, .Resh, .Bet, .Ayin, .Yod],
    [.Zayin, .Resh, .Yod, .Tav],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.He, .Samekh, .Kaf, .Nun, .Tav, .He]
  ]
theorem v5_366_pair : verseCount .Hebrew v5_366 = 26 ∧ verseTotal .Hebrew v5_366 = 1954 := ⟨rfl, rfl⟩

/-- Psalms 139:4 (Pym 27, 1184). -/
def v5_367 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Lamed, .He],
    [.Bet, .Lamed, .Shin, .Vav, .Nun, .Yod],
    [.He, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Lamed, .He]
  ]
theorem v5_367_pair : verseCount .Hebrew v5_367 = 27 ∧ verseTotal .Hebrew v5_367 = 1184 := ⟨rfl, rfl⟩

/-- Psalms 139:5 (Pym 24, 2456). -/
def v5_368 : VerseOf .Hebrew := [
    [.Alef, .Het, .Vav, .Resh],
    [.Vav, .Qof, .Dalet, .MemFinal],
    [.Tsadi, .Resh, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .Shin, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Kaf, .Pe, .Kaf, .He]
  ]
theorem v5_368_pair : verseCount .Hebrew v5_368 = 24 ∧ verseTotal .Hebrew v5_368 = 2456 := ⟨rfl, rfl⟩

/-- Psalms 139:6 (Pym 25, 1223). -/
def v5_369 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Alef, .Yod, .He],
    [.Dalet, .Ayin, .Tav],
    [.Mem, .Mem, .Nun, .Yod],
    [.Nun, .Shin, .Gimel, .Bet, .He],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .He]
  ]
theorem v5_369_pair : verseCount .Hebrew v5_369 = 25 ∧ verseTotal .Hebrew v5_369 = 1223 := ⟨rfl, rfl⟩

/-- Psalms 139:7 (Pym 24, 854). -/
def v5_370 : VerseOf .Hebrew := [
    [.Alef, .Nun, .He],
    [.Alef, .Lamed, .KafFinal],
    [.Mem, .Resh, .Vav, .Het, .KafFinal],
    [.Vav, .Alef, .Nun, .He],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Bet, .Resh, .Het]
  ]
theorem v5_370_pair : verseCount .Hebrew v5_370 = 24 ∧ verseTotal .Hebrew v5_370 = 854 := ⟨rfl, rfl⟩

/-- Psalms 139:8 (Pym 27, 1932). -/
def v5_371 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Samekh, .Qof],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Tsadi, .Yod, .Ayin, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Nun, .KafFinal]
  ]
theorem v5_371_pair : verseCount .Hebrew v5_371 = 27 ∧ verseTotal .Hebrew v5_371 = 1932 := ⟨rfl, rfl⟩

/-- Psalms 139:9 (Pym 23, 2017). -/
def v5_372 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Alef],
    [.Kaf, .Nun, .Pe, .Yod],
    [.Shin, .Het, .Resh],
    [.Alef, .Shin, .Kaf, .Nun, .He],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.Yod, .MemFinal]
  ]
theorem v5_372_pair : verseCount .Hebrew v5_372 = 23 ∧ verseTotal .Hebrew v5_372 = 2017 := ⟨rfl, rfl⟩

/-- Psalms 139:10 (Pym 24, 1547). -/
def v5_373 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Shin, .MemFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Tav, .Nun, .Het, .Nun, .Yod],
    [.Vav, .Tav, .Alef, .Het, .Zayin, .Nun, .Yod],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal]
  ]
theorem v5_373_pair : verseCount .Hebrew v5_373 = 24 ∧ verseTotal .Hebrew v5_373 = 1547 := ⟨rfl, rfl⟩

/-- Psalms 139:11 (Pym 28, 1476). -/
def v5_374 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .KafFinal],
    [.Het, .Shin, .KafFinal],
    [.Yod, .Shin, .Vav, .Pe, .Nun, .Yod],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Vav, .Resh],
    [.Bet, .Ayin, .Dalet, .Nun, .Yod]
  ]
theorem v5_374_pair : verseCount .Hebrew v5_374 = 28 ∧ verseTotal .Hebrew v5_374 = 1476 := ⟨rfl, rfl⟩

/-- Psalms 139:12 (Pym 39, 1823). -/
def v5_375 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Het, .Shin, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Shin, .Yod, .KafFinal],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Yod, .Alef, .Yod, .Resh],
    [.Kaf, .Het, .Shin, .Yod, .Kaf, .He],
    [.Kaf, .Alef, .Vav, .Resh, .He]
  ]
theorem v5_375_pair : verseCount .Hebrew v5_375 = 39 ∧ verseTotal .Hebrew v5_375 = 1823 := ⟨rfl, rfl⟩

/-- Psalms 139:13 (Pym 26, 2120). -/
def v5_376 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Qof, .Nun, .Yod, .Tav],
    [.Kaf, .Lamed, .Yod, .Tav, .Yod],
    [.Tav, .Samekh, .Kaf, .Nun, .Yod],
    [.Bet, .Bet, .Tet, .NunFinal],
    [.Alef, .Mem, .Yod]
  ]
theorem v5_376_pair : verseCount .Hebrew v5_376 = 26 ∧ verseTotal .Hebrew v5_376 = 2120 := ⟨rfl, rfl⟩

/-- Psalms 139:14 (Pym 43, 3030). -/
def v5_377 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Vav, .Resh, .Alef, .Vav, .Tav],
    [.Nun, .Pe, .Lamed, .Yod, .Tav, .Yod],
    [.Nun, .Pe, .Lamed, .Alef, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Vav, .Nun, .Pe, .Shin, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v5_377_pair : verseCount .Hebrew v5_377 = 43 ∧ verseTotal .Hebrew v5_377 = 3030 := ⟨rfl, rfl⟩

/-- Psalms 139:15 (Pym 40, 4643). -/
def v5_378 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Het, .Dalet],
    [.Ayin, .Tsadi, .Mem, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Resh, .Qof, .Mem, .Tav, .Yod],
    [.Bet, .Tav, .Het, .Tav, .Yod, .Vav, .Tav],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v5_378_pair : verseCount .Hebrew v5_378 = 40 ∧ verseTotal .Hebrew v5_378 = 4643 := ⟨rfl, rfl⟩

/-- Psalms 139:16 (Pym 44, 1947). -/
def v5_379 : VerseOf .Hebrew := [
    [.Gimel, .Lamed, .Mem, .Yod],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Samekh, .Pe, .Resh, .KafFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Kaf, .Tav, .Bet, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Dalet],
    [.Bet, .He, .MemFinal]
  ]
theorem v5_379_pair : verseCount .Hebrew v5_379 = 44 ∧ verseTotal .Hebrew v5_379 = 1947 := ⟨rfl, rfl⟩

/-- Psalms 139:17 (Pym 27, 1545). -/
def v5_380 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Yod],
    [.Mem, .He],
    [.Yod, .Qof, .Resh, .Vav],
    [.Resh, .Ayin, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Mem, .He],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v5_380_pair : verseCount .Hebrew v5_380 = 27 ∧ verseTotal .Hebrew v5_380 = 1545 := ⟨rfl, rfl⟩

/-- Psalms 139:18 (Pym 28, 1574). -/
def v5_381 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Pe, .Resh, .MemFinal],
    [.Mem, .Het, .Vav, .Lamed],
    [.Yod, .Resh, .Bet, .Vav, .NunFinal],
    [.He, .Qof, .Yod, .Tsadi, .Tav, .Yod],
    [.Vav, .Ayin, .Vav, .Dalet, .Yod],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v5_381_pair : verseCount .Hebrew v5_381 = 28 ∧ verseTotal .Hebrew v5_381 = 1574 := ⟨rfl, rfl⟩

/-- Psalms 139:19 (Pym 29, 2025). -/
def v5_382 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Qof, .Tet, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Samekh, .Vav, .Resh, .Vav],
    [.Mem, .Nun, .Yod]
  ]
theorem v5_382_pair : verseCount .Hebrew v5_382 = 29 ∧ verseTotal .Hebrew v5_382 = 2025 := ⟨rfl, rfl⟩

/-- Psalms 139:20 (Pym 24, 1882). -/
def v5_383 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh, .KafFinal],
    [.Lamed, .Mem, .Zayin, .Mem, .He],
    [.Nun, .Shin, .Alef],
    [.Lamed, .Shin, .Vav, .Alef],
    [.Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v5_383_pair : verseCount .Hebrew v5_383 = 24 ∧ verseTotal .Hebrew v5_383 = 1882 := ⟨rfl, rfl⟩

/-- Psalms 139:21 (Pym 33, 1990). -/
def v5_384 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Mem, .Shin, .Nun, .Alef, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Nun, .Alef],
    [.Vav, .Bet, .Tav, .Qof, .Vav, .Mem, .Mem, .Yod, .KafFinal],
    [.Alef, .Tav, .Qof, .Vav, .Tet, .Tet]
  ]
theorem v5_384_pair : verseCount .Hebrew v5_384 = 33 ∧ verseTotal .Hebrew v5_384 = 1990 := ⟨rfl, rfl⟩

/-- Psalms 139:22 (Pym 27, 2177). -/
def v5_385 : VerseOf .Hebrew := [
    [.Tav, .Kaf, .Lamed, .Yod, .Tav],
    [.Shin, .Nun, .Alef, .He],
    [.Shin, .Nun, .Alef, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Vav, .Yod, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Yod]
  ]
theorem v5_385_pair : verseCount .Hebrew v5_385 = 27 ∧ verseTotal .Hebrew v5_385 = 2177 := ⟨rfl, rfl⟩

/-- Psalms 139:23 (Pym 27, 1383). -/
def v5_386 : VerseOf .Hebrew := [
    [.Het, .Qof, .Resh, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Vav, .Dalet, .Ayin],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Bet, .Het, .Nun, .Nun, .Yod],
    [.Vav, .Dalet, .Ayin],
    [.Shin, .Resh, .Ayin, .Pe, .Yod]
  ]
theorem v5_386_pair : verseCount .Hebrew v5_386 = 27 ∧ verseTotal .Hebrew v5_386 = 1383 := ⟨rfl, rfl⟩

/-- Psalms 139:24 (Pym 27, 1147). -/
def v5_387 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Ayin, .Tsadi, .Bet],
    [.Bet, .Yod],
    [.Vav, .Nun, .Het, .Nun, .Yod],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v5_387_pair : verseCount .Hebrew v5_387 = 27 ∧ verseTotal .Hebrew v5_387 = 1147 := ⟨rfl, rfl⟩

/-- Psalms 140:1 (Pym 14, 555). -/
def v5_388 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Tsadi, .Het],
    [.Mem, .Zayin, .Mem, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v5_388_pair : verseCount .Hebrew v5_388 = 14 ∧ verseTotal .Hebrew v5_388 = 555 := ⟨rfl, rfl⟩

/-- Psalms 140:2 (Pym 30, 1878). -/
def v5_389 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Tsadi, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Resh, .Ayin],
    [.Mem, .Alef, .Yod, .Shin],
    [.Het, .Mem, .Samekh, .Yod, .MemFinal],
    [.Tav, .Nun, .Tsadi, .Resh, .Nun, .Yod]
  ]
theorem v5_389_pair : verseCount .Hebrew v5_389 = 30 ∧ verseTotal .Hebrew v5_389 = 1878 := ⟨rfl, rfl⟩

/-- Psalms 140:3 (Pym 30, 2382). -/
def v5_390 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Bet, .Vav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Bet, .Lamed, .Bet],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Gimel, .Vav, .Resh, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav]
  ]
theorem v5_390_pair : verseCount .Hebrew v5_390 = 30 ∧ verseTotal .Hebrew v5_390 = 2382 := ⟨rfl, rfl⟩

/-- Psalms 140:4 (Pym 35, 3841). -/
def v5_391 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Nun, .Vav],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Nun, .Het, .Shin],
    [.Het, .Mem, .Tav],
    [.Ayin, .Kaf, .Shin, .Vav, .Bet],
    [.Tav, .Het, .Tav],
    [.Shin, .Pe, .Tav, .Yod, .Mem, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v5_391_pair : verseCount .Hebrew v5_391 = 35 ∧ verseTotal .Hebrew v5_391 = 3841 := ⟨rfl, rfl⟩

/-- Psalms 140:5 (Pym 47, 4034). -/
def v5_392 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Alef, .Yod, .Shin],
    [.Het, .Mem, .Samekh, .Yod, .MemFinal],
    [.Tav, .Nun, .Tsadi, .Resh, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Bet, .Vav],
    [.Lamed, .Dalet, .Het, .Vav, .Tav],
    [.Pe, .Ayin, .Mem, .Yod]
  ]
theorem v5_392_pair : verseCount .Hebrew v5_392 = 47 ∧ verseTotal .Hebrew v5_392 = 4034 := ⟨rfl, rfl⟩

/-- Psalms 140:6 (Pym 45, 3387). -/
def v5_393 : VerseOf .Hebrew := [
    [.Tet, .Mem, .Nun, .Vav],
    [.Gimel, .Alef, .Yod, .MemFinal],
    [.Pe, .Het],
    [.Lamed, .Yod],
    [.Vav, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Pe, .Resh, .Shin, .Vav],
    [.Resh, .Shin, .Tav],
    [.Lamed, .Yod, .Dalet],
    [.Mem, .Ayin, .Gimel, .Lamed],
    [.Mem, .Qof, .Shin, .Yod, .MemFinal],
    [.Shin, .Tav, .Vav],
    [.Lamed, .Yod],
    [.Samekh, .Lamed, .He]
  ]
theorem v5_393_pair : verseCount .Hebrew v5_393 = 45 ∧ verseTotal .Hebrew v5_393 = 3387 := ⟨rfl, rfl⟩

/-- Psalms 140:7 (Pym 35, 1918). -/
def v5_394 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Alef, .Zayin, .Yod, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Lamed],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod]
  ]
theorem v5_394_pair : verseCount .Hebrew v5_394 = 35 ∧ verseTotal .Hebrew v5_394 = 1918 := ⟨rfl, rfl⟩

/-- Psalms 140:8 (Pym 32, 2498). -/
def v5_395 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Ayin, .Zayin],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Samekh, .Kaf, .Tav, .He],
    [.Lamed, .Resh, .Alef, .Shin, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Nun, .Shin, .Qof]
  ]
theorem v5_395_pair : verseCount .Hebrew v5_395 = 32 ∧ verseTotal .Hebrew v5_395 = 2498 := ⟨rfl, rfl⟩

/-- Psalms 140:9 (Pym 34, 2605). -/
def v5_396 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Vav, .Yod, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Zayin, .Mem, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Qof],
    [.Yod, .Resh, .Vav, .Mem, .Vav],
    [.Samekh, .Lamed, .He]
  ]
theorem v5_396_pair : verseCount .Hebrew v5_396 = 34 ∧ verseTotal .Hebrew v5_396 = 2605 := ⟨rfl, rfl⟩

/-- Psalms 140:10 (Pym 22, 1731). -/
def v5_397 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin],
    [.Mem, .Samekh, .Bet, .Yod],
    [.Ayin, .Mem, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .Mem, .Vav],
    [.Yod, .Kaf, .Samekh, .Vav, .Mem, .Vav]
  ]
theorem v5_397_pair : verseCount .Hebrew v5_397 = 22 ∧ verseTotal .Hebrew v5_397 = 1731 := ⟨rfl, rfl⟩

/-- Psalms 140:11 (Pym 36, 1671). -/
def v5_398 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod, .Tet, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Gimel, .Het, .Lamed, .Yod, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Yod, .Pe, .Lamed, .MemFinal],
    [.Bet, .Mem, .He, .Mem, .Resh, .Vav, .Tav],
    [.Bet, .Lamed],
    [.Yod, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v5_398_pair : verseCount .Hebrew v5_398 = 36 ∧ verseTotal .Hebrew v5_398 = 1671 := ⟨rfl, rfl⟩

/-- Psalms 140:12 (Pym 37, 2525). -/
def v5_399 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Bet, .Lamed],
    [.Yod, .Kaf, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Shin],
    [.Het, .Mem, .Samekh],
    [.Resh, .Ayin],
    [.Yod, .Tsadi, .Vav, .Dalet, .Nun, .Vav],
    [.Lamed, .Mem, .Dalet, .Het, .Pe, .Tav]
  ]
theorem v5_399_pair : verseCount .Hebrew v5_399 = 37 ∧ verseTotal .Hebrew v5_399 = 2525 := ⟨rfl, rfl⟩
