/-!
# The Tapestry — Tanakh 01-Gen, part 3 of 4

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


/-- Genesis 29:5 (Pym 36, 2063). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .NunFinal],
    [.Bet, .NunFinal],
    [.Nun, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 36 ∧ verseTotal .Hebrew v2_0 = 2063 := ⟨rfl, rfl⟩

/-- Genesis 29:6 (Pym 44, 2364). -/
def v2_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Het, .Lamed],
    [.Bet, .Tav, .Vav],
    [.Bet, .Alef, .He],
    [.Ayin, .MemFinal],
    [.He, .Tsadi, .Alef, .NunFinal]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 44 ∧ verseTotal .Hebrew v2_1 = 2364 := ⟨rfl, rfl⟩

/-- Genesis 29:7 (Pym 46, 2238). -/
def v2_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Ayin, .Tav],
    [.He, .Alef, .Samekh, .PeFinal],
    [.He, .Mem, .Qof, .Nun, .He],
    [.He, .Shin, .Qof, .Vav],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Resh, .Ayin, .Vav]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 46 ∧ verseTotal .Hebrew v2_2 = 2238 := ⟨rfl, rfl⟩

/-- Genesis 29:8 (Pym 61, 3106). -/
def v2_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .Resh, .Yod, .MemFinal],
    [.Vav, .Gimel, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .NunFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Bet, .Alef, .Resh],
    [.Vav, .He, .Shin, .Qof, .Yod, .Nun, .Vav],
    [.He, .Tsadi, .Alef, .NunFinal]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 61 ∧ verseTotal .Hebrew v2_3 = 3106 := ⟨rfl, rfl⟩

/-- Genesis 29:9 (Pym 41, 1906). -/
def v2_4 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .MemFinal],
    [.Vav, .Resh, .Het, .Lamed],
    [.Bet, .Alef, .He],
    [.Ayin, .MemFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .He],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .He],
    [.He, .Vav, .Alef]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 41 ∧ verseTotal .Hebrew v2_4 = 1906 := ⟨rfl, rfl⟩

/-- Genesis 29:10 (Pym 91, 5378). -/
def v2_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Resh, .Alef, .He],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Resh, .Het, .Lamed],
    [.Bet, .Tav],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Mem, .Vav],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .NunFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Bet, .Alef, .Resh],
    [.Vav, .Yod, .Shin, .Qof],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Mem, .Vav]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 91 ∧ verseTotal .Hebrew v2_5 = 5378 := ⟨rfl, rfl⟩

/-- Genesis 29:11 (Pym 25, 1758). -/
def v2_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Qof],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Resh, .Het, .Lamed],
    [.Vav, .Yod, .Shin, .Alef],
    [.Alef, .Tav],
    [.Qof, .Lamed, .Vav],
    [.Vav, .Yod, .Bet, .KafFinal]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 25 ∧ verseTotal .Hebrew v2_6 = 1758 := ⟨rfl, rfl⟩

/-- Genesis 29:12 (Pym 49, 2116). -/
def v2_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Resh, .Het, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Het, .Yod],
    [.Alef, .Bet, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Resh, .Bet, .Qof, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Tav, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.Lamed, .Alef, .Bet, .Yod, .He]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 49 ∧ verseTotal .Hebrew v2_7 = 2116 := ⟨rfl, rfl⟩

/-- Genesis 29:13 (Pym 86, 5420). -/
def v2_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Tav, .Vav],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Het, .Bet, .Qof],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Nun, .Shin, .Qof],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Lamed, .Lamed, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 86 ∧ verseTotal .Hebrew v2_8 = 5420 := ⟨rfl, rfl⟩

/-- Genesis 29:14 (Pym 38, 2376). -/
def v2_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .KafFinal],
    [.Ayin, .Tsadi, .Mem, .Yod],
    [.Vav, .Bet, .Shin, .Resh, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Het, .Dalet, .Shin],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 38 ∧ verseTotal .Hebrew v2_9 = 2376 := ⟨rfl, rfl⟩

/-- Genesis 29:15 (Pym 47, 2743). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.He, .Kaf, .Yod],
    [.Alef, .Het, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .Nun, .Yod],
    [.Het, .Nun, .MemFinal],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .Yod],
    [.Mem, .He],
    [.Mem, .Shin, .Kaf, .Resh, .Tav, .KafFinal]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 47 ∧ verseTotal .Hebrew v2_10 = 2743 := ⟨rfl, rfl⟩

/-- Genesis 29:16 (Pym 33, 2462). -/
def v2_11 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Lamed, .Bet, .NunFinal],
    [.Shin, .Tav, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Shin, .MemFinal],
    [.He, .Gimel, .Dalet, .Lamed, .He],
    [.Lamed, .Alef, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Qof, .Tet, .Nun, .He],
    [.Resh, .Het, .Lamed]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 33 ∧ verseTotal .Hebrew v2_11 = 2462 := ⟨rfl, rfl⟩

/-- Genesis 29:17 (Pym 34, 3305). -/
def v2_12 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Alef, .He],
    [.Resh, .Kaf, .Vav, .Tav],
    [.Vav, .Resh, .Het, .Lamed],
    [.He, .Yod, .Tav, .He],
    [.Yod, .Pe, .Tav],
    [.Tav, .Alef, .Resh],
    [.Vav, .Yod, .Pe, .Tav],
    [.Mem, .Resh, .Alef, .He]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 34 ∧ verseTotal .Hebrew v2_12 = 3305 := ⟨rfl, rfl⟩

/-- Genesis 29:18 (Pym 43, 2802). -/
def v2_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .He, .Bet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Resh, .Het, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Resh, .Het, .Lamed],
    [.Bet, .Tav, .KafFinal],
    [.He, .Qof, .Tet, .Nun, .He]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 43 ∧ verseTotal .Hebrew v2_13 = 2802 := ⟨rfl, rfl⟩

/-- Genesis 29:19 (Pym 40, 3859). -/
def v2_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Tav, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh],
    [.Shin, .Bet, .He],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 40 ∧ verseTotal .Hebrew v2_14 = 3859 := ⟨rfl, rfl⟩

/-- Genesis 29:20 (Pym 50, 2476). -/
def v2_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Resh, .Het, .Lamed],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Kaf, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .He, .Bet, .Tav, .Vav],
    [.Alef, .Tav, .He]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 50 ∧ verseTotal .Hebrew v2_15 = 2476 := ⟨rfl, rfl⟩

/-- Genesis 29:21 (Pym 42, 1910). -/
def v2_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .NunFinal],
    [.He, .Bet, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Mem, .Yod],
    [.Vav, .Alef, .Bet, .Vav, .Alef, .He],
    [.Alef, .Lamed, .Yod, .He]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 42 ∧ verseTotal .Hebrew v2_16 = 1910 := ⟨rfl, rfl⟩

/-- Genesis 29:22 (Pym 29, 2373). -/
def v2_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .Tav, .He]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 29 ∧ verseTotal .Hebrew v2_17 = 2373 := ⟨rfl, rfl⟩

/-- Genesis 29:23 (Pym 39, 1811). -/
def v2_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Lamed, .Alef, .He],
    [.Bet, .Tav, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 39 ∧ verseTotal .Hebrew v2_18 = 1811 := ⟨rfl, rfl⟩

/-- Genesis 29:24 (Pym 31, 2767). -/
def v2_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Zayin, .Lamed, .Pe, .He],
    [.Shin, .Pe, .Het, .Tav, .Vav],
    [.Lamed, .Lamed, .Alef, .He],
    [.Bet, .Tav, .Vav],
    [.Shin, .Pe, .Het, .He]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 31 ∧ verseTotal .Hebrew v2_19 = 2767 := ⟨rfl, rfl⟩

/-- Genesis 29:25 (Pym 64, 3775). -/
def v2_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .NunFinal],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Yod],
    [.He, .Lamed, .Alef],
    [.Bet, .Resh, .Het, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Resh, .Mem, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 64 ∧ verseTotal .Hebrew v2_20 = 3775 := ⟨rfl, rfl⟩

/-- Genesis 29:26 (Pym 42, 2691). -/
def v2_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Bet, .Mem, .Qof, .Vav, .Mem, .Nun, .Vav],
    [.Lamed, .Tav, .Tav],
    [.He, .Tsadi, .Ayin, .Yod, .Resh, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Bet, .Kaf, .Yod, .Resh, .He]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 42 ∧ verseTotal .Hebrew v2_21 = 2691 := ⟨rfl, rfl⟩

/-- Genesis 29:27 (Pym 54, 4915). -/
def v2_22 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Alef],
    [.Shin, .Bet, .Ayin],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Ayin, .Bet, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Vav, .Tav]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 54 ∧ verseTotal .Hebrew v2_22 = 4915 := ⟨rfl, rfl⟩

/-- Genesis 29:28 (Pym 41, 3426). -/
def v2_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Shin, .Bet, .Ayin],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Resh, .Het, .Lamed],
    [.Bet, .Tav, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 41 ∧ verseTotal .Hebrew v2_23 = 3426 := ⟨rfl, rfl⟩

/-- Genesis 29:29 (Pym 32, 2919). -/
def v2_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .Resh, .Het, .Lamed],
    [.Bet, .Tav, .Vav],
    [.Alef, .Tav],
    [.Bet, .Lamed, .He, .He],
    [.Shin, .Pe, .Het, .Tav, .Vav],
    [.Lamed, .He],
    [.Lamed, .Shin, .Pe, .Het, .He]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 32 ∧ verseTotal .Hebrew v2_24 = 2919 := ⟨rfl, rfl⟩

/-- Genesis 29:30 (Pym 50, 2788). -/
def v2_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.Resh, .Het, .Lamed],
    [.Vav, .Yod, .Alef, .He, .Bet],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Het, .Lamed],
    [.Mem, .Lamed, .Alef, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Vav, .Tav]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 50 ∧ verseTotal .Hebrew v2_25 = 2788 := ⟨rfl, rfl⟩

/-- Genesis 29:31 (Pym 37, 2448). -/
def v2_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Shin, .Nun, .Vav, .Alef, .He],
    [.Lamed, .Alef, .He],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Resh, .Het, .Mem, .He],
    [.Vav, .Resh, .Het, .Lamed],
    [.Ayin, .Qof, .Resh, .He]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 37 ∧ verseTotal .Hebrew v2_26 = 2448 := ⟨rfl, rfl⟩

/-- Genesis 29:32 (Pym 61, 4035). -/
def v2_27 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Lamed, .Alef, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .He],
    [.Kaf, .Yod],
    [.Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Nun, .Yod, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Yod, .Alef, .He, .Bet, .Nun, .Yod],
    [.Alef, .Yod, .Shin, .Yod]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 61 ∧ verseTotal .Hebrew v2_27 = 4035 := ⟨rfl, rfl⟩

/-- Genesis 29:33 (Pym 63, 5250). -/
def v2_28 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Shin, .Nun, .Vav, .Alef, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 63 ∧ verseTotal .Hebrew v2_28 = 5250 := ⟨rfl, rfl⟩

/-- Genesis 29:34 (Pym 66, 5033). -/
def v2_29 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Ayin, .Tav, .He],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Yod, .Lamed, .Vav, .He],
    [.Alef, .Yod, .Shin, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Shin, .Lamed, .Shin, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Lamed, .Vav, .Yod]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 66 ∧ verseTotal .Hebrew v2_29 = 5033 := ⟨rfl, rfl⟩

/-- Genesis 29:35 (Pym 57, 4314). -/
def v2_30 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Alef, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .He],
    [.Shin, .Mem, .Vav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Mem, .Lamed, .Dalet, .Tav]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 57 ∧ verseTotal .Hebrew v2_30 = 4314 := ⟨rfl, rfl⟩

/-- Genesis 30:1 (Pym 66, 4026). -/
def v2_31 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Resh, .Het, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Tav, .Qof, .Nun, .Alef],
    [.Resh, .Het, .Lamed],
    [.Bet, .Alef, .Het, .Tav, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.He, .Bet, .He],
    [.Lamed, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Tav, .He],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 66 ∧ verseTotal .Hebrew v2_31 = 4026 := ⟨rfl, rfl⟩

/-- Genesis 30:2 (Pym 47, 3076). -/
def v2_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Resh, .Het, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Tav, .Het, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Mem, .Nun, .Ayin],
    [.Mem, .Mem, .KafFinal],
    [.Pe, .Resh, .Yod],
    [.Bet, .Tet, .NunFinal]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 47 ∧ verseTotal .Hebrew v2_32 = 3076 := ⟨rfl, rfl⟩

/-- Genesis 30:3 (Pym 47, 2344). -/
def v2_33 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Mem, .Tav, .Yod],
    [.Bet, .Lamed, .He, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod],
    [.Vav, .Alef, .Bet, .Nun, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 47 ∧ verseTotal .Hebrew v2_33 = 2344 := ⟨rfl, rfl⟩

/-- Genesis 30:4 (Pym 33, 2711). -/
def v2_34 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Bet, .Lamed, .He, .He],
    [.Shin, .Pe, .Het, .Tav, .He],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 33 ∧ verseTotal .Hebrew v2_34 = 2711 := ⟨rfl, rfl⟩

/-- Genesis 30:5 (Pym 19, 1357). -/
def v2_35 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Bet, .Lamed, .He, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Bet, .NunFinal]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 19 ∧ verseTotal .Hebrew v2_35 = 1357 := ⟨rfl, rfl⟩

/-- Genesis 30:6 (Pym 48, 3120). -/
def v2_36 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Resh, .Het, .Lamed],
    [.Dalet, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Yod],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .He],
    [.Shin, .Mem, .Vav],
    [.Dalet, .NunFinal]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 48 ∧ verseTotal .Hebrew v2_36 = 3120 := ⟨rfl, rfl⟩

/-- Genesis 30:7 (Pym 32, 2823). -/
def v2_37 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .Lamed, .He, .He],
    [.Shin, .Pe, .Het, .Tav],
    [.Resh, .Het, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 32 ∧ verseTotal .Hebrew v2_37 = 2823 := ⟨rfl, rfl⟩

/-- Genesis 30:8 (Pym 51, 5182). -/
def v2_38 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Resh, .Het, .Lamed],
    [.Nun, .Pe, .Tav, .Vav, .Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Pe, .Tav, .Lamed, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Tav, .Yod],
    [.Gimel, .MemFinal],
    [.Yod, .Kaf, .Lamed, .Tav, .Yod],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Nun, .Pe, .Tav, .Lamed, .Yod]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 51 ∧ verseTotal .Hebrew v2_38 = 5182 := ⟨rfl, rfl⟩

/-- Genesis 30:9 (Pym 48, 4906). -/
def v2_39 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Lamed, .Alef, .He],
    [.Kaf, .Yod],
    [.Ayin, .Mem, .Dalet, .He],
    [.Mem, .Lamed, .Dalet, .Tav],
    [.Vav, .Tav, .Qof, .Het],
    [.Alef, .Tav],
    [.Zayin, .Lamed, .Pe, .He],
    [.Shin, .Pe, .Het, .Tav, .He],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 48 ∧ verseTotal .Hebrew v2_39 = 4906 := ⟨rfl, rfl⟩

/-- Genesis 30:10 (Pym 22, 1650). -/
def v2_40 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Zayin, .Lamed, .Pe, .He],
    [.Shin, .Pe, .Het, .Tav],
    [.Lamed, .Alef, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Bet, .NunFinal]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 22 ∧ verseTotal .Hebrew v2_40 = 1650 := ⟨rfl, rfl⟩

/-- Genesis 30:11 (Pym 23, 2153). -/
def v2_41 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .He],
    [.Bet, .Gimel, .Dalet],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Gimel, .Dalet]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 23 ∧ verseTotal .Hebrew v2_41 = 2153 := ⟨rfl, rfl⟩

/-- Genesis 30:12 (Pym 25, 2010). -/
def v2_42 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Zayin, .Lamed, .Pe, .He],
    [.Shin, .Pe, .Het, .Tav],
    [.Lamed, .Alef, .He],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 25 ∧ verseTotal .Hebrew v2_42 = 2010 := ⟨rfl, rfl⟩

/-- Genesis 30:13 (Pym 38, 4206). -/
def v2_43 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .He],
    [.Bet, .Alef, .Shin, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Resh, .Vav, .Nun, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Alef, .Shin, .Resh]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 38 ∧ verseTotal .Hebrew v2_43 = 4206 := ⟨rfl, rfl⟩

/-- Genesis 30:14 (Pym 80, 3591). -/
def v2_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Dalet, .Vav, .Dalet, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Lamed, .Alef, .He],
    [.Alef, .Mem, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Resh, .Het, .Lamed],
    [.Alef, .Lamed],
    [.Lamed, .Alef, .He],
    [.Tav, .Nun, .Yod],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Mem, .Dalet, .Vav, .Dalet, .Alef, .Yod],
    [.Bet, .Nun, .KafFinal]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 80 ∧ verseTotal .Hebrew v2_44 = 3591 := ⟨rfl, rfl⟩

/-- Genesis 30:15 (Pym 72, 5563). -/
def v2_45 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Mem, .Ayin, .Tet],
    [.Qof, .Het, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin, .Yod],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet, .Alef, .Yod],
    [.Bet, .Nun, .Yod],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Resh, .Het, .Lamed],
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Tav, .Het, .Tav],
    [.Dalet, .Vav, .Dalet, .Alef, .Yod],
    [.Bet, .Nun, .KafFinal]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 72 ∧ verseTotal .Hebrew v2_45 = 5563 := ⟨rfl, rfl⟩

/-- Genesis 30:16 (Pym 79, 5377). -/
def v2_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .NunFinal],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Lamed, .Alef, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Tav, .Bet, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Shin, .Kaf, .Resh],
    [.Shin, .Kaf, .Resh, .Tav, .Yod, .KafFinal],
    [.Bet, .Dalet, .Vav, .Dalet, .Alef, .Yod],
    [.Bet, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .He],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .Vav, .Alef]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 79 ∧ verseTotal .Hebrew v2_46 = 5377 := ⟨rfl, rfl⟩

/-- Genesis 30:17 (Pym 35, 2262). -/
def v2_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Lamed, .Alef, .He],
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Yod, .Shin, .Yod]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 35 ∧ verseTotal .Hebrew v2_47 = 2262 := ⟨rfl, rfl⟩

/-- Genesis 30:18 (Pym 50, 6192). -/
def v2_48 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .He],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Kaf, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Shin, .Pe, .Het, .Tav, .Yod],
    [.Lamed, .Alef, .Yod, .Shin, .Yod],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Yod, .Shin, .Shin, .Kaf, .Resh]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 50 ∧ verseTotal .Hebrew v2_48 = 6192 := ⟨rfl, rfl⟩

/-- Genesis 30:19 (Pym 24, 2041). -/
def v2_49 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Alef, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Shin, .Yod],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 24 ∧ verseTotal .Hebrew v2_49 = 2041 := ⟨rfl, rfl⟩

/-- Genesis 30:20 (Pym 72, 4684). -/
def v2_50 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .He],
    [.Zayin, .Bet, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Zayin, .Bet, .Dalet],
    [.Tet, .Vav, .Bet],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Yod, .Zayin, .Bet, .Lamed, .Nun, .Yod],
    [.Alef, .Yod, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Shin, .Shin, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Zayin, .Bet, .Lamed, .Vav, .NunFinal]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 72 ∧ verseTotal .Hebrew v2_50 = 4684 := ⟨rfl, rfl⟩

/-- Genesis 30:21 (Pym 24, 2188). -/
def v2_51 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Bet, .Tav],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .He],
    [.Dalet, .Yod, .Nun, .He]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 24 ∧ verseTotal .Hebrew v2_51 = 2188 := ⟨rfl, rfl⟩

/-- Genesis 30:22 (Pym 40, 2684). -/
def v2_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Kaf, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Het, .Lamed],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Resh, .Het, .Mem, .He]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 40 ∧ verseTotal .Hebrew v2_52 = 2684 := ⟨rfl, rfl⟩

/-- Genesis 30:23 (Pym 30, 3076). -/
def v2_53 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Resh, .Pe, .Tav, .Yod]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 30 ∧ verseTotal .Hebrew v2_53 = 3076 := ⟨rfl, rfl⟩

/-- Genesis 30:24 (Pym 32, 2358). -/
def v2_54 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Resh]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 32 ∧ verseTotal .Hebrew v2_54 = 2358 := ⟨rfl, rfl⟩

/-- Genesis 30:25 (Pym 58, 2972). -/
def v2_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Resh, .Het, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .NunFinal],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Yod],
    [.Vav, .Lamed, .Alef, .Resh, .Tsadi, .Yod]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 58 ∧ verseTotal .Hebrew v2_55 = 2972 := ⟨rfl, rfl⟩

/-- Genesis 30:26 (Pym 59, 6018). -/
def v2_56 : VerseOf .Hebrew := [
    [.Tav, .Nun, .He],
    [.Alef, .Tav],
    [.Nun, .Shin, .Yod],
    [.Vav, .Alef, .Tav],
    [.Yod, .Lamed, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .He, .NunFinal],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Tav, .Yod, .KafFinal]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 59 ∧ verseTotal .Hebrew v2_56 = 6018 := ⟨rfl, rfl⟩

/-- Genesis 30:27 (Pym 50, 2416). -/
def v2_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .MemFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Nun, .Het, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Lamed, .Lamed, .KafFinal]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 50 ∧ verseTotal .Hebrew v2_57 = 2416 := ⟨rfl, rfl⟩

/-- Genesis 30:28 (Pym 21, 1526). -/
def v2_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Qof, .Bet, .He],
    [.Shin, .Kaf, .Resh, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .He]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 21 ∧ verseTotal .Hebrew v2_58 = 1526 := ⟨rfl, rfl⟩

/-- Genesis 30:29 (Pym 43, 4151). -/
def v2_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Mem, .Qof, .Nun, .KafFinal],
    [.Alef, .Tav, .Yod]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 43 ∧ verseTotal .Hebrew v2_59 = 4151 := ⟨rfl, rfl⟩

/-- Genesis 30:30 (Pym 64, 4349). -/
def v2_60 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Yod, .Pe, .Resh, .TsadiFinal],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Resh, .Gimel, .Lamed, .Yod],
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .Tav, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Bet, .Yod, .Tav, .Yod]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 64 ∧ verseTotal .Hebrew v2_60 = 4349 := ⟨rfl, rfl⟩

/-- Genesis 30:31 (Pym 65, 4631). -/
def v2_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Vav, .Bet, .He],
    [.Alef, .Resh, .Ayin, .He],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.Alef, .Shin, .Mem, .Resh]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 65 ∧ verseTotal .Hebrew v2_61 = 4631 := ⟨rfl, rfl⟩

/-- Genesis 30:32 (Pym 69, 3439). -/
def v2_62 : VerseOf .Hebrew := [
    [.Alef, .Ayin, .Bet, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Samekh, .Resh],
    [.Mem, .Shin, .MemFinal],
    [.Kaf, .Lamed],
    [.Shin, .He],
    [.Nun, .Qof, .Dalet],
    [.Vav, .Tet, .Lamed, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .He],
    [.Het, .Vav, .MemFinal],
    [.Bet, .Kaf, .Shin, .Bet, .Yod, .MemFinal],
    [.Vav, .Tet, .Lamed, .Vav, .Alef],
    [.Vav, .Nun, .Qof, .Dalet],
    [.Bet, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Shin, .Kaf, .Resh, .Yod]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 69 ∧ verseTotal .Hebrew v2_62 = 3439 := ⟨rfl, rfl⟩

/-- Genesis 30:33 (Pym 79, 4633). -/
def v2_63 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .Tav, .He],
    [.Bet, .Yod],
    [.Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Het, .Resh],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Resh, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Nun, .Qof, .Dalet],
    [.Vav, .Tet, .Lamed, .Vav, .Alef],
    [.Bet, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Het, .Vav, .MemFinal],
    [.Bet, .Kaf, .Shin, .Bet, .Yod, .MemFinal],
    [.Gimel, .Nun, .Vav, .Bet],
    [.He, .Vav, .Alef],
    [.Alef, .Tav, .Yod]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 79 ∧ verseTotal .Hebrew v2_63 = 4633 := ⟨rfl, rfl⟩

/-- Genesis 30:34 (Pym 20, 701). -/
def v2_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.He, .NunFinal],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 20 ∧ verseTotal .Hebrew v2_64 = 701 := ⟨rfl, rfl⟩

/-- Genesis 30:35 (Pym 88, 5127). -/
def v2_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Tav, .Yod, .Shin, .Yod, .MemFinal],
    [.He, .Ayin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Tet, .Lamed, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.He, .Nun, .Qof, .Dalet, .Vav, .Tav],
    [.Vav, .He, .Tet, .Lamed, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Bet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Vav, .MemFinal],
    [.Bet, .Kaf, .Shin, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Bet, .Nun, .Yod, .Vav]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 88 ∧ verseTotal .Hebrew v2_65 = 5127 := ⟨rfl, rfl⟩

/-- Genesis 30:36 (Pym 49, 4176). -/
def v2_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.He, .Nun, .Vav, .Tav, .Resh, .Tav]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 49 ∧ verseTotal .Hebrew v2_66 = 4176 := ⟨rfl, rfl⟩

/-- Genesis 30:37 (Pym 66, 4122). -/
def v2_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Lamed, .Vav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Qof, .Lamed],
    [.Lamed, .Bet, .Nun, .He],
    [.Lamed, .Het],
    [.Vav, .Lamed, .Vav, .Zayin],
    [.Vav, .Ayin, .Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Pe, .Tsadi, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Pe, .Tsadi, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Mem, .Het, .Shin, .PeFinal],
    [.He, .Lamed, .Bet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Qof, .Lamed, .Vav, .Tav]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 66 ∧ verseTotal .Hebrew v2_67 = 4122 := ⟨rfl, rfl⟩

/-- Genesis 30:38 (Pym 73, 7161). -/
def v2_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Gimel],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tsadi, .Lamed],
    [.Bet, .Resh, .He, .Tet, .Yod, .MemFinal],
    [.Bet, .Shin, .Qof, .Tav, .Vav, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Alef, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Lamed, .Nun, .Kaf, .Het],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Yod, .Het, .Mem, .Nun, .He],
    [.Bet, .Bet, .Alef, .NunFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 73 ∧ verseTotal .Hebrew v2_68 = 7161 := ⟨rfl, rfl⟩

/-- Genesis 30:39 (Pym 42, 1988). -/
def v2_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Mem, .Vav],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Lamed, .Vav, .Tav],
    [.Vav, .Tav, .Lamed, .Dalet, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Nun, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Tet, .Lamed, .Alef, .Yod, .MemFinal]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 42 ∧ verseTotal .Hebrew v2_69 = 1988 := ⟨rfl, rfl⟩

/-- Genesis 30:40 (Pym 74, 4374). -/
def v2_70 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Shin, .Bet, .Yod, .MemFinal],
    [.He, .Pe, .Resh, .Yod, .Dalet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Pe, .Nun, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Lamed],
    [.Ayin, .Qof, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Vav, .MemFinal],
    [.Bet, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Yod, .Shin, .Tav],
    [.Lamed, .Vav],
    [.Ayin, .Dalet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Alef, .NunFinal],
    [.Lamed, .Bet, .NunFinal]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 74 ∧ verseTotal .Hebrew v2_70 = 4374 := ⟨rfl, rfl⟩

/-- Genesis 30:41 (Pym 63, 4146). -/
def v2_71 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Het, .MemFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.He, .Mem, .Qof, .Shin, .Resh, .Vav, .Tav],
    [.Vav, .Shin, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Lamed, .Vav, .Tav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Bet, .Resh, .He, .Tet, .Yod, .MemFinal],
    [.Lamed, .Yod, .Het, .Mem, .Nun, .He],
    [.Bet, .Mem, .Qof, .Lamed, .Vav, .Tav]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 63 ∧ verseTotal .Hebrew v2_71 = 4146 := ⟨rfl, rfl⟩

/-- Genesis 30:42 (Pym 43, 1944). -/
def v2_72 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Ayin, .Tet, .Yod, .PeFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.He, .Ayin, .Tet, .Pe, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Bet, .NunFinal],
    [.Vav, .He, .Qof, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 43 ∧ verseTotal .Hebrew v2_72 = 1944 := ⟨rfl, rfl⟩

/-- Genesis 30:43 (Pym 52, 2973). -/
def v2_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Resh, .TsadiFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Tsadi, .Alef, .NunFinal],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 52 ∧ verseTotal .Hebrew v2_73 = 2973 := ⟨rfl, rfl⟩

/-- Genesis 31:1 (Pym 66, 4349). -/
def v2_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Qof, .Het],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .Nun, .Vav],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Bet, .Dalet],
    [.He, .Zayin, .He]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 66 ∧ verseTotal .Hebrew v2_74 = 4349 := ⟨rfl, rfl⟩

/-- Genesis 31:2 (Pym 38, 2493). -/
def v2_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 38 ∧ verseTotal .Hebrew v2_75 = 2493 := ⟨rfl, rfl⟩

/-- Genesis 31:3 (Pym 45, 2258). -/
def v2_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Lamed, .Mem, .Vav, .Lamed, .Dalet, .Tav, .KafFinal],
    [.Vav, .Alef, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 45 ∧ verseTotal .Hebrew v2_76 = 2258 := ⟨rfl, rfl⟩

/-- Genesis 31:4 (Pym 33, 1685). -/
def v2_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Resh, .Het, .Lamed],
    [.Vav, .Lamed, .Lamed, .Alef, .He],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Lamed],
    [.Tsadi, .Alef, .Nun, .Vav]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 33 ∧ verseTotal .Hebrew v2_77 = 1685 := ⟨rfl, rfl⟩

/-- Genesis 31:5 (Pym 58, 2810). -/
def v2_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .NunFinal],
    [.Resh, .Alef, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Kaf, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Tav, .Mem, .Lamed],
    [.Shin, .Lamed, .Shin, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod],
    [.He, .Yod, .He],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 58 ∧ verseTotal .Hebrew v2_78 = 2810 := ⟨rfl, rfl⟩

/-- Genesis 31:6 (Pym 30, 2086). -/
def v2_79 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .NunFinal],
    [.Kaf, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Kaf, .Het, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Kaf, .NunFinal]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 30 ∧ verseTotal .Hebrew v2_79 = 2086 := ⟨rfl, rfl⟩

/-- Genesis 31:7 (Pym 52, 4204). -/
def v2_80 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Kaf, .NunFinal],
    [.He, .Tav, .Lamed],
    [.Bet, .Yod],
    [.Vav, .He, .Het, .Lamed, .PeFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Kaf, .Resh, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Resh, .Ayin],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 52 ∧ verseTotal .Hebrew v2_80 = 4204 := ⟨rfl, rfl⟩

/-- Genesis 31:8 (Pym 75, 3140). -/
def v2_81 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Nun, .Qof, .Dalet, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Kaf, .Resh, .KafFinal],
    [.Vav, .Yod, .Lamed, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Nun, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Kaf, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Kaf, .Resh, .KafFinal],
    [.Vav, .Yod, .Lamed, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 75 ∧ verseTotal .Hebrew v2_81 = 3140 := ⟨rfl, rfl⟩

/-- Genesis 31:9 (Pym 26, 1397). -/
def v2_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Qof, .Nun, .He],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Yod]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 26 ∧ verseTotal .Hebrew v2_82 = 1397 := ⟨rfl, rfl⟩

/-- Genesis 31:10 (Pym 68, 3135). -/
def v2_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Tav],
    [.Yod, .Het, .MemFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Alef, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef],
    [.Bet, .Het, .Lamed, .Vav, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.He, .Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Nun, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 68 ∧ verseTotal .Hebrew v2_83 = 3135 := ⟨rfl, rfl⟩

/-- Genesis 31:11 (Pym 35, 1110). -/
def v2_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Het, .Lamed, .Vav, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 35 ∧ verseTotal .Hebrew v2_84 = 1110 := ⟨rfl, rfl⟩

/-- Genesis 31:12 (Pym 75, 4761). -/
def v2_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Nun, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 75 ∧ verseTotal .Hebrew v2_85 = 4761 := ⟨rfl, rfl⟩

/-- Genesis 31:13 (Pym 72, 6722). -/
def v2_86 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Shin, .Het, .Tav],
    [.Shin, .MemFinal],
    [.Mem, .Tsadi, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Resh, .Tav],
    [.Lamed, .Yod],
    [.Shin, .MemFinal],
    [.Nun, .Dalet, .Resh],
    [.Ayin, .Tav, .He],
    [.Qof, .Vav, .MemFinal],
    [.Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .KafFinal]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 72 ∧ verseTotal .Hebrew v2_86 = 6722 := ⟨rfl, rfl⟩

/-- Genesis 31:14 (Pym 44, 2435). -/
def v2_87 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .NunFinal],
    [.Resh, .Het, .Lamed],
    [.Vav, .Lamed, .Alef, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Nun, .He],
    [.Lamed, .Vav],
    [.He, .Ayin, .Vav, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Het, .Lamed, .Qof],
    [.Vav, .Nun, .Het, .Lamed, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Vav]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 44 ∧ verseTotal .Hebrew v2_87 = 2435 := ⟨rfl, rfl⟩

/-- Genesis 31:15 (Pym 43, 2310). -/
def v2_88 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Nun, .Kaf, .Resh, .Yod, .Vav, .Tav],
    [.Nun, .Het, .Shin, .Bet, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Kaf, .Resh, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Gimel, .MemFinal],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Pe, .Nun, .Vav]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 43 ∧ verseTotal .Hebrew v2_88 = 2310 := ⟨rfl, rfl⟩

/-- Genesis 31:16 (Pym 63, 3533). -/
def v2_89 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Alef, .Bet, .Yod, .Nun, .Vav],
    [.Lamed, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Shin, .He]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 63 ∧ verseTotal .Hebrew v2_89 = 3533 := ⟨rfl, rfl⟩

/-- Genesis 31:17 (Pym 33, 2125). -/
def v2_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Shin, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Nun, .Shin, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 33 ∧ verseTotal .Hebrew v2_90 = 2125 := ⟨rfl, rfl⟩

/-- Genesis 31:18 (Pym 73, 5322). -/
def v2_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .He, .Gimel],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Qof, .Nun, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Kaf, .Shin, .Vav],
    [.Alef, .Shin, .Resh],
    [.Resh, .Kaf, .Shin],
    [.Mem, .Qof, .Nun, .He],
    [.Qof, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Resh, .Kaf, .Shin],
    [.Bet, .Pe, .Dalet, .NunFinal],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 73 ∧ verseTotal .Hebrew v2_91 = 5322 := ⟨rfl, rfl⟩

/-- Genesis 31:19 (Pym 41, 3122). -/
def v2_92 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .NunFinal],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Gimel, .Zayin, .Zayin],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Vav],
    [.Vav, .Tav, .Gimel, .Nun, .Bet],
    [.Resh, .Het, .Lamed],
    [.Alef, .Tav],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .He]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 41 ∧ verseTotal .Hebrew v2_92 = 3122 := ⟨rfl, rfl⟩

/-- Genesis 31:20 (Pym 40, 1476). -/
def v2_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Nun, .Bet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Lamed, .Bet, .NunFinal],
    [.He, .Alef, .Resh, .Mem, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Lamed, .Yod],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Het],
    [.He, .Vav, .Alef]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 40 ∧ verseTotal .Hebrew v2_93 = 1476 := ⟨rfl, rfl⟩

/-- Genesis 31:21 (Pym 48, 3156). -/
def v2_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.He, .Resh],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 48 ∧ verseTotal .Hebrew v2_94 = 3156 := ⟨rfl, rfl⟩

/-- Genesis 31:22 (Pym 27, 1270). -/
def v2_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Lamed, .Bet, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Het],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 27 ∧ verseTotal .Hebrew v2_95 = 1270 := ⟨rfl, rfl⟩

/-- Genesis 31:23 (Pym 50, 3135). -/
def v2_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Qof],
    [.Alef, .Tav, .Vav],
    [.Bet, .He, .Resh],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 50 ∧ verseTotal .Hebrew v2_96 = 3135 := ⟨rfl, rfl⟩

/-- Genesis 31:24 (Pym 61, 2951). -/
def v2_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .NunFinal],
    [.He, .Alef, .Resh, .Mem, .Yod],
    [.Bet, .Het, .Lamed, .MemFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Tet, .Vav, .Bet],
    [.Ayin, .Dalet],
    [.Resh, .Ayin]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 61 ∧ verseTotal .Hebrew v2_97 = 2951 := ⟨rfl, rfl⟩

/-- Genesis 31:25 (Pym 51, 3795). -/
def v2_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Gimel],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Tav, .Qof, .Ayin],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed, .Vav],
    [.Bet, .He, .Resh],
    [.Vav, .Lamed, .Bet, .NunFinal],
    [.Tav, .Qof, .Ayin],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .He, .Resh],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 51 ∧ verseTotal .Hebrew v2_98 = 3795 := ⟨rfl, rfl⟩

/-- Genesis 31:26 (Pym 50, 4557). -/
def v2_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Tav, .Gimel, .Nun, .Bet],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Vav, .Tav, .Nun, .He, .Gimel],
    [.Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod],
    [.Kaf, .Shin, .Bet, .Yod, .Vav, .Tav],
    [.Het, .Resh, .Bet]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 50 ∧ verseTotal .Hebrew v2_99 = 4557 := ⟨rfl, rfl⟩

/-- Genesis 31:27 (Pym 55, 4181). -/
def v2_100 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Nun, .Het, .Bet, .Alef, .Tav],
    [.Lamed, .Bet, .Resh, .Het],
    [.Vav, .Tav, .Gimel, .Nun, .Bet],
    [.Alef, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Gimel, .Dalet, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .KafFinal],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Vav, .Bet, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .PeFinal],
    [.Vav, .Bet, .Kaf, .Nun, .Vav, .Resh]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 55 ∧ verseTotal .Hebrew v2_100 = 4181 := ⟨rfl, rfl⟩

/-- Genesis 31:28 (Pym 34, 3292). -/
def v2_101 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tet, .Shin, .Tav, .Nun, .Yod],
    [.Lamed, .Nun, .Shin, .Qof],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Bet, .Nun, .Tav, .Yod],
    [.Ayin, .Tav, .He],
    [.He, .Samekh, .Kaf, .Lamed, .Tav],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 34 ∧ verseTotal .Hebrew v2_101 = 3292 := ⟨rfl, rfl⟩

/-- Genesis 31:29 (Pym 66, 4194). -/
def v2_102 : VerseOf .Hebrew := [
    [.Yod, .Shin],
    [.Lamed, .Alef, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Resh, .Ayin],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Mem, .Shin],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Tet, .Vav, .Bet],
    [.Ayin, .Dalet],
    [.Resh, .Ayin]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 66 ∧ verseTotal .Hebrew v2_102 = 4194 := ⟨rfl, rfl⟩

/-- Genesis 31:30 (Pym 44, 3298). -/
def v2_103 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Lamed, .KafFinal],
    [.He, .Lamed, .Kaf, .Tav],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Samekh, .PeFinal],
    [.Nun, .Kaf, .Samekh, .Pe, .Tav, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Gimel, .Nun, .Bet, .Tav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 44 ∧ verseTotal .Hebrew v2_103 = 3298 := ⟨rfl, rfl⟩

/-- Genesis 31:31 (Pym 49, 3638). -/
def v2_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Lamed, .Bet, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Pe, .NunFinal],
    [.Tav, .Gimel, .Zayin, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Mem, .Ayin, .Mem, .Yod]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 49 ∧ verseTotal .Hebrew v2_104 = 3638 := ⟨rfl, rfl⟩

/-- Genesis 31:32 (Pym 66, 3479). -/
def v2_105 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .He],
    [.Nun, .Gimel, .Dalet],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.He, .Kaf, .Resh],
    [.Lamed, .KafFinal],
    [.Mem, .He],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Qof, .Het],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Resh, .Het, .Lamed],
    [.Gimel, .Nun, .Bet, .Tav, .MemFinal]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 66 ∧ verseTotal .Hebrew v2_105 = 3479 := ⟨rfl, rfl⟩

/-- Genesis 31:33 (Pym 64, 2288). -/
def v2_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Bet, .NunFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Bet, .Alef, .He, .Lamed],
    [.Lamed, .Alef, .He],
    [.Vav, .Bet, .Alef, .He, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Alef, .Mem, .He, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Alef, .He, .Lamed],
    [.Lamed, .Alef, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Alef, .He, .Lamed],
    [.Resh, .Het, .Lamed]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 64 ∧ verseTotal .Hebrew v2_106 = 2288 := ⟨rfl, rfl⟩

/-- Genesis 31:34 (Pym 59, 4870). -/
def v2_107 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Lamed],
    [.Lamed, .Qof, .Het, .He],
    [.Alef, .Tav],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Mem, .MemFinal],
    [.Bet, .Kaf, .Resh],
    [.He, .Gimel, .Mem, .Lamed],
    [.Vav, .Tav, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Mem, .Shin, .Shin],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 59 ∧ verseTotal .Hebrew v2_107 = 4870 := ⟨rfl, rfl⟩

/-- Genesis 31:35 (Pym 73, 4054). -/
def v2_108 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Het, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Qof, .Vav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Het, .Pe, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 73 ∧ verseTotal .Hebrew v2_108 = 4054 := ⟨rfl, rfl⟩

/-- Genesis 31:36 (Pym 57, 3186). -/
def v2_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Resh, .Bet],
    [.Bet, .Lamed, .Bet, .NunFinal],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Lamed, .Bet, .NunFinal],
    [.Mem, .He],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Mem, .He],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Dalet, .Lamed, .Qof, .Tav],
    [.Alef, .Het, .Resh, .Yod]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 57 ∧ verseTotal .Hebrew v2_109 = 3186 := ⟨rfl, rfl⟩

/-- Genesis 31:37 (Pym 60, 3779). -/
def v2_110 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Shin, .Shin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .He],
    [.Mem, .Tsadi, .Alef, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Shin, .Yod, .MemFinal],
    [.Kaf, .He],
    [.Nun, .Gimel, .Dalet],
    [.Alef, .Het, .Yod],
    [.Vav, .Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Yod, .Vav, .Kaf, .Yod, .Het, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 60 ∧ verseTotal .Hebrew v2_110 = 3779 := ⟨rfl, rfl⟩

/-- Genesis 31:38 (Pym 49, 2676). -/
def v2_111 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Resh, .Het, .Lamed, .Yod, .KafFinal],
    [.Vav, .Ayin, .Zayin, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Kaf, .Lamed, .Vav],
    [.Vav, .Alef, .Yod, .Lamed, .Yod],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 49 ∧ verseTotal .Hebrew v2_111 = 2676 := ⟨rfl, rfl⟩

/-- Genesis 31:39 (Pym 52, 2946). -/
def v2_112 : VerseOf .Hebrew := [
    [.Tet, .Resh, .Pe, .He],
    [.Lamed, .Alef],
    [.He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Het, .Tet, .Nun, .He],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Tav, .Bet, .Qof, .Shin, .Nun, .He],
    [.Gimel, .Nun, .Bet, .Tav, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Gimel, .Nun, .Bet, .Tav, .Yod],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 52 ∧ verseTotal .Hebrew v2_112 = 2946 := ⟨rfl, rfl⟩

/-- Genesis 31:40 (Pym 39, 2559). -/
def v2_113 : VerseOf .Hebrew := [
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Qof, .Resh, .Het],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Tav, .Dalet, .Dalet],
    [.Shin, .Nun, .Tav, .Yod],
    [.Mem, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 39 ∧ verseTotal .Hebrew v2_113 = 2559 := ⟨rfl, rfl⟩

/-- Genesis 31:41 (Pym 76, 8538). -/
def v2_114 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Lamed, .Yod],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Ayin, .Bet, .Dalet, .Tav, .Yod, .KafFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Tav, .Yod],
    [.Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Vav, .Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Alef, .Nun, .KafFinal],
    [.Vav, .Tav, .Het, .Lamed, .PeFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Kaf, .Resh, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 76 ∧ verseTotal .Hebrew v2_114 = 8538 := ⟨rfl, rfl⟩

/-- Genesis 31:42 (Pym 80, 4282). -/
def v2_115 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Pe, .Het, .Dalet],
    [.Yod, .Tsadi, .Het, .Qof],
    [.He, .Yod, .He],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Resh, .Yod, .Qof, .MemFinal],
    [.Shin, .Lamed, .Het, .Tav, .Nun, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Yod, .Yod],
    [.Vav, .Alef, .Tav],
    [.Yod, .Gimel, .Yod, .Ayin],
    [.Kaf, .Pe, .Yod],
    [.Resh, .Alef, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Kaf, .Het],
    [.Alef, .Mem, .Shin]
  ]
theorem v2_115_pair : verseCount .Hebrew v2_115 = 80 ∧ verseTotal .Hebrew v2_115 = 4282 := ⟨rfl, rfl⟩

/-- Genesis 31:43 (Pym 97, 5063). -/
def v2_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.He, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Nun, .Tav, .Yod],
    [.Vav, .He, .Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Vav, .He, .Tsadi, .Alef, .NunFinal],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Lamed, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Lamed, .Bet, .Nun, .Tav, .Yod],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Lamed, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .Vav]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 97 ∧ verseTotal .Hebrew v2_116 = 5063 := ⟨rfl, rfl⟩

/-- Genesis 31:44 (Pym 39, 2586). -/
def v2_117 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .He],
    [.Nun, .Kaf, .Resh, .Tav, .He],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Ayin, .Dalet],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 39 ∧ verseTotal .Hebrew v2_117 = 2586 := ⟨rfl, rfl⟩

/-- Genesis 31:45 (Pym 21, 767). -/
def v2_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .Resh, .Yod, .Mem, .He],
    [.Mem, .Tsadi, .Bet, .He]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 21 ∧ verseTotal .Hebrew v2_118 = 767 := ⟨rfl, rfl⟩

/-- Genesis 31:46 (Pym 53, 1951). -/
def v2_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Lamed, .Qof, .Tet, .Vav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Gimel, .Lamed],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Lamed]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 53 ∧ verseTotal .Hebrew v2_119 = 1951 := ⟨rfl, rfl⟩

/-- Genesis 31:47 (Pym 33, 1996). -/
def v2_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Lamed, .Bet, .NunFinal],
    [.Yod, .Gimel, .Resh],
    [.Shin, .He, .Dalet, .Vav, .Tav, .Alef],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 33 ∧ verseTotal .Hebrew v2_120 = 1996 := ⟨rfl, rfl⟩

/-- Genesis 31:48 (Pym 43, 1613). -/
def v2_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.He, .Gimel, .Lamed],
    [.He, .Zayin, .He],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 43 ∧ verseTotal .Hebrew v2_121 = 1613 := ⟨rfl, rfl⟩

/-- Genesis 31:49 (Pym 42, 2706). -/
def v2_122 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Tsadi, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .Tsadi, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Samekh, .Tav, .Resh],
    [.Alef, .Yod, .Shin],
    [.Mem, .Resh, .Ayin, .He, .Vav]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 42 ∧ verseTotal .Hebrew v2_122 = 2706 := ⟨rfl, rfl⟩

/-- Genesis 31:50 (Pym 57, 4010). -/
def v2_123 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Nun, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Qof, .Het],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Tav, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Resh, .Alef, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 57 ∧ verseTotal .Hebrew v2_123 = 4010 := ⟨rfl, rfl⟩

/-- Genesis 31:51 (Pym 48, 2165). -/
def v2_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.He, .Nun, .He],
    [.He, .Gimel, .Lamed],
    [.He, .Zayin, .He],
    [.Vav, .He, .Nun, .He],
    [.He, .Mem, .Tsadi, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 48 ∧ verseTotal .Hebrew v2_124 = 2165 := ⟨rfl, rfl⟩

/-- Genesis 31:52 (Pym 79, 4199). -/
def v2_125 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.He, .Gimel, .Lamed],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Dalet, .He],
    [.He, .Mem, .Tsadi, .Bet, .He],
    [.Alef, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tsadi, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Resh, .Ayin, .He]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 79 ∧ verseTotal .Hebrew v2_125 = 4199 := ⟨rfl, rfl⟩

/-- Genesis 31:53 (Pym 59, 2138). -/
def v2_126 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Nun, .Het, .Vav, .Resh],
    [.Yod, .Shin, .Pe, .Tet, .Vav],
    [.Bet, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Pe, .Het, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Yod, .Tsadi, .Het, .Qof]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 59 ∧ verseTotal .Hebrew v2_126 = 2138 := ⟨rfl, rfl⟩

/-- Genesis 31:54 (Pym 50, 1440). -/
def v2_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Zayin, .Bet, .Het],
    [.Bet, .He, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .He, .Resh]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 50 ∧ verseTotal .Hebrew v2_127 = 1440 := ⟨rfl, rfl⟩

/-- Genesis 32:1 (Pym 55, 3202). -/
def v2_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Nun, .Shin, .Qof],
    [.Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Bet, .Nun, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .He, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 55 ∧ verseTotal .Hebrew v2_128 = 3202 := ⟨rfl, rfl⟩

/-- Genesis 32:2 (Pym 31, 873). -/
def v2_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Yod, .Pe, .Gimel, .Ayin, .Vav],
    [.Bet, .Vav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 31 ∧ verseTotal .Hebrew v2_129 = 873 := ⟨rfl, rfl⟩

/-- Genesis 32:3 (Pym 48, 2415). -/
def v2_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Resh, .Alef, .MemFinal],
    [.Mem, .Het, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Het, .Nun, .Yod, .MemFinal]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 48 ∧ verseTotal .Hebrew v2_130 = 2415 := ⟨rfl, rfl⟩

/-- Genesis 32:4 (Pym 44, 2521). -/
def v2_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Shin, .Dalet, .He],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 44 ∧ verseTotal .Hebrew v2_131 = 2521 := ⟨rfl, rfl⟩

/-- Genesis 32:5 (Pym 59, 4160). -/
def v2_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Gimel, .Resh, .Tav, .Yod],
    [.Vav, .Alef, .Het, .Resh],
    [.Ayin, .Dalet],
    [.Ayin, .Tav, .He]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 59 ∧ verseTotal .Hebrew v2_132 = 4160 := ⟨rfl, rfl⟩

/-- Genesis 32:6 (Pym 54, 2337). -/
def v2_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Yod],
    [.Shin, .Vav, .Resh],
    [.Vav, .Het, .Mem, .Vav, .Resh],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Vav, .Shin, .Pe, .Het, .He],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 54 ∧ verseTotal .Hebrew v2_133 = 2337 := ⟨rfl, rfl⟩

/-- Genesis 32:7 (Pym 64, 3498). -/
def v2_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Mem, .Vav]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 64 ∧ verseTotal .Hebrew v2_134 = 3498 := ⟨rfl, rfl⟩

/-- Genesis 32:8 (Pym 63, 4629). -/
def v2_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Mem, .Het, .Nun, .Vav, .Tav]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 63 ∧ verseTotal .Hebrew v2_135 = 4629 := ⟨rfl, rfl⟩

/-- Genesis 32:9 (Pym 50, 2142). -/
def v2_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .He, .Kaf, .He, .Vav],
    [.Vav, .He, .Yod, .He],
    [.He, .Mem, .Het, .Nun, .He],
    [.He, .Nun, .Shin, .Alef, .Resh],
    [.Lamed, .Pe, .Lamed, .Yod, .Tet, .He]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 50 ∧ verseTotal .Hebrew v2_136 = 2142 := ⟨rfl, rfl⟩

/-- Genesis 32:10 (Pym 70, 2690). -/
def v2_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Vav, .Bet],
    [.Lamed, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Vav, .Lamed, .Mem, .Vav, .Lamed, .Dalet, .Tav, .KafFinal],
    [.Vav, .Alef, .Yod, .Tet, .Yod, .Bet, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 70 ∧ verseTotal .Hebrew v2_137 = 2690 := ⟨rfl, rfl⟩

/-- Genesis 32:11 (Pym 75, 6497). -/
def v2_138 : VerseOf .Hebrew := [
    [.Qof, .Tet, .Nun, .Tav, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.He, .Het, .Samekh, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.He, .Alef, .Mem, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Mem, .Qof, .Lamed, .Yod],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Mem, .Het, .Nun, .Vav, .Tav]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 75 ∧ verseTotal .Hebrew v2_138 = 6497 := ⟨rfl, rfl⟩

/-- Genesis 32:12 (Pym 51, 1961). -/
def v2_139 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Nun, .Alef],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Het, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Tav, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .He, .Kaf, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 51 ∧ verseTotal .Hebrew v2_139 = 1961 := ⟨rfl, rfl⟩

/-- Genesis 32:13 (Pym 50, 3938). -/
def v2_140 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Mem, .Resh, .Tav],
    [.He, .Yod, .Tet, .Bet],
    [.Alef, .Yod, .Tet, .Yod, .Bet],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Kaf, .Het, .Vav, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Mem, .Resh, .Bet]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 50 ∧ verseTotal .Hebrew v2_140 = 3938 := ⟨rfl, rfl⟩

/-- Genesis 32:14 (Pym 40, 1308). -/
def v2_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .NunFinal],
    [.Shin, .MemFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .NunFinal],
    [.He, .Bet, .Alef],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Ayin, .Shin, .Vav],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 40 ∧ verseTotal .Hebrew v2_141 = 1308 := ⟨rfl, rfl⟩

/-- Genesis 32:15 (Pym 41, 3500). -/
def v2_142 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Tav, .Yod, .Shin, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Resh, .Het, .Lamed, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 41 ∧ verseTotal .Hebrew v2_142 = 3500 := ⟨rfl, rfl⟩

/-- Genesis 32:16 (Pym 60, 5824). -/
def v2_143 : VerseOf .Hebrew := [
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Mem, .Yod, .Nun, .Yod, .Qof, .Vav, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Pe, .Resh, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Tav, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Yod, .Resh, .MemFinal],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v2_143_pair : verseCount .Hebrew v2_143 = 60 ∧ verseTotal .Hebrew v2_143 = 5824 := ⟨rfl, rfl⟩

/-- Genesis 32:17 (Pym 64, 3646). -/
def v2_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Ayin, .Dalet, .Resh],
    [.Ayin, .Dalet, .Resh],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Resh, .Vav, .Het],
    [.Tav, .Shin, .Yod, .Mem, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Dalet, .Resh],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Ayin, .Dalet, .Resh]
  ]
theorem v2_144_pair : verseCount .Hebrew v2_144 = 64 ∧ verseTotal .Hebrew v2_144 = 3646 := ⟨rfl, rfl⟩

/-- Genesis 32:18 (Pym 63, 4122). -/
def v2_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Pe, .Gimel, .Shin, .KafFinal],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Het, .Yod],
    [.Vav, .Shin, .Alef, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Nun, .He],
    [.Tav, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Mem, .Yod],
    [.Alef, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v2_145_pair : verseCount .Hebrew v2_145 = 63 ∧ verseTotal .Hebrew v2_145 = 4122 := ⟨rfl, rfl⟩

/-- Genesis 32:19 (Pym 51, 2346). -/
def v2_146 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Nun, .Het, .He],
    [.He, .Vav, .Alef],
    [.Shin, .Lamed, .Vav, .Het, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Het, .Resh, .Yod, .Nun, .Vav]
  ]
theorem v2_146_pair : verseCount .Hebrew v2_146 = 51 ∧ verseTotal .Hebrew v2_146 = 2346 := ⟨rfl, rfl⟩

/-- Genesis 32:20 (Pym 75, 5355). -/
def v2_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Nun, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Ayin, .Dalet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Tav, .Dalet, .Bet, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Mem, .Tsadi, .Alef, .Kaf, .MemFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_147_pair : verseCount .Hebrew v2_147 = 75 ∧ verseTotal .Hebrew v2_147 = 5355 := ⟨rfl, rfl⟩

/-- Genesis 32:21 (Pym 78, 3947). -/
def v2_148 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Het, .Resh, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Kaf, .Pe, .Resh, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Bet, .Mem, .Nun, .Het, .He],
    [.He, .He, .Lamed, .Kaf, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Resh, .Alef, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Shin, .Alef],
    [.Pe, .Nun, .Yod]
  ]
theorem v2_148_pair : verseCount .Hebrew v2_148 = 78 ∧ verseTotal .Hebrew v2_148 = 3947 := ⟨rfl, rfl⟩

/-- Genesis 32:22 (Pym 36, 1329). -/
def v2_149 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Bet, .Resh],
    [.He, .Mem, .Nun, .Het, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .NunFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Mem, .Het, .Nun, .He]
  ]
theorem v2_149_pair : verseCount .Hebrew v2_149 = 36 ∧ verseTotal .Hebrew v2_149 = 1329 := ⟨rfl, rfl⟩

/-- Genesis 32:23 (Pym 65, 5930). -/
def v2_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Nun, .Shin, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Shin, .Pe, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Yod, .Bet, .Qof]
  ]
theorem v2_150_pair : verseCount .Hebrew v2_150 = 65 ∧ verseTotal .Hebrew v2_150 = 5930 := ⟨rfl, rfl⟩

/-- Genesis 32:24 (Pym 29, 2212). -/
def v2_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Het, .Lamed],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v2_151_pair : verseCount .Hebrew v2_151 = 29 ∧ verseTotal .Hebrew v2_151 = 2212 := ⟨rfl, rfl⟩

/-- Genesis 32:25 (Pym 34, 2485). -/
def v2_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tav, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Yod, .Alef, .Bet, .Qof],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.He, .Shin, .Het, .Resh]
  ]
theorem v2_152_pair : verseCount .Hebrew v2_152 = 34 ∧ verseTotal .Hebrew v2_152 = 2485 := ⟨rfl, rfl⟩

/-- Genesis 32:26 (Pym 46, 2121). -/
def v2_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Bet, .Kaf, .PeFinal],
    [.Yod, .Resh, .Kaf, .Vav],
    [.Vav, .Tav, .Qof, .Ayin],
    [.Kaf, .PeFinal],
    [.Yod, .Resh, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .He, .Alef, .Bet, .Qof, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v2_153_pair : verseCount .Hebrew v2_153 = 46 ∧ verseTotal .Hebrew v2_153 = 2121 := ⟨rfl, rfl⟩

/-- Genesis 32:27 (Pym 41, 2703). -/
def v2_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .He],
    [.He, .Shin, .Het, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Lamed, .Het, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Resh, .Kaf, .Tav, .Nun, .Yod]
  ]
theorem v2_154_pair : verseCount .Hebrew v2_154 = 41 ∧ verseTotal .Hebrew v2_154 = 2703 := ⟨rfl, rfl⟩

/-- Genesis 32:28 (Pym 23, 1148). -/
def v2_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_155_pair : verseCount .Hebrew v2_155 = 23 ∧ verseTotal .Hebrew v2_155 = 1148 := ⟨rfl, rfl⟩

/-- Genesis 32:29 (Pym 56, 3888). -/
def v2_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .Resh, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Kaf, .Lamed]
  ]
theorem v2_156_pair : verseCount .Hebrew v2_156 = 56 ∧ verseTotal .Hebrew v2_156 = 3888 := ⟨rfl, rfl⟩

/-- Genesis 32:30 (Pym 52, 3664). -/
def v2_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Nun, .Alef],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Tav, .Shin, .Alef, .Lamed],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v2_157_pair : verseCount .Hebrew v2_157 = 52 ∧ verseTotal .Hebrew v2_157 = 3664 := ⟨rfl, rfl⟩

/-- Genesis 32:31 (Pym 52, 3345). -/
def v2_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Pe, .Nun, .Yod, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Nun, .Tsadi, .Lamed],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v2_158_pair : verseCount .Hebrew v2_158 = 52 ∧ verseTotal .Hebrew v2_158 = 3345 := ⟨rfl, rfl⟩

/-- Genesis 32:32 (Pym 38, 2817). -/
def v2_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Resh, .Het],
    [.Lamed, .Vav],
    [.He, .Shin, .Mem, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Pe, .Nun, .Vav, .Alef, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Tsadi, .Lamed, .Ayin],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Kaf, .Vav]
  ]
theorem v2_159_pair : verseCount .Hebrew v2_159 = 38 ∧ verseTotal .Hebrew v2_159 = 2817 := ⟨rfl, rfl⟩

/-- Genesis 32:33 (Pym 71, 3783). -/
def v2_160 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Gimel, .Yod, .Dalet],
    [.He, .Nun, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .PeFinal],
    [.He, .Yod, .Resh, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Ayin],
    [.Bet, .Kaf, .PeFinal],
    [.Yod, .Resh, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Gimel, .Yod, .Dalet],
    [.He, .Nun, .Shin, .He]
  ]
theorem v2_160_pair : verseCount .Hebrew v2_160 = 71 ∧ verseTotal .Hebrew v2_160 = 3783 := ⟨rfl, rfl⟩

/-- Genesis 33:1 (Pym 76, 5169). -/
def v2_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Alef],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Alef, .He],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Het, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Shin, .Pe, .Het, .Vav, .Tav]
  ]
theorem v2_161_pair : verseCount .Hebrew v2_161 = 76 ∧ verseTotal .Hebrew v2_161 = 5169 := ⟨rfl, rfl⟩

/-- Genesis 33:2 (Pym 63, 4962). -/
def v2_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Lamed, .Dalet, .Yod, .He, .NunFinal],
    [.Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Alef, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Yod, .He],
    [.Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Het, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Het, .Resh, .Nun, .Yod, .MemFinal]
  ]
theorem v2_162_pair : verseCount .Hebrew v2_162 = 63 ∧ verseTotal .Hebrew v2_162 = 4962 := ⟨rfl, rfl⟩

/-- Genesis 33:3 (Pym 43, 3025). -/
def v2_163 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Gimel, .Shin, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v2_163_pair : verseCount .Hebrew v2_163 = 43 ∧ verseTotal .Hebrew v2_163 = 3025 := ⟨rfl, rfl⟩

/-- Genesis 33:4 (Pym 42, 2556). -/
def v2_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Het, .Bet, .Qof, .He, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Qof, .He, .Vav],
    [.Vav, .Yod, .Bet, .Kaf, .Vav]
  ]
theorem v2_164_pair : verseCount .Hebrew v2_164 = 42 ∧ verseTotal .Hebrew v2_164 = 2556 := ⟨rfl, rfl⟩

/-- Genesis 33:5 (Pym 71, 4334). -/
def v2_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Nun, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v2_165_pair : verseCount .Hebrew v2_165 = 71 ∧ verseTotal .Hebrew v2_165 = 4334 := ⟨rfl, rfl⟩

/-- Genesis 33:6 (Pym 29, 2913). -/
def v2_166 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Shin, .NunFinal],
    [.He, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Nun, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Yod, .He, .NunFinal],
    [.Vav, .Tav, .Shin, .Tav, .Het, .Vav, .Yod, .NunFinal]
  ]
theorem v2_166_pair : verseCount .Hebrew v2_166 = 29 ∧ verseTotal .Hebrew v2_166 = 2913 := ⟨rfl, rfl⟩

/-- Genesis 33:7 (Pym 44, 3293). -/
def v2_167 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Shin],
    [.Gimel, .MemFinal],
    [.Lamed, .Alef, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Yod, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Vav, .Alef, .Het, .Resh],
    [.Nun, .Gimel, .Shin],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Resh, .Het, .Lamed],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav]
  ]
theorem v2_167_pair : verseCount .Hebrew v2_167 = 44 ∧ verseTotal .Hebrew v2_167 = 3293 := ⟨rfl, rfl⟩

/-- Genesis 33:8 (Pym 47, 2509). -/
def v2_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Gimel, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v2_168_pair : verseCount .Hebrew v2_168 = 47 ∧ verseTotal .Hebrew v2_168 = 2509 := ⟨rfl, rfl⟩

/-- Genesis 33:9 (Pym 27, 1830). -/
def v2_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Yod, .Shin],
    [.Lamed, .Yod],
    [.Resh, .Bet],
    [.Alef, .Het, .Yod],
    [.Yod, .He, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal]
  ]
theorem v2_169_pair : verseCount .Hebrew v2_169 = 27 ∧ verseTotal .Hebrew v2_169 = 1830 := ⟨rfl, rfl⟩

/-- Genesis 33:10 (Pym 77, 5074). -/
def v2_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Alef, .MemFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Nun, .Het, .Tav, .Yod],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Resh, .Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Tav, .Resh, .Tsadi, .Nun, .Yod]
  ]
theorem v2_170_pair : verseCount .Hebrew v2_170 = 77 ∧ verseTotal .Hebrew v2_170 = 5074 := ⟨rfl, rfl⟩

/-- Genesis 33:11 (Pym 51, 3339). -/
def v2_171 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Bet, .Resh, .Kaf, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Alef, .Tav],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .Yod],
    [.Yod, .Shin],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Vav, .Yod, .Pe, .Tsadi, .Resh],
    [.Bet, .Vav],
    [.Vav, .Yod, .Qof, .Het]
  ]
theorem v2_171_pair : verseCount .Hebrew v2_171 = 51 ∧ verseTotal .Hebrew v2_171 = 3339 := ⟨rfl, rfl⟩

/-- Genesis 33:12 (Pym 24, 722). -/
def v2_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Samekh, .Ayin, .He],
    [.Vav, .Nun, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Lamed, .Nun, .Gimel, .Dalet, .KafFinal]
  ]
theorem v2_172_pair : verseCount .Hebrew v2_172 = 24 ∧ verseTotal .Hebrew v2_172 = 722 := ⟨rfl, rfl⟩

/-- Genesis 33:13 (Pym 67, 2886). -/
def v2_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Resh, .Kaf, .Yod, .MemFinal],
    [.Vav, .He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Bet, .Qof, .Resh],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Dalet, .Pe, .Qof, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Mem, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.He, .Tsadi, .Alef, .NunFinal]
  ]
theorem v2_173_pair : verseCount .Hebrew v2_173 = 67 ∧ verseTotal .Hebrew v2_173 = 2886 := ⟨rfl, rfl⟩

/-- Genesis 33:14 (Pym 79, 3921). -/
def v2_174 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Bet, .Resh],
    [.Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Tav, .Nun, .He, .Lamed, .He],
    [.Lamed, .Alef, .Tet, .Yod],
    [.Lamed, .Resh, .Gimel, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Lamed, .Resh, .Gimel, .Lamed],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Ayin, .Yod, .Resh, .He]
  ]
theorem v2_174_pair : verseCount .Hebrew v2_174 = 79 ∧ verseTotal .Hebrew v2_174 = 3921 := ⟨rfl, rfl⟩

/-- Genesis 33:15 (Pym 54, 2781). -/
def v2_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tsadi, .Yod, .Gimel, .He],
    [.Nun, .Alef],
    [.Ayin, .Mem, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v2_175_pair : verseCount .Hebrew v2_175 = 54 ∧ verseTotal .Hebrew v2_175 = 2781 := ⟨rfl, rfl⟩

/-- Genesis 33:16 (Pym 25, 1614). -/
def v2_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Dalet, .Resh, .Kaf, .Vav],
    [.Shin, .Ayin, .Yod, .Resh, .He]
  ]
theorem v2_176_pair : verseCount .Hebrew v2_176 = 25 ∧ verseTotal .Hebrew v2_176 = 1614 := ⟨rfl, rfl⟩

/-- Genesis 33:17 (Pym 52, 3949). -/
def v2_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Samekh, .Ayin],
    [.Samekh, .Kaf, .Tav, .He],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Vav, .Lamed, .Mem, .Qof, .Nun, .He, .Vav],
    [.Ayin, .Shin, .He],
    [.Samekh, .Kaf, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Samekh, .Kaf, .Vav, .Tav]
  ]
theorem v2_177_pair : verseCount .Hebrew v2_177 = 52 ∧ verseTotal .Hebrew v2_177 = 3949 := ⟨rfl, rfl⟩

/-- Genesis 33:18 (Pym 52, 3521). -/
def v2_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Lamed, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.Shin, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Bet, .Alef, .Vav],
    [.Mem, .Pe, .Dalet, .NunFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Het, .NunFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v2_178_pair : verseCount .Hebrew v2_178 = 52 ∧ verseTotal .Hebrew v2_178 = 3521 := ⟨rfl, rfl⟩

/-- Genesis 33:19 (Pym 51, 3581). -/
def v2_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .NunFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .He],
    [.Shin, .MemFinal],
    [.Alef, .He, .Lamed, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Bet, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .Mem, .Alef, .He],
    [.Qof, .Shin, .Yod, .Tet, .He]
  ]
theorem v2_179_pair : verseCount .Hebrew v2_179 = 51 ∧ verseTotal .Hebrew v2_179 = 3581 := ⟨rfl, rfl⟩

/-- Genesis 33:20 (Pym 28, 1476). -/
def v2_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Bet],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_180_pair : verseCount .Hebrew v2_180 = 28 ∧ verseTotal .Hebrew v2_180 = 1476 := ⟨rfl, rfl⟩

/-- Genesis 34:1 (Pym 39, 3159). -/
def v2_181 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Dalet, .Yod, .Nun, .He],
    [.Bet, .Tav],
    [.Lamed, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Bet, .Nun, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_181_pair : verseCount .Hebrew v2_181 = 39 ∧ verseTotal .Hebrew v2_181 = 3159 := ⟨rfl, rfl⟩

/-- Genesis 34:2 (Pym 48, 3390). -/
def v2_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav, .He],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Vav, .Resh],
    [.He, .Het, .Vav, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Ayin, .Nun, .He]
  ]
theorem v2_182_pair : verseCount .Hebrew v2_182 = 48 ∧ verseTotal .Hebrew v2_182 = 3390 := ⟨rfl, rfl⟩

/-- Genesis 34:3 (Pym 44, 3032). -/
def v2_183 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Dalet, .Bet, .Qof],
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .Dalet, .Yod, .Nun, .He],
    [.Bet, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Alef, .He, .Bet],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.He, .Nun, .Ayin, .Resh]
  ]
theorem v2_183_pair : verseCount .Hebrew v2_183 = 44 ∧ verseTotal .Hebrew v2_183 = 3032 := ⟨rfl, rfl⟩

/-- Genesis 34:4 (Pym 41, 2544). -/
def v2_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Het],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v2_184_pair : verseCount .Hebrew v2_184 = 41 ∧ verseTotal .Hebrew v2_184 = 2544 := ⟨rfl, rfl⟩

/-- Genesis 34:5 (Pym 55, 3382). -/
def v2_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Mem, .Ayin],
    [.Kaf, .Yod],
    [.Tet, .Mem, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Yod, .Nun, .He],
    [.Bet, .Tav, .Vav],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.He, .Yod, .Vav],
    [.Alef, .Tav],
    [.Mem, .Qof, .Nun, .He, .Vav],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .He, .Het, .Resh, .Shin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .MemFinal]
  ]
theorem v2_185_pair : verseCount .Hebrew v2_185 = 55 ∧ verseTotal .Hebrew v2_185 = 3382 := ⟨rfl, rfl⟩

/-- Genesis 34:6 (Pym 27, 1590). -/
def v2_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Bet, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_186_pair : verseCount .Hebrew v2_186 = 27 ∧ verseTotal .Hebrew v2_186 = 1590 := ⟨rfl, rfl⟩

/-- Genesis 34:7 (Pym 81, 5331). -/
def v2_187 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Dalet, .He],
    [.Kaf, .Shin, .Mem, .Ayin, .MemFinal],
    [.Vav, .Yod, .Tav, .Ayin, .Tsadi, .Bet, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Lamed, .He],
    [.Ayin, .Shin, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Bet, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v2_187_pair : verseCount .Hebrew v2_187 = 81 ∧ verseTotal .Hebrew v2_187 = 5331 := ⟨rfl, rfl⟩

/-- Genesis 34:8 (Pym 49, 4208). -/
def v2_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Shin, .Qof, .He],
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .Bet, .Tav, .Kaf, .MemFinal],
    [.Tav, .Nun, .Vav],
    [.Nun, .Alef],
    [.Alef, .Tav, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v2_188_pair : verseCount .Hebrew v2_188 = 49 ∧ verseTotal .Hebrew v2_188 = 4208 := ⟨rfl, rfl⟩

/-- Genesis 34:9 (Pym 40, 4325). -/
def v2_189 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Het, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Bet, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Tav, .Qof, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_189_pair : verseCount .Hebrew v2_189 = 40 ∧ verseTotal .Hebrew v2_189 = 4325 := ⟨rfl, rfl⟩

/-- Genesis 34:10 (Pym 41, 2756). -/
def v2_190 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .Vav],
    [.Tav, .Shin, .Bet, .Vav],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Vav, .Samekh, .Het, .Resh, .Vav, .He],
    [.Vav, .He, .Alef, .Het, .Zayin, .Vav],
    [.Bet, .He]
  ]
theorem v2_190_pair : verseCount .Hebrew v2_190 = 41 ∧ verseTotal .Hebrew v2_190 = 2756 := ⟨rfl, rfl⟩

/-- Genesis 34:11 (Pym 49, 2765). -/
def v2_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Het, .Yod, .He],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav, .NunFinal]
  ]
theorem v2_191_pair : verseCount .Hebrew v2_191 = 49 ∧ verseTotal .Hebrew v2_191 = 2765 := ⟨rfl, rfl⟩

/-- Genesis 34:12 (Pym 50, 4344). -/
def v2_192 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Mem, .He, .Resh],
    [.Vav, .Mem, .Tav, .NunFinal],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Tav, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v2_192_pair : verseCount .Hebrew v2_192 = 50 ∧ verseTotal .Hebrew v2_192 = 4344 := ⟨rfl, rfl⟩

/-- Genesis 34:13 (Pym 55, 3812). -/
def v2_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Mem, .Resh, .Mem, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tet, .Mem, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Yod, .Nun, .He],
    [.Alef, .Het, .Tav, .MemFinal]
  ]
theorem v2_193_pair : verseCount .Hebrew v2_193 = 55 ∧ verseTotal .Hebrew v2_193 = 3812 := ⟨rfl, rfl⟩

/-- Genesis 34:14 (Pym 64, 4820). -/
def v2_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Het, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Ayin, .Resh, .Lamed, .He],
    [.Kaf, .Yod],
    [.Het, .Resh, .Pe, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Nun, .Vav]
  ]
theorem v2_194_pair : verseCount .Hebrew v2_194 = 64 ∧ verseTotal .Hebrew v2_194 = 4820 := ⟨rfl, rfl⟩

/-- Genesis 34:15 (Pym 35, 2028). -/
def v2_195 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Nun, .Alef, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .MemFinal],
    [.Tav, .He, .Yod, .Vav],
    [.Kaf, .Mem, .Nun, .Vav],
    [.Lamed, .He, .Mem, .Lamed],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh]
  ]
theorem v2_195_pair : verseCount .Hebrew v2_195 = 35 ∧ verseTotal .Hebrew v2_195 = 2028 := ⟨rfl, rfl⟩

/-- Genesis 34:16 (Pym 53, 3769). -/
def v2_196 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Nun, .Qof, .Het],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Nun, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v2_196_pair : verseCount .Hebrew v2_196 = 53 ∧ verseTotal .Hebrew v2_196 = 3769 := ⟨rfl, rfl⟩

/-- Genesis 34:17 (Pym 38, 2278). -/
def v2_197 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .He, .Mem, .Vav, .Lamed],
    [.Vav, .Lamed, .Qof, .Het, .Nun, .Vav],
    [.Alef, .Tav],
    [.Bet, .Tav, .Nun, .Vav],
    [.Vav, .He, .Lamed, .Kaf, .Nun, .Vav]
  ]
theorem v2_197_pair : verseCount .Hebrew v2_197 = 38 ∧ verseTotal .Hebrew v2_197 = 2278 := ⟨rfl, rfl⟩

/-- Genesis 34:18 (Pym 36, 1514). -/
def v2_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Tet, .Bet, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Het, .Mem, .Vav, .Resh],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Vav, .Resh]
  ]
theorem v2_198_pair : verseCount .Hebrew v2_198 = 36 ∧ verseTotal .Hebrew v2_198 = 1514 := ⟨rfl, rfl⟩

/-- Genesis 34:19 (Pym 49, 2997). -/
def v2_199 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Resh],
    [.He, .Nun, .Ayin, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Bet, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Kaf, .Bet, .Dalet],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v2_199_pair : verseCount .Hebrew v2_199 = 49 ∧ verseTotal .Hebrew v2_199 = 2997 := ⟨rfl, rfl⟩

/-- Genesis 34:20 (Pym 44, 2829). -/
def v2_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Het, .Mem, .Vav, .Resh],
    [.Vav, .Shin, .Kaf, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_200_pair : verseCount .Hebrew v2_200 = 44 ∧ verseTotal .Hebrew v2_200 = 2829 := ⟨rfl, rfl⟩

/-- Genesis 34:21 (Pym 93, 7000). -/
def v2_201 : VerseOf .Hebrew := [
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Samekh, .Het, .Resh, .Vav],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .He],
    [.Resh, .Het, .Bet, .Tav],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Tav, .MemFinal],
    [.Nun, .Qof, .Het],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v2_201_pair : verseCount .Hebrew v2_201 = 93 ∧ verseTotal .Hebrew v2_201 = 7000 := ⟨rfl, rfl⟩

/-- Genesis 34:22 (Pym 62, 4315). -/
def v2_202 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Yod, .Alef, .Tav, .Vav],
    [.Lamed, .Nun, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Bet, .He, .Mem, .Vav, .Lamed],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Nun, .Mem, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_202_pair : verseCount .Hebrew v2_202 = 62 ∧ verseTotal .Hebrew v2_202 = 4315 := ⟨rfl, rfl⟩

/-- Genesis 34:23 (Pym 47, 2546). -/
def v2_203 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Nun, .He, .MemFinal],
    [.Vav, .Qof, .Nun, .Yod, .Nun, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .He, .Mem, .Tav, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Lamed, .Nun, .Vav],
    [.He, .MemFinal],
    [.Alef, .KafFinal],
    [.Nun, .Alef, .Vav, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Tav, .Nun, .Vav]
  ]
theorem v2_203_pair : verseCount .Hebrew v2_203 = 47 ∧ verseTotal .Hebrew v2_203 = 2546 := ⟨rfl, rfl⟩

/-- Genesis 34:24 (Pym 57, 3575). -/
def v2_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Het, .Mem, .Vav, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.Shin, .Ayin, .Resh],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.Shin, .Ayin, .Resh],
    [.Ayin, .Yod, .Resh, .Vav]
  ]
theorem v2_204_pair : verseCount .Hebrew v2_204 = 57 ∧ verseTotal .Hebrew v2_204 = 3575 := ⟨rfl, rfl⟩

/-- Genesis 34:25 (Pym 88, 4083). -/
def v2_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Bet, .He, .Yod, .Vav, .Tav, .MemFinal],
    [.Kaf, .Alef, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Vav, .Yod],
    [.Alef, .Het, .Yod],
    [.Dalet, .Yod, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Tet, .Het],
    [.Vav, .Yod, .He, .Resh, .Gimel, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh]
  ]
theorem v2_205_pair : verseCount .Hebrew v2_205 = 88 ∧ verseTotal .Hebrew v2_205 = 4083 := ⟨rfl, rfl⟩

/-- Genesis 34:26 (Pym 49, 3555). -/
def v2_206 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.He, .Resh, .Gimel, .Vav],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Yod, .Nun, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v2_206_pair : verseCount .Hebrew v2_206 = 49 ∧ verseTotal .Hebrew v2_206 = 3555 := ⟨rfl, rfl⟩

/-- Genesis 34:27 (Pym 39, 1804). -/
def v2_207 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.He, .Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Zayin, .Vav],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tet, .Mem, .Alef, .Vav],
    [.Alef, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v2_207_pair : verseCount .Hebrew v2_207 = 39 ∧ verseTotal .Hebrew v2_207 = 1804 := ⟨rfl, rfl⟩

/-- Genesis 34:28 (Pym 46, 4594). -/
def v2_208 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Qof, .Resh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Lamed, .Qof, .Het, .Vav]
  ]
theorem v2_208_pair : verseCount .Hebrew v2_208 = 46 ∧ verseTotal .Hebrew v2_208 = 4594 := ⟨rfl, rfl⟩

/-- Genesis 34:29 (Pym 45, 3654). -/
def v2_209 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tet, .Pe, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Vav, .Yod, .Bet, .Zayin, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav]
  ]
theorem v2_209_pair : verseCount .Hebrew v2_209 = 45 ∧ verseTotal .Hebrew v2_209 = 3654 := ⟨rfl, rfl⟩

/-- Genesis 34:30 (Pym 99, 6291). -/
def v2_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Lamed, .Vav, .Yod],
    [.Ayin, .Kaf, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Lamed, .He, .Bet, .Alef, .Yod, .Shin, .Nun, .Yod],
    [.Bet, .Yod, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Bet, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Mem, .Tav, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .He, .Kaf, .Vav, .Nun, .Yod],
    [.Vav, .Nun, .Shin, .Mem, .Dalet, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Tav, .Yod]
  ]
theorem v2_210_pair : verseCount .Hebrew v2_210 = 99 ∧ verseTotal .Hebrew v2_210 = 6291 := ⟨rfl, rfl⟩

/-- Genesis 34:31 (Pym 24, 1613). -/
def v2_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Kaf, .Zayin, .Vav, .Nun, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .Het, .Vav, .Tav, .Nun, .Vav]
  ]
theorem v2_211_pair : verseCount .Hebrew v2_211 = 24 ∧ verseTotal .Hebrew v2_211 = 1613 := ⟨rfl, rfl⟩

/-- Genesis 35:1 (Pym 70, 3886). -/
def v2_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Qof, .Vav, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Alef, .Lamed],
    [.He, .Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Bet, .Resh, .Het, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Het, .Yod, .KafFinal]
  ]
theorem v2_212_pair : verseCount .Hebrew v2_212 = 70 ∧ verseTotal .Hebrew v2_212 = 3886 := ⟨rfl, rfl⟩

/-- Genesis 35:2 (Pym 68, 4784). -/
def v2_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.He, .Samekh, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Nun, .Kaf, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Kaf, .Kaf, .MemFinal],
    [.Vav, .He, .Tet, .He, .Resh, .Vav],
    [.Vav, .He, .Het, .Lamed, .Yod, .Pe, .Vav],
    [.Shin, .Mem, .Lamed, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_213_pair : verseCount .Hebrew v2_213 = 68 ∧ verseTotal .Hebrew v2_213 = 4784 := ⟨rfl, rfl⟩

/-- Genesis 35:3 (Pym 65, 4297). -/
def v2_214 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Vav, .Mem, .He],
    [.Vav, .Nun, .Ayin, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Alef, .Lamed],
    [.He, .Ayin, .Nun, .He],
    [.Alef, .Tav, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .Tav, .Yod],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Tav, .Yod]
  ]
theorem v2_214_pair : verseCount .Hebrew v2_214 = 65 ∧ verseTotal .Hebrew v2_214 = 4297 := ⟨rfl, rfl⟩

/-- Genesis 35:4 (Pym 76, 5747). -/
def v2_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Nun, .Kaf, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Zayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tet, .Mem, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .MemFinal],
    [.Shin, .Kaf, .MemFinal]
  ]
theorem v2_215_pair : verseCount .Hebrew v2_215 = 76 ∧ verseTotal .Hebrew v2_215 = 5747 := ⟨rfl, rfl⟩

/-- Genesis 35:5 (Pym 53, 3322). -/
def v2_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Het, .Tav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_216_pair : verseCount .Hebrew v2_216 = 53 ∧ verseTotal .Hebrew v2_216 = 3322 := ⟨rfl, rfl⟩

/-- Genesis 35:6 (Pym 46, 2488). -/
def v2_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Vav, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav]
  ]
theorem v2_217_pair : verseCount .Hebrew v2_217 = 46 ∧ verseTotal .Hebrew v2_217 = 2488 := ⟨rfl, rfl⟩

/-- Genesis 35:7 (Pym 58, 2492). -/
def v2_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Nun, .Gimel, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Bet, .Resh, .Het, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v2_218_pair : verseCount .Hebrew v2_218 = 58 ∧ verseTotal .Hebrew v2_218 = 2492 := ⟨rfl, rfl⟩

/-- Genesis 35:8 (Pym 56, 6071). -/
def v2_219 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Tav],
    [.Dalet, .Bet, .Resh, .He],
    [.Mem, .Yod, .Nun, .Qof, .Tav],
    [.Resh, .Bet, .Qof, .He],
    [.Vav, .Tav, .Qof, .Bet, .Resh],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Alef, .Lamed, .Vav, .NunFinal],
    [.Bet, .Kaf, .Vav, .Tav]
  ]
theorem v2_219_pair : verseCount .Hebrew v2_219 = 56 ∧ verseTotal .Hebrew v2_219 = 6071 := ⟨rfl, rfl⟩

/-- Genesis 35:9 (Pym 37, 1667). -/
def v2_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Bet, .Alef, .Vav],
    [.Mem, .Pe, .Dalet, .NunFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_220_pair : verseCount .Hebrew v2_220 = 37 ∧ verseTotal .Hebrew v2_220 = 1667 := ⟨rfl, rfl⟩

/-- Genesis 35:10 (Pym 66, 4492). -/
def v2_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Mem, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_221_pair : verseCount .Hebrew v2_221 = 66 ∧ verseTotal .Hebrew v2_221 = 4492 := ⟨rfl, rfl⟩

/-- Genesis 35:11 (Pym 61, 2083). -/
def v2_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Pe, .Resh, .He],
    [.Vav, .Resh, .Bet, .He],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Qof, .He, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Mem, .Het, .Lamed, .Tsadi, .Yod, .KafFinal],
    [.Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v2_222_pair : verseCount .Hebrew v2_222 = 61 ∧ verseTotal .Hebrew v2_222 = 2083 := ⟨rfl, rfl⟩

/-- Genesis 35:12 (Pym 53, 4862). -/
def v2_223 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .Nun, .Nun, .He],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_223_pair : verseCount .Hebrew v2_223 = 53 ∧ verseTotal .Hebrew v2_223 = 4862 := ⟨rfl, rfl⟩

/-- Genesis 35:13 (Pym 28, 1660). -/
def v2_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_224_pair : verseCount .Hebrew v2_224 = 28 ∧ verseTotal .Hebrew v2_224 = 1660 := ⟨rfl, rfl⟩

/-- Genesis 35:14 (Pym 55, 3366). -/
def v2_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Bet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Tsadi, .Bet, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Mem, .Tsadi, .Bet, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .Samekh, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Nun, .Samekh, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Ayin, .Lamed, .Yod, .He],
    [.Shin, .Mem, .NunFinal]
  ]
theorem v2_225_pair : verseCount .Hebrew v2_225 = 55 ∧ verseTotal .Hebrew v2_225 = 3366 := ⟨rfl, rfl⟩

/-- Genesis 35:15 (Pym 39, 3414). -/
def v2_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed]
  ]
theorem v2_226_pair : verseCount .Hebrew v2_226 = 39 ∧ verseTotal .Hebrew v2_226 = 3414 := ⟨rfl, rfl⟩

/-- Genesis 35:16 (Pym 51, 4314). -/
def v2_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Bet, .Resh, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Pe, .Resh, .Tav, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Resh, .Het, .Lamed],
    [.Vav, .Tav, .Qof, .Shin],
    [.Bet, .Lamed, .Dalet, .Tav, .He]
  ]
theorem v2_227_pair : verseCount .Hebrew v2_227 = 51 ∧ verseTotal .Hebrew v2_227 = 4314 := ⟨rfl, rfl⟩

/-- Genesis 35:17 (Pym 45, 3294). -/
def v2_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Qof, .Shin, .Tav, .He],
    [.Bet, .Lamed, .Dalet, .Tav, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Mem, .Yod, .Lamed, .Dalet, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Zayin, .He],
    [.Lamed, .KafFinal],
    [.Bet, .NunFinal]
  ]
theorem v2_228_pair : verseCount .Hebrew v2_228 = 45 ∧ verseTotal .Hebrew v2_228 = 3294 := ⟨rfl, rfl⟩

/-- Genesis 35:18 (Pym 47, 3130). -/
def v2_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Tsadi, .Alef, .Tav],
    [.Nun, .Pe, .Shin, .He],
    [.Kaf, .Yod],
    [.Mem, .Tav, .He],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal]
  ]
theorem v2_229_pair : verseCount .Hebrew v2_229 = 47 ∧ verseTotal .Hebrew v2_229 = 3130 := ⟨rfl, rfl⟩

/-- Genesis 35:19 (Pym 30, 3206). -/
def v2_230 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Tav],
    [.Resh, .Het, .Lamed],
    [.Vav, .Tav, .Qof, .Bet, .Resh],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Pe, .Resh, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v2_230_pair : verseCount .Hebrew v2_230 = 30 ∧ verseTotal .Hebrew v2_230 = 3206 := ⟨rfl, rfl⟩

/-- Genesis 35:20 (Pym 39, 2853). -/
def v2_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Bet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Tsadi, .Bet, .He],
    [.Ayin, .Lamed],
    [.Qof, .Bet, .Resh, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Tsadi, .Bet, .Tav],
    [.Qof, .Bet, .Resh, .Tav],
    [.Resh, .Het, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v2_231_pair : verseCount .Hebrew v2_231 = 39 ∧ verseTotal .Hebrew v2_231 = 2853 := ⟨rfl, rfl⟩

/-- Genesis 35:21 (Pym 29, 1215). -/
def v2_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tet],
    [.Alef, .He, .Lamed, .He],
    [.Mem, .He, .Lamed, .Alef, .He],
    [.Lamed, .Mem, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Dalet, .Resh]
  ]
theorem v2_232_pair : verseCount .Hebrew v2_232 = 29 ∧ verseTotal .Hebrew v2_232 = 1215 := ⟨rfl, rfl⟩

/-- Genesis 35:22 (Pym 79, 5020). -/
def v2_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Kaf, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Bet, .Lamed, .He, .He],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_233_pair : verseCount .Hebrew v2_233 = 79 ∧ verseTotal .Hebrew v2_233 = 5020 := ⟨rfl, rfl⟩

/-- Genesis 35:23 (Pym 47, 2264). -/
def v2_234 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Alef, .He],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Vav, .Yod],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Zayin, .Bet, .Vav, .Lamed, .NunFinal]
  ]
theorem v2_234_pair : verseCount .Hebrew v2_234 = 47 ∧ verseTotal .Hebrew v2_234 = 2264 := ⟨rfl, rfl⟩

/-- Genesis 35:24 (Pym 16, 614). -/
def v2_235 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Resh, .Het, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v2_235_pair : verseCount .Hebrew v2_235 = 16 ∧ verseTotal .Hebrew v2_235 = 614 := ⟨rfl, rfl⟩

/-- Genesis 35:25 (Pym 23, 1766). -/
def v2_236 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Lamed, .He, .He],
    [.Shin, .Pe, .Het, .Tav],
    [.Resh, .Het, .Lamed],
    [.Dalet, .NunFinal],
    [.Vav, .Nun, .Pe, .Tav, .Lamed, .Yod]
  ]
theorem v2_236_pair : verseCount .Hebrew v2_236 = 23 ∧ verseTotal .Hebrew v2_236 = 1766 := ⟨rfl, rfl⟩

/-- Genesis 35:26 (Pym 46, 2766). -/
def v2_237 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Zayin, .Lamed, .Pe, .He],
    [.Shin, .Pe, .Het, .Tav],
    [.Lamed, .Alef, .He],
    [.Gimel, .Dalet],
    [.Vav, .Alef, .Shin, .Resh],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Bet, .Pe, .Dalet, .NunFinal],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v2_237_pair : verseCount .Hebrew v2_237 = 46 ∧ verseTotal .Hebrew v2_237 = 2766 := ⟨rfl, rfl⟩

/-- Genesis 35:27 (Pym 56, 3512). -/
def v2_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Bet, .Yod, .Vav],
    [.Mem, .Mem, .Resh, .Alef],
    [.Qof, .Resh, .Yod, .Tav],
    [.He, .Alef, .Resh, .Bet, .Ayin],
    [.He, .Vav, .Alef],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Resh],
    [.Shin, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Het, .Qof]
  ]
theorem v2_238_pair : verseCount .Hebrew v2_238 = 56 ∧ verseTotal .Hebrew v2_238 = 3512 := ⟨rfl, rfl⟩

/-- Genesis 35:28 (Pym 27, 1902). -/
def v2_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Yod, .Mem, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v2_239_pair : verseCount .Hebrew v2_239 = 27 ∧ verseTotal .Hebrew v2_239 = 1902 := ⟨rfl, rfl⟩

/-- Genesis 35:29 (Pym 56, 3071). -/
def v2_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Vav, .Ayin],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .Vav],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Nun, .Yod, .Vav]
  ]
theorem v2_240_pair : verseCount .Hebrew v2_240 = 56 ∧ verseTotal .Hebrew v2_240 = 3071 := ⟨rfl, rfl⟩

/-- Genesis 36:1 (Pym 19, 1321). -/
def v2_241 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tav, .Lamed, .Dalet, .Vav, .Tav],
    [.Ayin, .Shin, .Vav],
    [.He, .Vav, .Alef],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v2_241_pair : verseCount .Hebrew v2_241 = 19 ∧ verseTotal .Hebrew v2_241 = 1321 := ⟨rfl, rfl⟩

/-- Genesis 36:2 (Pym 63, 5047). -/
def v2_242 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Nun, .Shin, .Yod, .Vav],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Dalet, .He],
    [.Bet, .Tav],
    [.Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Lamed, .Yod, .Bet, .Mem, .He],
    [.Bet, .Tav],
    [.Ayin, .Nun, .He],
    [.Bet, .Tav],
    [.Tsadi, .Bet, .Ayin, .Vav, .NunFinal],
    [.He, .Het, .Vav, .Yod]
  ]
theorem v2_242_pair : verseCount .Hebrew v2_242 = 63 ∧ verseTotal .Hebrew v2_242 = 5047 := ⟨rfl, rfl⟩

/-- Genesis 36:3 (Pym 24, 2885). -/
def v2_243 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Shin, .Mem, .Tav],
    [.Bet, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Alef, .Het, .Vav, .Tav],
    [.Nun, .Bet, .Yod, .Vav, .Tav]
  ]
theorem v2_243_pair : verseCount .Hebrew v2_243 = 24 ∧ verseTotal .Hebrew v2_243 = 2885 := ⟨rfl, rfl⟩

/-- Genesis 36:4 (Pym 34, 2959). -/
def v2_244 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Ayin, .Dalet, .He],
    [.Lamed, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.Vav, .Bet, .Shin, .Mem, .Tav],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed]
  ]
theorem v2_244_pair : verseCount .Hebrew v2_244 = 34 ∧ verseTotal .Hebrew v2_244 = 2959 := ⟨rfl, rfl⟩

/-- Genesis 36:5 (Pym 57, 3755). -/
def v2_245 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Lamed, .Yod, .Bet, .Mem, .He],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Yod, .Shin],
    [.Vav, .Alef, .Tav],
    [.Yod, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Het],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v2_245_pair : verseCount .Hebrew v2_245 = 57 ∧ verseTotal .Hebrew v2_245 = 3755 := ⟨rfl, rfl⟩

/-- Genesis 36:6 (Pym 105, 8798). -/
def v2_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Nun, .Shin, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Qof, .Nun, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .He, .Mem, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Qof, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Resh, .Kaf, .Shin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v2_246_pair : verseCount .Hebrew v2_246 = 105 ∧ verseTotal .Hebrew v2_246 = 8798 := ⟨rfl, rfl⟩

/-- Genesis 36:7 (Pym 54, 3882). -/
def v2_247 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Resh, .Kaf, .Vav, .Shin, .MemFinal],
    [.Resh, .Bet],
    [.Mem, .Shin, .Bet, .Tav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Gimel, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Mem, .Qof, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_247_pair : verseCount .Hebrew v2_247 = 54 ∧ verseTotal .Hebrew v2_247 = 3882 := ⟨rfl, rfl⟩

/-- Genesis 36:8 (Pym 24, 1920). -/
def v2_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Shin, .Vav],
    [.Bet, .He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Shin, .Vav],
    [.He, .Vav, .Alef],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v2_248_pair : verseCount .Hebrew v2_248 = 24 ∧ verseTotal .Hebrew v2_248 = 1920 := ⟨rfl, rfl⟩

/-- Genesis 36:9 (Pym 26, 2109). -/
def v2_249 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tav, .Lamed, .Dalet, .Vav, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh]
  ]
theorem v2_249_pair : verseCount .Hebrew v2_249 = 26 ∧ verseTotal .Hebrew v2_249 = 2109 := ⟨rfl, rfl⟩

/-- Genesis 36:10 (Pym 46, 4734). -/
def v2_250 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .He],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Bet, .Shin, .Mem, .Tav],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_250_pair : verseCount .Hebrew v2_250 = 46 ∧ verseTotal .Hebrew v2_250 = 4734 := ⟨rfl, rfl⟩

/-- Genesis 36:11 (Pym 33, 1832). -/
def v2_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.Tav, .Yod, .Mem, .NunFinal],
    [.Alef, .Vav, .Mem, .Resh],
    [.Tsadi, .Pe, .Vav],
    [.Vav, .Gimel, .Ayin, .Tav, .MemFinal],
    [.Vav, .Qof, .Nun, .Zayin]
  ]
theorem v2_251_pair : verseCount .Hebrew v2_251 = 33 ∧ verseTotal .Hebrew v2_251 = 1832 := ⟨rfl, rfl⟩

/-- Genesis 36:12 (Pym 56, 4488). -/
def v2_252 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Nun, .Ayin],
    [.He, .Yod, .Tav, .He],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin],
    [.Lamed, .Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Dalet, .He],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_252_pair : verseCount .Hebrew v2_252 = 56 ∧ verseTotal .Hebrew v2_252 = 4488 := ⟨rfl, rfl⟩

/-- Genesis 36:13 (Pym 45, 3431). -/
def v2_253 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed],
    [.Nun, .Het, .Tav],
    [.Vav, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Alef, .Lamed, .He],
    [.He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Shin, .Mem, .Tav],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_253_pair : verseCount .Hebrew v2_253 = 45 ∧ verseTotal .Hebrew v2_253 = 3431 := ⟨rfl, rfl⟩

/-- Genesis 36:14 (Pym 62, 5351). -/
def v2_254 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Lamed, .Yod, .Bet, .Mem, .He],
    [.Bet, .Tav],
    [.Ayin, .Nun, .He],
    [.Bet, .Tav],
    [.Tsadi, .Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Yod, .Shin],
    [.Vav, .Alef, .Tav],
    [.Yod, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Het]
  ]
theorem v2_254_pair : verseCount .Hebrew v2_254 = 62 ∧ verseTotal .Hebrew v2_254 = 5351 := ⟨rfl, rfl⟩

/-- Genesis 36:15 (Pym 59, 2943). -/
def v2_255 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Tav, .Yod, .Mem, .NunFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Alef, .Vav, .Mem, .Resh],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Tsadi, .Pe, .Vav],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Qof, .Nun, .Zayin]
  ]
theorem v2_255_pair : verseCount .Hebrew v2_255 = 59 ∧ verseTotal .Hebrew v2_255 = 2943 := ⟨rfl, rfl⟩

/-- Genesis 36:16 (Pym 53, 2224). -/
def v2_256 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Qof, .Resh, .Het],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Gimel, .Ayin, .Tav, .MemFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Dalet, .He]
  ]
theorem v2_256_pair : verseCount .Hebrew v2_256 = 53 ∧ verseTotal .Hebrew v2_256 = 2224 := ⟨rfl, rfl⟩

/-- Genesis 36:17 (Pym 82, 5108). -/
def v2_257 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Nun, .Het, .Tav],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Zayin, .Resh, .Het],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Shin, .Mem, .He],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Mem, .Zayin, .He],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Shin, .Mem, .Tav],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_257_pair : verseCount .Hebrew v2_257 = 82 ∧ verseTotal .Hebrew v2_257 = 5108 := ⟨rfl, rfl⟩

/-- Genesis 36:18 (Pym 69, 4329). -/
def v2_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Lamed, .Yod, .Bet, .Mem, .He],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Yod, .Ayin, .Vav, .Shin],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Yod, .Ayin, .Lamed, .MemFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Qof, .Resh, .Het],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Alef, .He, .Lamed, .Yod, .Bet, .Mem, .He],
    [.Bet, .Tav],
    [.Ayin, .Nun, .He],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_258_pair : verseCount .Hebrew v2_258 = 69 ∧ verseTotal .Hebrew v2_258 = 4329 := ⟨rfl, rfl⟩

/-- Genesis 36:19 (Pym 27, 751). -/
def v2_259 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod, .He, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v2_259_pair : verseCount .Hebrew v2_259 = 27 ∧ verseTotal .Hebrew v2_259 = 751 := ⟨rfl, rfl⟩

/-- Genesis 36:20 (Pym 41, 2313). -/
def v2_260 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Ayin, .Yod, .Resh],
    [.He, .Het, .Resh, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Vav, .Tet, .NunFinal],
    [.Vav, .Shin, .Vav, .Bet, .Lamed],
    [.Vav, .Tsadi, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Nun, .He]
  ]
theorem v2_260_pair : verseCount .Hebrew v2_260 = 41 ∧ verseTotal .Hebrew v2_260 = 2313 := ⟨rfl, rfl⟩

/-- Genesis 36:21 (Pym 41, 2405). -/
def v2_261 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Shin, .Vav, .NunFinal],
    [.Vav, .Alef, .Tsadi, .Resh],
    [.Vav, .Dalet, .Yod, .Shin, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.He, .Het, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v2_261_pair : verseCount .Hebrew v2_261 = 41 ∧ verseTotal .Hebrew v2_261 = 2405 := ⟨rfl, rfl⟩

/-- Genesis 36:22 (Pym 33, 1589). -/
def v2_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Tet, .NunFinal],
    [.Het, .Resh, .Yod],
    [.Vav, .He, .Yod, .Mem, .MemFinal],
    [.Vav, .Alef, .Het, .Vav, .Tav],
    [.Lamed, .Vav, .Tet, .NunFinal],
    [.Tav, .Mem, .Nun, .Ayin]
  ]
theorem v2_262_pair : verseCount .Hebrew v2_262 = 33 ∧ verseTotal .Hebrew v2_262 = 1589 := ⟨rfl, rfl⟩

/-- Genesis 36:23 (Pym 33, 1709). -/
def v2_263 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Vav, .Bet, .Lamed],
    [.Ayin, .Lamed, .Vav, .NunFinal],
    [.Vav, .Mem, .Nun, .Het, .Tav],
    [.Vav, .Ayin, .Yod, .Bet, .Lamed],
    [.Shin, .Pe, .Vav],
    [.Vav, .Alef, .Vav, .Nun, .MemFinal]
  ]
theorem v2_263_pair : verseCount .Hebrew v2_263 = 33 ∧ verseTotal .Hebrew v2_263 = 1709 := ⟨rfl, rfl⟩

/-- Genesis 36:24 (Pym 66, 3637). -/
def v2_264 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Alef, .Yod, .He],
    [.Vav, .Ayin, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Ayin, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.He, .Yod, .Mem, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Resh, .Ayin, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v2_264_pair : verseCount .Hebrew v2_264 = 66 ∧ verseTotal .Hebrew v2_264 = 3637 := ⟨rfl, rfl⟩

/-- Genesis 36:25 (Pym 26, 1209). -/
def v2_265 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Nun, .He],
    [.Dalet, .Shin, .NunFinal],
    [.Vav, .Alef, .He, .Lamed, .Yod, .Bet, .Mem, .He],
    [.Bet, .Tav],
    [.Ayin, .Nun, .He]
  ]
theorem v2_265_pair : verseCount .Hebrew v2_265 = 26 ∧ verseTotal .Hebrew v2_265 = 1209 := ⟨rfl, rfl⟩

/-- Genesis 36:26 (Pym 29, 1871). -/
def v2_266 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Yod, .Shin, .NunFinal],
    [.Het, .Mem, .Dalet, .NunFinal],
    [.Vav, .Alef, .Shin, .Bet, .NunFinal],
    [.Vav, .Yod, .Tav, .Resh, .NunFinal],
    [.Vav, .Kaf, .Resh, .NunFinal]
  ]
theorem v2_266_pair : verseCount .Hebrew v2_266 = 29 ∧ verseTotal .Hebrew v2_266 = 1871 := ⟨rfl, rfl⟩

/-- Genesis 36:27 (Pym 22, 841). -/
def v2_267 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Tsadi, .Resh],
    [.Bet, .Lamed, .He, .NunFinal],
    [.Vav, .Zayin, .Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Qof, .NunFinal]
  ]
theorem v2_267_pair : verseCount .Hebrew v2_267 = 22 ∧ verseTotal .Hebrew v2_267 = 841 := ⟨rfl, rfl⟩

/-- Genesis 36:28 (Pym 17, 885). -/
def v2_268 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Yod, .Shin, .NunFinal],
    [.Ayin, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Resh, .NunFinal]
  ]
theorem v2_268_pair : verseCount .Hebrew v2_268 = 17 ∧ verseTotal .Hebrew v2_268 = 885 := ⟨rfl, rfl⟩

/-- Genesis 36:29 (Pym 44, 1630). -/
def v2_269 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.He, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Lamed, .Vav, .Tet, .NunFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Shin, .Vav, .Bet, .Lamed],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Tsadi, .Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Ayin, .Nun, .He]
  ]
theorem v2_269_pair : verseCount .Hebrew v2_269 = 44 ∧ verseTotal .Hebrew v2_269 = 1630 := ⟨rfl, rfl⟩

/-- Genesis 36:30 (Pym 49, 2815). -/
def v2_270 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Dalet, .Shin, .NunFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Alef, .Tsadi, .Resh],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Dalet, .Yod, .Shin, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.He, .Het, .Resh, .Yod],
    [.Lamed, .Alef, .Lamed, .Pe, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Ayin, .Yod, .Resh]
  ]
theorem v2_270_pair : verseCount .Hebrew v2_270 = 49 ∧ verseTotal .Hebrew v2_270 = 2815 := ⟨rfl, rfl⟩

/-- Genesis 36:31 (Pym 44, 2111). -/
def v2_271 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_271_pair : verseCount .Hebrew v2_271 = 44 ∧ verseTotal .Hebrew v2_271 = 2111 := ⟨rfl, rfl⟩

/-- Genesis 36:32 (Pym 31, 1289). -/
def v2_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .Lamed, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Vav, .Shin, .MemFinal],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Dalet, .Nun, .He, .Bet, .He]
  ]
theorem v2_272_pair : verseCount .Hebrew v2_272 = 31 ∧ verseTotal .Hebrew v2_272 = 1289 := ⟨rfl, rfl⟩

/-- Genesis 36:33 (Pym 31, 2112). -/
def v2_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Lamed, .Ayin],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Yod, .Vav, .Bet, .Bet],
    [.Bet, .NunFinal],
    [.Zayin, .Resh, .Het],
    [.Mem, .Bet, .Tsadi, .Resh, .He]
  ]
theorem v2_273_pair : verseCount .Hebrew v2_273 = 31 ∧ verseTotal .Hebrew v2_273 = 2112 := ⟨rfl, rfl⟩

/-- Genesis 36:34 (Pym 31, 2600). -/
def v2_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Yod, .Vav, .Bet, .Bet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Het, .Shin, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.He, .Tav, .Yod, .Mem, .Nun, .Yod]
  ]
theorem v2_274_pair : verseCount .Hebrew v2_274 = 31 ∧ verseTotal .Hebrew v2_274 = 2600 := ⟨rfl, rfl⟩

/-- Genesis 36:35 (Pym 54, 3862). -/
def v2_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Het, .Shin, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.He, .Dalet, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Dalet, .Dalet],
    [.He, .Mem, .Kaf, .He],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Shin, .MemFinal],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Ayin, .Vav, .Yod, .Tav]
  ]
theorem v2_275_pair : verseCount .Hebrew v2_275 = 54 ∧ verseTotal .Hebrew v2_275 = 3862 := ⟨rfl, rfl⟩

/-- Genesis 36:36 (Pym 27, 2459). -/
def v2_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.He, .Dalet, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Shin, .Mem, .Lamed, .He],
    [.Mem, .Mem, .Shin, .Resh, .Qof, .He]
  ]
theorem v2_276_pair : verseCount .Hebrew v2_276 = 27 ∧ verseTotal .Hebrew v2_276 = 2459 := ⟨rfl, rfl⟩

/-- Genesis 36:37 (Pym 32, 3014). -/
def v2_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .Mem, .Lamed, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Resh, .Het, .Bet, .Vav, .Tav],
    [.He, .Nun, .He, .Resh]
  ]
theorem v2_277_pair : verseCount .Hebrew v2_277 = 32 ∧ verseTotal .Hebrew v2_277 = 3014 := ⟨rfl, rfl⟩

/-- Genesis 36:38 (Pym 31, 2283). -/
def v2_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Lamed],
    [.Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Bet, .Vav, .Resh]
  ]
theorem v2_278_pair : verseCount .Hebrew v2_278 = 31 ∧ verseTotal .Hebrew v2_278 = 2283 := ⟨rfl, rfl⟩

/-- Genesis 36:39 (Pym 67, 5214). -/
def v2_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.He, .Dalet, .Resh],
    [.Vav, .Shin, .MemFinal],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Pe, .Ayin, .Vav],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav, .Vav],
    [.Mem, .He, .Yod, .Tet, .Bet, .Alef, .Lamed],
    [.Bet, .Tav],
    [.Mem, .Tet, .Resh, .Dalet],
    [.Bet, .Tav],
    [.Mem, .Yod],
    [.Zayin, .He, .Bet]
  ]
theorem v2_279_pair : verseCount .Hebrew v2_279 = 67 ∧ verseTotal .Hebrew v2_279 = 5214 := ⟨rfl, rfl⟩

/-- Genesis 36:40 (Pym 57, 5453). -/
def v2_280 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Mem, .Qof, .Mem, .Tav, .MemFinal],
    [.Bet, .Shin, .Mem, .Tav, .MemFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Tav, .Mem, .Nun, .Ayin],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Ayin, .Lamed, .Vav, .He],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Yod, .Tav, .Tav]
  ]
theorem v2_280_pair : verseCount .Hebrew v2_280 = 57 ∧ verseTotal .Hebrew v2_280 = 5453 := ⟨rfl, rfl⟩

/-- Genesis 36:41 (Pym 26, 670). -/
def v2_281 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Alef, .He, .Lamed, .Yod, .Bet, .Mem, .He],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Pe, .Yod, .Nun, .NunFinal]
  ]
theorem v2_281_pair : verseCount .Hebrew v2_281 = 26 ∧ verseTotal .Hebrew v2_281 = 670 := ⟨rfl, rfl⟩

/-- Genesis 36:42 (Pym 23, 1340). -/
def v2_282 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Qof, .Nun, .Zayin],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Tav, .Yod, .Mem, .NunFinal],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Mem, .Bet, .Tsadi, .Resh]
  ]
theorem v2_282_pair : verseCount .Hebrew v2_282 = 23 ∧ verseTotal .Hebrew v2_282 = 1340 := ⟨rfl, rfl⟩

/-- Genesis 36:43 (Pym 58, 2869). -/
def v2_283 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Mem, .Gimel, .Dalet, .Yod, .Alef, .Lamed],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Mem, .Shin, .Bet, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v2_283_pair : verseCount .Hebrew v2_283 = 58 ∧ verseTotal .Hebrew v2_283 = 2869 := ⟨rfl, rfl⟩

/-- Genesis 37:1 (Pym 29, 1554). -/
def v2_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Gimel, .Vav, .Resh, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v2_284_pair : verseCount .Hebrew v2_284 = 29 ∧ verseTotal .Hebrew v2_284 = 1554 := ⟨rfl, rfl⟩

/-- Genesis 37:2 (Pym 101, 6631). -/
def v2_285 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Tav, .Lamed, .Dalet, .Vav, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.He, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Ayin, .Resh],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .He, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Zayin, .Lamed, .Pe, .He],
    [.Nun, .Shin, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Tav, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v2_285_pair : verseCount .Hebrew v2_285 = 101 ∧ verseTotal .Hebrew v2_285 = 6631 := ⟨rfl, rfl⟩

/-- Genesis 37:3 (Pym 50, 3084). -/
def v2_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .He, .Bet],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Kaf, .Tav, .Nun, .Tav],
    [.Pe, .Samekh, .Yod, .MemFinal]
  ]
theorem v2_286_pair : verseCount .Hebrew v2_286 = 50 ∧ verseTotal .Hebrew v2_286 = 3084 := ⟨rfl, rfl⟩

/-- Genesis 37:4 (Pym 53, 2361). -/
def v2_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Vav],
    [.Alef, .He, .Bet],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Nun, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_287_pair : verseCount .Hebrew v2_287 = 53 ∧ verseTotal .Hebrew v2_287 = 2361 := ⟨rfl, rfl⟩

/-- Genesis 37:5 (Pym 37, 1418). -/
def v2_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Vav, .Samekh, .Pe, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Nun, .Alef],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_288_pair : verseCount .Hebrew v2_288 = 37 ∧ verseTotal .Hebrew v2_288 = 1418 := ⟨rfl, rfl⟩

/-- Genesis 37:6 (Pym 32, 1905). -/
def v2_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.He, .Het, .Lamed, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .Mem, .Tav, .Yod]
  ]
theorem v2_289_pair : verseCount .Hebrew v2_289 = 32 ∧ verseTotal .Hebrew v2_289 = 1905 := ⟨rfl, rfl⟩

/-- Genesis 37:7 (Pym 78, 4918). -/
def v2_290 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Alef, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .He, .Nun, .He],
    [.Qof, .Mem, .He],
    [.Alef, .Lamed, .Mem, .Tav, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Tsadi, .Bet, .He],
    [.Vav, .He, .Nun, .He],
    [.Tav, .Samekh, .Bet, .Yod, .Nun, .He],
    [.Alef, .Lamed, .Mem, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Shin, .Tav, .Het, .Vav, .Yod, .NunFinal],
    [.Lamed, .Alef, .Lamed, .Mem, .Tav, .Yod]
  ]
theorem v2_290_pair : verseCount .Hebrew v2_290 = 78 ∧ verseTotal .Hebrew v2_290 = 4918 := ⟨rfl, rfl⟩

/-- Genesis 37:8 (Pym 69, 4248). -/
def v2_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tav, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Mem, .Shin, .Vav, .Lamed],
    [.Tav, .Mem, .Shin, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Vav, .Samekh, .Pe, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Nun, .Alef],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Het, .Lamed, .Mem, .Tav, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav]
  ]
theorem v2_291_pair : verseCount .Hebrew v2_291 = 69 ∧ verseTotal .Hebrew v2_291 = 4248 := ⟨rfl, rfl⟩

/-- Genesis 37:9 (Pym 83, 4725). -/
def v2_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Het, .Lamed, .Mem, .Tav, .Yod],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .He, .Nun, .He],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .He, .Yod, .Resh, .Het],
    [.Vav, .Alef, .Het, .Dalet],
    [.Ayin, .Shin, .Resh],
    [.Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Mem, .Shin, .Tav, .Het, .Vav, .Yod, .MemFinal],
    [.Lamed, .Yod]
  ]
theorem v2_292_pair : verseCount .Hebrew v2_292 = 83 ∧ verseTotal .Hebrew v2_292 = 4725 := ⟨rfl, rfl⟩

/-- Genesis 37:10 (Pym 86, 3948). -/
def v2_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Gimel, .Ayin, .Resh],
    [.Bet, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .He],
    [.He, .Het, .Lamed, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .Mem, .Tav],
    [.He, .Bet, .Vav, .Alef],
    [.Nun, .Bet, .Vav, .Alef],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Mem, .KafFinal],
    [.Vav, .Alef, .Het, .Yod, .KafFinal],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v2_293_pair : verseCount .Hebrew v2_293 = 86 ∧ verseTotal .Hebrew v2_293 = 3948 := ⟨rfl, rfl⟩

/-- Genesis 37:11 (Pym 26, 1383). -/
def v2_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Nun, .Alef, .Vav],
    [.Bet, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Bet, .Yod, .Vav],
    [.Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh]
  ]
theorem v2_294_pair : verseCount .Hebrew v2_294 = 26 ∧ verseTotal .Hebrew v2_294 = 1383 := ⟨rfl, rfl⟩

/-- Genesis 37:12 (Pym 28, 1765). -/
def v2_295 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Bet, .Shin, .Kaf, .MemFinal]
  ]
theorem v2_295_pair : verseCount .Hebrew v2_295 = 28 ∧ verseTotal .Hebrew v2_295 = 1765 := ⟨rfl, rfl⟩

/-- Genesis 37:13 (Pym 57, 2662). -/
def v2_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Bet, .Shin, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .He],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .KafFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v2_296_pair : verseCount .Hebrew v2_296 = 57 ∧ verseTotal .Hebrew v2_296 = 2662 := ⟨rfl, rfl⟩

/-- Genesis 37:14 (Pym 68, 4189). -/
def v2_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Nun, .Alef],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Shin, .Bet, .Nun, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .He, .Vav],
    [.Mem, .Ayin, .Mem, .Qof],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Kaf, .Mem, .He]
  ]
theorem v2_297_pair : verseCount .Hebrew v2_297 = 68 ∧ verseTotal .Hebrew v2_297 = 4189 := ⟨rfl, rfl⟩

/-- Genesis 37:15 (Pym 42, 3113). -/
def v2_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.Alef, .Yod, .Shin],
    [.Vav, .He, .Nun, .He],
    [.Tav, .Ayin, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .He, .Vav],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Tav, .Bet, .Qof, .Shin]
  ]
theorem v2_298_pair : verseCount .Hebrew v2_298 = 42 ∧ verseTotal .Hebrew v2_298 = 3113 := ⟨rfl, rfl⟩

/-- Genesis 37:16 (Pym 37, 1779). -/
def v2_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Bet, .Qof, .Shin],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Alef, .Yod, .Pe, .He],
    [.He, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_299_pair : verseCount .Hebrew v2_299 = 37 ∧ verseTotal .Hebrew v2_299 = 1779 := ⟨rfl, rfl⟩

/-- Genesis 37:17 (Pym 62, 3625). -/
def v2_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Nun, .Samekh, .Ayin, .Vav],
    [.Mem, .Zayin, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Nun, .Lamed, .Kaf, .He],
    [.Dalet, .Tav, .Yod, .Nun, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Het, .Resh],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .MemFinal],
    [.Bet, .Dalet, .Tav, .NunFinal]
  ]
theorem v2_300_pair : verseCount .Hebrew v2_300 = 62 ∧ verseTotal .Hebrew v2_300 = 3625 := ⟨rfl, rfl⟩

/-- Genesis 37:18 (Pym 42, 3053). -/
def v2_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Resh, .Het, .Qof],
    [.Vav, .Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Vav]
  ]
theorem v2_301_pair : verseCount .Hebrew v2_301 = 42 ∧ verseTotal .Hebrew v2_301 = 3053 := ⟨rfl, rfl⟩

/-- Genesis 37:19 (Pym 33, 1331). -/
def v2_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Bet, .Ayin, .Lamed],
    [.He, .Het, .Lamed, .Mem, .Vav, .Tav],
    [.He, .Lamed, .Zayin, .He],
    [.Bet, .Alef]
  ]
theorem v2_302_pair : verseCount .Hebrew v2_302 = 33 ∧ verseTotal .Hebrew v2_302 = 1331 := ⟨rfl, rfl⟩

/-- Genesis 37:20 (Pym 65, 3752). -/
def v2_303 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .He, .Resh, .Gimel, .He, .Vav],
    [.Vav, .Nun, .Shin, .Lamed, .Kaf, .He, .Vav],
    [.Bet, .Alef, .Het, .Dalet],
    [.He, .Bet, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .Nun, .Vav],
    [.Het, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Alef, .Kaf, .Lamed, .Tav, .He, .Vav],
    [.Vav, .Nun, .Resh, .Alef, .He],
    [.Mem, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Het, .Lamed, .Mem, .Tav, .Yod, .Vav]
  ]
theorem v2_303_pair : verseCount .Hebrew v2_303 = 65 ∧ verseTotal .Hebrew v2_303 = 3752 := ⟨rfl, rfl⟩

/-- Genesis 37:21 (Pym 34, 1770). -/
def v2_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Lamed, .He, .Vav],
    [.Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Nun, .Vav],
    [.Nun, .Pe, .Shin]
  ]
theorem v2_304_pair : verseCount .Hebrew v2_304 = 34 ∧ verseTotal .Hebrew v2_304 = 1770 := ⟨rfl, rfl⟩

/-- Genesis 37:22 (Pym 88, 5293). -/
def v2_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Pe, .Kaf, .Vav],
    [.Dalet, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Vav, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Het, .Vav],
    [.Bet, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav, .Vav],
    [.Mem, .Yod, .Dalet, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v2_305_pair : verseCount .Hebrew v2_305 = 88 ∧ verseTotal .Hebrew v2_305 = 5293 := ⟨rfl, rfl⟩

/-- Genesis 37:23 (Pym 58, 5105). -/
def v2_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Shin, .Yod, .Tet, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Tav, .Nun, .Tav, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Tav, .Nun, .Tav],
    [.He, .Pe, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v2_306_pair : verseCount .Hebrew v2_306 = 58 ∧ verseTotal .Hebrew v2_306 = 5105 := ⟨rfl, rfl⟩

/-- Genesis 37:24 (Pym 34, 1804). -/
def v2_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .He, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Bet, .Resh, .He],
    [.Vav, .He, .Bet, .Vav, .Resh],
    [.Resh, .Qof],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v2_307_pair : verseCount .Hebrew v2_307 = 34 ∧ verseTotal .Hebrew v2_307 = 1804 := ⟨rfl, rfl⟩

/-- Genesis 37:25 (Pym 93, 4653). -/
def v2_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Resh, .Het, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed, .Yod, .MemFinal],
    [.Bet, .Alef, .He],
    [.Mem, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Gimel, .Mem, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Nun, .Kaf, .Alef, .Tav],
    [.Vav, .Tsadi, .Resh, .Yod],
    [.Vav, .Lamed, .Tet],
    [.He, .Vav, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .He, .Vav, .Resh, .Yod, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He]
  ]
theorem v2_308_pair : verseCount .Hebrew v2_308 = 93 ∧ verseTotal .Hebrew v2_308 = 4653 := ⟨rfl, rfl⟩

/-- Genesis 37:26 (Pym 45, 1917). -/
def v2_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Mem, .He],
    [.Bet, .Tsadi, .Ayin],
    [.Kaf, .Yod],
    [.Nun, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Samekh, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav]
  ]
theorem v2_309_pair : verseCount .Hebrew v2_309 = 45 ∧ verseTotal .Hebrew v2_309 = 1917 := ⟨rfl, rfl⟩

/-- Genesis 37:27 (Pym 56, 2621). -/
def v2_310 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Mem, .Kaf, .Resh, .Nun, .Vav],
    [.Lamed, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Bet, .Shin, .Resh, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v2_310_pair : verseCount .Hebrew v2_310 = 56 ∧ verseTotal .Hebrew v2_310 = 2621 := ⟨rfl, rfl⟩

/-- Genesis 37:28 (Pym 93, 5660). -/
def v2_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Dalet, .Yod, .Nun, .Yod, .MemFinal],
    [.Samekh, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Shin, .Kaf, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Mem, .Kaf, .Resh, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed, .Yod, .MemFinal],
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He]
  ]
theorem v2_311_pair : verseCount .Hebrew v2_311 = 93 ∧ verseTotal .Hebrew v2_311 = 5660 := ⟨rfl, rfl⟩

/-- Genesis 37:29 (Pym 42, 2126). -/
def v2_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Bet, .Vav, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav]
  ]
theorem v2_312_pair : verseCount .Hebrew v2_312 = 42 ∧ verseTotal .Hebrew v2_312 = 2126 := ⟨rfl, rfl⟩

/-- Genesis 37:30 (Pym 36, 984). -/
def v2_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Yod, .Lamed, .Dalet],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Bet, .Alef]
  ]
theorem v2_313_pair : verseCount .Hebrew v2_313 = 36 ∧ verseTotal .Hebrew v2_313 = 984 := ⟨rfl, rfl⟩

/-- Genesis 37:31 (Pym 45, 3988). -/
def v2_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Tav, .Nun, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet, .Bet, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Tav, .Nun, .Tav],
    [.Bet, .Dalet, .MemFinal]
  ]
theorem v2_314_pair : verseCount .Hebrew v2_314 = 45 ∧ verseTotal .Hebrew v2_314 = 3988 := ⟨rfl, rfl⟩

/-- Genesis 37:32 (Pym 64, 4115). -/
def v2_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Tav, .Nun, .Tav],
    [.He, .Pe, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Mem, .Tsadi, .Alef, .Nun, .Vav],
    [.He, .Kaf, .Resh],
    [.Nun, .Alef],
    [.He, .Kaf, .Tav, .Nun, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.He, .Vav, .Alef],
    [.Alef, .MemFinal],
    [.Lamed, .Alef]
  ]
theorem v2_315_pair : verseCount .Hebrew v2_315 = 64 ∧ verseTotal .Hebrew v2_315 = 4115 := ⟨rfl, rfl⟩

/-- Genesis 37:33 (Pym 40, 2934). -/
def v2_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Yod, .Resh, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Tav, .Nun, .Tav],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Alef, .Kaf, .Lamed, .Tav, .He, .Vav],
    [.Tet, .Resh, .PeFinal],
    [.Tet, .Resh, .PeFinal],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v2_316_pair : verseCount .Hebrew v2_316 = 40 ∧ verseTotal .Hebrew v2_316 = 2934 := ⟨rfl, rfl⟩

/-- Genesis 37:34 (Pym 46, 3577). -/
def v2_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Mem, .Lamed, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Shin, .Qof],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Alef, .Bet, .Lamed],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v2_317_pair : verseCount .Hebrew v2_317 = 46 ∧ verseTotal .Hebrew v2_317 = 3577 := ⟨rfl, rfl⟩

/-- Genesis 37:35 (Pym 68, 2996). -/
def v2_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Lamed, .Nun, .Het, .Mem, .Vav],
    [.Vav, .Yod, .Mem, .Alef, .NunFinal],
    [.Lamed, .He, .Tav, .Nun, .Het, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Dalet],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Bet, .Lamed],
    [.Shin, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v2_318_pair : verseCount .Hebrew v2_318 = 68 ∧ verseTotal .Hebrew v2_318 = 2996 := ⟨rfl, rfl⟩

/-- Genesis 37:36 (Pym 44, 2913). -/
def v2_319 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Dalet, .Nun, .Yod, .MemFinal],
    [.Mem, .Kaf, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Vav, .Tet, .Yod, .Pe, .Resh],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Pe, .Resh, .Ayin, .He],
    [.Shin, .Resh],
    [.He, .Tet, .Bet, .Het, .Yod, .MemFinal]
  ]
theorem v2_319_pair : verseCount .Hebrew v2_319 = 44 ∧ verseTotal .Hebrew v2_319 = 2913 := ⟨rfl, rfl⟩

/-- Genesis 38:1 (Pym 48, 2375). -/
def v2_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Tet],
    [.Ayin, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Dalet, .Lamed, .Mem, .Yod],
    [.Vav, .Shin, .Mem, .Vav],
    [.Het, .Yod, .Resh, .He]
  ]
theorem v2_320_pair : verseCount .Hebrew v2_320 = 48 ∧ verseTotal .Hebrew v2_320 = 2375 := ⟨rfl, rfl⟩

/-- Genesis 38:2 (Pym 41, 2422). -/
def v2_321 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Tav],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Vav],
    [.Shin, .Vav, .Ayin],
    [.Vav, .Yod, .Qof, .Het, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He]
  ]
theorem v2_321_pair : verseCount .Hebrew v2_321 = 41 ∧ verseTotal .Hebrew v2_321 = 2422 := ⟨rfl, rfl⟩

/-- Genesis 38:3 (Pym 22, 2437). -/
def v2_322 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Ayin, .Resh]
  ]
theorem v2_322_pair : verseCount .Hebrew v2_322 = 22 ∧ verseTotal .Hebrew v2_322 = 2437 := ⟨rfl, rfl⟩

/-- Genesis 38:4 (Pym 27, 2744). -/
def v2_323 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Alef, .Vav, .Nun, .NunFinal]
  ]
theorem v2_323_pair : verseCount .Hebrew v2_323 = 27 ∧ verseTotal .Hebrew v2_323 = 2744 := ⟨rfl, rfl⟩

/-- Genesis 38:5 (Pym 43, 3822). -/
def v2_324 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Shin, .Lamed, .He],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Kaf, .Zayin, .Yod, .Bet],
    [.Bet, .Lamed, .Dalet, .Tav, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_324_pair : verseCount .Hebrew v2_324 = 43 ∧ verseTotal .Hebrew v2_324 = 3822 := ⟨rfl, rfl⟩

/-- Genesis 38:6 (Pym 27, 1985). -/
def v2_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .He],
    [.Lamed, .Ayin, .Resh],
    [.Bet, .Kaf, .Vav, .Resh, .Vav],
    [.Vav, .Shin, .Mem, .He],
    [.Tav, .Mem, .Resh]
  ]
theorem v2_325_pair : verseCount .Hebrew v2_325 = 27 ∧ verseTotal .Hebrew v2_325 = 1985 := ⟨rfl, rfl⟩

/-- Genesis 38:7 (Pym 36, 1490). -/
def v2_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Tav, .He, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_326_pair : verseCount .Hebrew v2_326 = 36 ∧ verseTotal .Hebrew v2_326 = 1490 := ⟨rfl, rfl⟩

/-- Genesis 38:8 (Pym 45, 2159). -/
def v2_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Vav, .Nun, .NunFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Yod, .Bet, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Qof, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Lamed, .Alef, .Het, .Yod, .KafFinal]
  ]
theorem v2_327_pair : verseCount .Hebrew v2_327 = 45 ∧ verseTotal .Hebrew v2_327 = 2159 := ⟨rfl, rfl⟩

/-- Genesis 38:9 (Pym 63, 3747). -/
def v2_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Vav, .Nun, .NunFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod, .He],
    [.He, .Zayin, .Resh, .Ayin],
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Shin, .Het, .Tav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Zayin, .Resh, .Ayin],
    [.Lamed, .Alef, .Het, .Yod, .Vav]
  ]
theorem v2_328_pair : verseCount .Hebrew v2_328 = 63 ∧ verseTotal .Hebrew v2_328 = 3747 := ⟨rfl, rfl⟩

/-- Genesis 38:10 (Pym 28, 2236). -/
def v2_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Yod, .Mem, .Tav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_329_pair : verseCount .Hebrew v2_329 = 28 ∧ verseTotal .Hebrew v2_329 = 2236 := ⟨rfl, rfl⟩

/-- Genesis 38:11 (Pym 84, 6005). -/
def v2_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Tav, .Mem, .Resh],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.Shin, .Bet, .Yod],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.Shin, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Pe, .NunFinal],
    [.Yod, .Mem, .Vav, .Tav],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Kaf, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Tav, .Mem, .Resh],
    [.Vav, .Tav, .Shin, .Bet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He]
  ]
theorem v2_330_pair : verseCount .Hebrew v2_330 = 84 ∧ verseTotal .Hebrew v2_330 = 6005 := ⟨rfl, rfl⟩

/-- Genesis 38:12 (Pym 74, 4794). -/
def v2_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Bet, .Vav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Tav],
    [.Bet, .Tav],
    [.Shin, .Vav, .Ayin],
    [.Alef, .Shin, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.Gimel, .Zayin, .Zayin, .Yod],
    [.Tsadi, .Alef, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Het, .Yod, .Resh, .He],
    [.Resh, .Ayin, .He, .Vav],
    [.He, .Ayin, .Dalet, .Lamed, .Mem, .Yod],
    [.Tav, .Mem, .Nun, .Tav, .He]
  ]
theorem v2_331_pair : verseCount .Hebrew v2_331 = 74 ∧ verseTotal .Hebrew v2_331 = 4794 := ⟨rfl, rfl⟩

/-- Genesis 38:13 (Pym 34, 2289). -/
def v2_332 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Tav, .Mem, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Het, .Mem, .Yod, .KafFinal],
    [.Ayin, .Lamed, .He],
    [.Tav, .Mem, .Nun, .Tav, .He],
    [.Lamed, .Gimel, .Zayin],
    [.Tsadi, .Alef, .Nun, .Vav]
  ]
theorem v2_332_pair : verseCount .Hebrew v2_332 = 34 ∧ verseTotal .Hebrew v2_332 = 2289 := ⟨rfl, rfl⟩

/-- Genesis 38:14 (Pym 91, 8158). -/
def v2_333 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Samekh, .Resh],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Tav, .Kaf, .Samekh],
    [.Bet, .Tsadi, .Ayin, .Yod, .PeFinal],
    [.Vav, .Tav, .Tav, .Ayin, .Lamed, .PeFinal],
    [.Vav, .Tav, .Shin, .Bet],
    [.Bet, .Pe, .Tav, .Het],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Tav, .Mem, .Nun, .Tav, .He],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Lamed],
    [.Shin, .Lamed, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Nun, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v2_333_pair : verseCount .Hebrew v2_333 = 91 ∧ verseTotal .Hebrew v2_333 = 8158 := ⟨rfl, rfl⟩

/-- Genesis 38:15 (Pym 31, 1341). -/
def v2_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Het, .Shin, .Bet, .He],
    [.Lamed, .Zayin, .Vav, .Nun, .He],
    [.Kaf, .Yod],
    [.Kaf, .Samekh, .Tav, .He],
    [.Pe, .Nun, .Yod, .He]
  ]
theorem v2_334_pair : verseCount .Hebrew v2_334 = 31 ∧ verseTotal .Hebrew v2_334 = 1341 := ⟨rfl, rfl⟩

/-- Genesis 38:16 (Pym 68, 3427). -/
def v2_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Bet, .He],
    [.Nun, .Alef],
    [.Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod]
  ]
theorem v2_335_pair : verseCount .Hebrew v2_335 = 68 ∧ verseTotal .Hebrew v2_335 = 3427 := ⟨rfl, rfl⟩

/-- Genesis 38:17 (Pym 47, 3355). -/
def v2_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Shin, .Lamed, .Het],
    [.Gimel, .Dalet, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Tav, .Tav, .NunFinal],
    [.Ayin, .Resh, .Bet, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Shin, .Lamed, .Het, .KafFinal]
  ]
theorem v2_336_pair : verseCount .Hebrew v2_336 = 47 ∧ verseTotal .Hebrew v2_336 = 3355 := ⟨rfl, rfl⟩

/-- Genesis 38:18 (Pym 67, 5123). -/
def v2_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Ayin, .Resh, .Bet, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Het, .Tav, .Mem, .KafFinal],
    [.Vav, .Pe, .Tav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Mem, .Tet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Tav, .He, .Resh],
    [.Lamed, .Vav]
  ]
theorem v2_337_pair : verseCount .Hebrew v2_337 = 67 ∧ verseTotal .Hebrew v2_337 = 5123 := ⟨rfl, rfl⟩

/-- Genesis 38:19 (Pym 38, 3367). -/
def v2_338 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Samekh, .Resh],
    [.Tsadi, .Ayin, .Yod, .Pe, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Tav, .Lamed, .Bet, .Shin],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav, .He]
  ]
theorem v2_338_pair : verseCount .Hebrew v2_338 = 38 ∧ verseTotal .Hebrew v2_338 = 3367 := ⟨rfl, rfl⟩

/-- Genesis 38:20 (Pym 57, 2799). -/
def v2_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Yod],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Resh, .Ayin, .He, .Vav],
    [.He, .Ayin, .Dalet, .Lamed, .Mem, .Yod],
    [.Lamed, .Qof, .Het, .Tav],
    [.He, .Ayin, .Resh, .Bet, .Vav, .NunFinal],
    [.Mem, .Yod, .Dalet],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .He]
  ]
theorem v2_339_pair : verseCount .Hebrew v2_339 = 57 ∧ verseTotal .Hebrew v2_339 = 2799 := ⟨rfl, rfl⟩

/-- Genesis 38:21 (Pym 61, 3655). -/
def v2_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Qof, .Mem, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .He],
    [.He, .Qof, .Dalet, .Shin, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Zayin, .He],
    [.Qof, .Dalet, .Shin, .He]
  ]
theorem v2_340_pair : verseCount .Hebrew v2_340 = 61 ∧ verseTotal .Hebrew v2_340 = 3655 := ⟨rfl, rfl⟩

/-- Genesis 38:22 (Pym 53, 2935). -/
def v2_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Zayin, .He],
    [.Qof, .Dalet, .Shin, .He]
  ]
theorem v2_341_pair : verseCount .Hebrew v2_341 = 53 ∧ verseTotal .Hebrew v2_341 = 2935 := ⟨rfl, rfl⟩

/-- Genesis 38:23 (Pym 51, 2901). -/
def v2_342 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Tav, .Qof, .Het],
    [.Lamed, .He],
    [.Pe, .NunFinal],
    [.Nun, .He, .Yod, .He],
    [.Lamed, .Bet, .Vav, .Zayin],
    [.He, .Nun, .He],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.He, .Gimel, .Dalet, .Yod],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .He]
  ]
theorem v2_342_pair : verseCount .Hebrew v2_342 = 51 ∧ verseTotal .Hebrew v2_342 = 2901 := ⟨rfl, rfl⟩

/-- Genesis 38:24 (Pym 77, 4917). -/
def v2_343 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Mem, .Shin, .Lamed, .Shin],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .Nun, .Tav, .He],
    [.Tav, .Mem, .Resh],
    [.Kaf, .Lamed, .Tav, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Nun, .He],
    [.He, .Resh, .He],
    [.Lamed, .Zayin, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Vav, .He],
    [.Vav, .Tav, .Shin, .Resh, .PeFinal]
  ]
theorem v2_343_pair : verseCount .Hebrew v2_343 = 77 ∧ verseTotal .Hebrew v2_343 = 4917 := ⟨rfl, rfl⟩

/-- Genesis 38:25 (Pym 80, 5027). -/
def v2_344 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Mem, .Vav, .Tsadi, .Alef, .Tav],
    [.Vav, .He, .Yod, .Alef],
    [.Shin, .Lamed, .Het, .He],
    [.Alef, .Lamed],
    [.Het, .Mem, .Yod, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Lamed, .He],
    [.Lamed, .Vav],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Resh, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Kaf, .Resh],
    [.Nun, .Alef],
    [.Lamed, .Mem, .Yod],
    [.He, .Het, .Tav, .Mem, .Tav],
    [.Vav, .He, .Pe, .Tav, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Tet, .He],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_344_pair : verseCount .Hebrew v2_344 = 80 ∧ verseTotal .Hebrew v2_344 = 5027 := ⟨rfl, rfl⟩

/-- Genesis 38:26 (Pym 56, 3161). -/
def v2_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Mem, .Mem, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Tav, .Yod, .He],
    [.Lamed, .Shin, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Dalet, .Ayin, .Tav, .He]
  ]
theorem v2_345_pair : verseCount .Hebrew v2_345 = 56 ∧ verseTotal .Hebrew v2_345 = 3161 := ⟨rfl, rfl⟩

/-- Genesis 38:27 (Pym 26, 1573). -/
def v2_346 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Tav],
    [.Lamed, .Dalet, .Tav, .He],
    [.Vav, .He, .Nun, .He],
    [.Tav, .Alef, .Vav, .Mem, .Yod, .MemFinal],
    [.Bet, .Bet, .Tet, .Nun, .He]
  ]
theorem v2_346_pair : verseCount .Hebrew v2_346 = 26 ∧ verseTotal .Hebrew v2_346 = 1573 := ⟨rfl, rfl⟩

/-- Genesis 38:28 (Pym 52, 4381). -/
def v2_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Lamed, .Dalet, .Tav, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .Dalet],
    [.Vav, .Tav, .Qof, .Het],
    [.He, .Mem, .Yod, .Lamed, .Dalet, .Tav],
    [.Vav, .Tav, .Qof, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.Yod, .Tsadi, .Alef],
    [.Resh, .Alef, .Shin, .Nun, .He]
  ]
theorem v2_347_pair : verseCount .Hebrew v2_347 = 52 ∧ verseTotal .Hebrew v2_347 = 4381 := ⟨rfl, rfl⟩

/-- Genesis 38:29 (Pym 52, 3610). -/
def v2_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Mem, .Shin, .Yod, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Pe, .Resh, .Tsadi, .Tav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Pe, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Pe, .Resh, .TsadiFinal]
  ]
theorem v2_348_pair : verseCount .Hebrew v2_348 = 52 ∧ verseTotal .Hebrew v2_348 = 3610 := ⟨rfl, rfl⟩

/-- Genesis 38:30 (Pym 34, 2205). -/
def v2_349 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Zayin, .Resh, .Het]
  ]
theorem v2_349_pair : verseCount .Hebrew v2_349 = 34 ∧ verseTotal .Hebrew v2_349 = 2205 := ⟨rfl, rfl⟩

/-- Genesis 39:1 (Pym 74, 4866). -/
def v2_350 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Vav, .Resh, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Vav, .Yod, .Qof, .Nun, .He, .Vav],
    [.Pe, .Vav, .Tet, .Yod, .Pe, .Resh],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Pe, .Resh, .Ayin, .He],
    [.Shin, .Resh],
    [.He, .Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.Mem, .Yod, .Dalet],
    [.He, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Dalet, .He, .Vav],
    [.Shin, .Mem, .He]
  ]
theorem v2_350_pair : verseCount .Hebrew v2_350 = 74 ∧ verseTotal .Hebrew v2_350 = 4866 := ⟨rfl, rfl⟩

/-- Genesis 39:2 (Pym 44, 1995). -/
def v2_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tsadi, .Lamed, .Yod, .Het],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.He, .Mem, .Tsadi, .Resh, .Yod]
  ]
theorem v2_351_pair : verseCount .Hebrew v2_351 = 44 ∧ verseTotal .Hebrew v2_351 = 1995 := ⟨rfl, rfl⟩

/-- Genesis 39:3 (Pym 43, 1921). -/
def v2_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Lamed, .Yod, .Het],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v2_352_pair : verseCount .Hebrew v2_352 = 43 ∧ verseTotal .Hebrew v2_352 = 1921 := ⟨rfl, rfl⟩

/-- Genesis 39:4 (Pym 52, 3485). -/
def v2_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Tav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .He, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin],
    [.Lamed, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v2_353_pair : verseCount .Hebrew v2_353 = 52 ∧ verseTotal .Hebrew v2_353 = 3485 := ⟨rfl, rfl⟩

/-- Genesis 39:5 (Pym 90, 6060). -/
def v2_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Alef, .Zayin],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Alef, .Tav, .Vav],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Tsadi, .Resh, .Yod],
    [.Bet, .Gimel, .Lamed, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin],
    [.Lamed, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Vav, .Bet, .Shin, .Dalet, .He]
  ]
theorem v2_354_pair : verseCount .Hebrew v2_354 = 90 ∧ verseTotal .Hebrew v2_354 = 6060 := ⟨rfl, rfl⟩

/-- Genesis 39:6 (Pym 73, 3428). -/
def v2_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Tav, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .Pe, .He],
    [.Tav, .Alef, .Resh],
    [.Vav, .Yod, .Pe, .He],
    [.Mem, .Resh, .Alef, .He]
  ]
theorem v2_355_pair : verseCount .Hebrew v2_355 = 73 ∧ verseTotal .Hebrew v2_355 = 3428 := ⟨rfl, rfl⟩

/-- Genesis 39:7 (Pym 54, 3848). -/
def v2_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Tav, .Shin, .Alef],
    [.Alef, .Shin, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Kaf, .Bet, .He],
    [.Ayin, .Mem, .Yod]
  ]
theorem v2_356_pair : verseCount .Hebrew v2_356 = 54 ∧ verseTotal .Hebrew v2_356 = 3848 := ⟨rfl, rfl⟩

/-- Genesis 39:8 (Pym 57, 3701). -/
def v2_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.He, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Tav, .Yod],
    [.Mem, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin],
    [.Lamed, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Yod]
  ]
theorem v2_357_pair : verseCount .Hebrew v2_357 = 57 ∧ verseTotal .Hebrew v2_357 = 3701 := ⟨rfl, rfl⟩

/-- Genesis 39:9 (Pym 86, 5140). -/
def v2_358 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Het, .Shin, .KafFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.He, .Resh, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_358_pair : verseCount .Hebrew v2_358 = 86 ∧ verseTotal .Hebrew v2_358 = 5140 := ⟨rfl, rfl⟩

/-- Genesis 39:10 (Pym 47, 2098). -/
def v2_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .He],
    [.Lamed, .Shin, .Kaf, .Bet],
    [.Alef, .Tsadi, .Lamed, .He],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Mem, .He]
  ]
theorem v2_359_pair : verseCount .Hebrew v2_359 = 47 ∧ verseTotal .Hebrew v2_359 = 2098 := ⟨rfl, rfl⟩

/-- Genesis 39:11 (Pym 54, 3823). -/
def v2_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Nun, .Shin, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Shin, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav]
  ]
theorem v2_360_pair : verseCount .Hebrew v2_360 = 54 ∧ verseTotal .Hebrew v2_360 = 3823 := ⟨rfl, rfl⟩

/-- Genesis 39:12 (Pym 49, 2410). -/
def v2_361 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .Pe, .Shin, .He, .Vav],
    [.Bet, .Bet, .Gimel, .Dalet, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Kaf, .Bet, .He],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .Yod, .Dalet, .He],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Het, .Vav, .Tsadi, .He]
  ]
theorem v2_361_pair : verseCount .Hebrew v2_361 = 49 ∧ verseTotal .Hebrew v2_361 = 2410 := ⟨rfl, rfl⟩

/-- Genesis 39:13 (Pym 32, 1048). -/
def v2_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav, .He],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .Yod, .Dalet, .He],
    [.Vav, .Yod, .Nun, .Samekh],
    [.He, .Het, .Vav, .Tsadi, .He]
  ]
theorem v2_362_pair : verseCount .Hebrew v2_362 = 32 ∧ verseTotal .Hebrew v2_362 = 1048 := ⟨rfl, rfl⟩

/-- Genesis 39:14 (Pym 75, 4703). -/
def v2_363 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Lamed, .Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Vav],
    [.He, .Bet, .Yod, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Lamed, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Vav],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Qof, .Resh, .Alef],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v2_363_pair : verseCount .Hebrew v2_363 = 75 ∧ verseTotal .Hebrew v2_363 = 4703 := ⟨rfl, rfl⟩

/-- Genesis 39:15 (Pym 52, 2204). -/
def v2_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.He, .Resh, .Yod, .Mem, .Tav, .Yod],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Vav, .Alef, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Alef, .Tsadi, .Lamed, .Yod],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Het, .Vav, .Tsadi, .He]
  ]
theorem v2_364_pair : verseCount .Hebrew v2_364 = 52 ∧ verseTotal .Hebrew v2_364 = 2204 := ⟨rfl, rfl⟩

/-- Genesis 39:16 (Pym 28, 1208). -/
def v2_365 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Nun, .Het],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Alef, .Tsadi, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v2_365_pair : verseCount .Hebrew v2_365 = 28 ∧ verseTotal .Hebrew v2_365 = 1208 := ⟨rfl, rfl⟩

/-- Genesis 39:17 (Pym 53, 2894). -/
def v2_366 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.He, .Ayin, .Bet, .Dalet],
    [.He, .Ayin, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Alef, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Tsadi, .Het, .Qof],
    [.Bet, .Yod]
  ]
theorem v2_366_pair : verseCount .Hebrew v2_366 = 53 ∧ verseTotal .Hebrew v2_366 = 2894 := ⟨rfl, rfl⟩

/-- Genesis 39:18 (Pym 41, 1251). -/
def v2_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Resh, .Yod, .Mem, .Yod],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Vav, .Alef, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Alef, .Tsadi, .Lamed, .Yod],
    [.Vav, .Yod, .Nun, .Samekh],
    [.He, .Het, .Vav, .Tsadi, .He]
  ]
theorem v2_367_pair : verseCount .Hebrew v2_367 = 41 ∧ verseTotal .Hebrew v2_367 = 1251 := ⟨rfl, rfl⟩

/-- Genesis 39:19 (Pym 64, 4025). -/
def v2_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .Pe, .Vav]
  ]
theorem v2_368_pair : verseCount .Hebrew v2_368 = 64 ∧ verseTotal .Hebrew v2_368 = 4025 := ⟨rfl, rfl⟩

/-- Genesis 39:20 (Pym 66, 4373). -/
def v2_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Samekh, .He, .Resh],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Vav, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Samekh, .He, .Resh]
  ]
theorem v2_369_pair : verseCount .Hebrew v2_369 = 66 ∧ verseTotal .Hebrew v2_369 = 4373 := ⟨rfl, rfl⟩

/-- Genesis 39:21 (Pym 45, 2612). -/
def v2_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Tet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Het, .Nun, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Samekh, .He, .Resh]
  ]
theorem v2_370_pair : verseCount .Hebrew v2_370 = 45 ∧ verseTotal .Hebrew v2_370 = 2612 := ⟨rfl, rfl⟩

/-- Genesis 39:22 (Pym 64, 5897). -/
def v2_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Samekh, .He, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Samekh, .Yod, .Resh, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Samekh, .He, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Ayin, .Shin, .He]
  ]
theorem v2_371_pair : verseCount .Hebrew v2_371 = 64 ∧ verseTotal .Hebrew v2_371 = 5897 := ⟨rfl, rfl⟩

/-- Genesis 39:23 (Pym 58, 4048). -/
def v2_372 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Samekh, .He, .Resh],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Bet, .Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Lamed, .Yod, .Het]
  ]
theorem v2_372_pair : verseCount .Hebrew v2_372 = 58 ∧ verseTotal .Hebrew v2_372 = 4048 := ⟨rfl, rfl⟩

/-- Genesis 40:1 (Pym 54, 2218). -/
def v2_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Het, .Tet, .Alef, .Vav],
    [.Mem, .Shin, .Qof, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Pe, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_373_pair : verseCount .Hebrew v2_373 = 54 ∧ verseTotal .Hebrew v2_373 = 2218 := ⟨rfl, rfl⟩

/-- Genesis 40:2 (Pym 41, 3290). -/
def v2_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tsadi, .PeFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Samekh, .Resh, .Yod, .Samekh, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Resh],
    [.He, .Mem, .Shin, .Qof, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Resh],
    [.He, .Alef, .Vav, .Pe, .Yod, .MemFinal]
  ]
theorem v2_374_pair : verseCount .Hebrew v2_374 = 41 ∧ verseTotal .Hebrew v2_374 = 3290 := ⟨rfl, rfl⟩

/-- Genesis 40:3 (Pym 49, 4638). -/
def v2_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Mem, .Shin, .Mem, .Resh],
    [.Bet, .Yod, .Tav],
    [.Shin, .Resh],
    [.He, .Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Samekh, .He, .Resh],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Samekh, .Vav, .Resh],
    [.Shin, .MemFinal]
  ]
theorem v2_375_pair : verseCount .Hebrew v2_375 = 49 ∧ verseTotal .Hebrew v2_375 = 4638 := ⟨rfl, rfl⟩

/-- Genesis 40:4 (Pym 44, 3848). -/
def v2_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Shin, .Resh],
    [.He, .Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Mem, .Resh]
  ]
theorem v2_376_pair : verseCount .Hebrew v2_376 = 44 ∧ verseTotal .Hebrew v2_376 = 3848 := ⟨rfl, rfl⟩

/-- Genesis 40:5 (Pym 82, 5275). -/
def v2_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Mem, .Vav],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Het, .Lamed, .Mem, .Vav],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Het, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Pe, .Tav, .Resh, .Vav, .NunFinal],
    [.Het, .Lamed, .Mem, .Vav],
    [.He, .Mem, .Shin, .Qof, .He],
    [.Vav, .He, .Alef, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Samekh, .He, .Resh]
  ]
theorem v2_377_pair : verseCount .Hebrew v2_377 = 82 ∧ verseTotal .Hebrew v2_377 = 5275 := ⟨rfl, rfl⟩

/-- Genesis 40:6 (Pym 33, 1531). -/
def v2_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Nun, .MemFinal],
    [.Zayin, .Ayin, .Pe, .Yod, .MemFinal]
  ]
theorem v2_378_pair : verseCount .Hebrew v2_378 = 33 ∧ verseTotal .Hebrew v2_378 = 1531 := ⟨rfl, rfl⟩

/-- Genesis 40:7 (Pym 56, 4388). -/
def v2_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Samekh, .Resh, .Yod, .Samekh, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Shin, .Mem, .Resh],
    [.Bet, .Yod, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v2_379_pair : verseCount .Hebrew v2_379 = 56 ∧ verseTotal .Hebrew v2_379 = 4388 := ⟨rfl, rfl⟩

/-- Genesis 40:8 (Pym 66, 3546). -/
def v2_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Het, .Lamed, .Mem, .Nun, .Vav],
    [.Vav, .Pe, .Tav, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Pe, .Tav, .Resh, .Nun, .Yod, .MemFinal],
    [.Samekh, .Pe, .Resh, .Vav],
    [.Nun, .Alef],
    [.Lamed, .Yod]
  ]
theorem v2_380_pair : verseCount .Hebrew v2_380 = 66 ∧ verseTotal .Hebrew v2_380 = 3546 := ⟨rfl, rfl⟩

/-- Genesis 40:9 (Pym 48, 2780). -/
def v2_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Shin, .Resh],
    [.He, .Mem, .Shin, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Mem, .Vav],
    [.Lamed, .Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Bet, .Het, .Lamed, .Vav, .Mem, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Gimel, .Pe, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v2_381_pair : verseCount .Hebrew v2_381 = 48 ∧ verseTotal .Hebrew v2_381 = 2780 := ⟨rfl, rfl⟩

/-- Genesis 40:10 (Pym 48, 4000). -/
def v2_382 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Gimel, .Pe, .NunFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Shin, .Resh, .Yod, .Gimel, .MemFinal],
    [.Vav, .He, .Yod, .Alef],
    [.Kaf, .Pe, .Resh, .Het, .Tav],
    [.Ayin, .Lamed, .Tav, .He],
    [.Nun, .Tsadi, .He],
    [.He, .Bet, .Shin, .Yod, .Lamed, .Vav],
    [.Alef, .Shin, .Kaf, .Lamed, .Tav, .Yod, .He],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal]
  ]
theorem v2_382_pair : verseCount .Hebrew v2_382 = 48 ∧ verseTotal .Hebrew v2_382 = 4000 := ⟨rfl, rfl⟩

/-- Genesis 40:11 (Pym 59, 3907). -/
def v2_383 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Vav, .Samekh],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Het, .Tet],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Vav, .Samekh],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Vav, .Samekh],
    [.Ayin, .Lamed],
    [.Kaf, .PeFinal],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v2_383_pair : verseCount .Hebrew v2_383 = 59 ∧ verseTotal .Hebrew v2_383 = 3907 := ⟨rfl, rfl⟩

/-- Genesis 40:12 (Pym 38, 3960). -/
def v2_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Zayin, .He],
    [.Pe, .Tav, .Resh, .Nun, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Shin, .Resh, .Gimel, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.He, .MemFinal]
  ]
theorem v2_384_pair : verseCount .Hebrew v2_384 = 38 ∧ verseTotal .Hebrew v2_384 = 3960 := ⟨rfl, rfl⟩

/-- Genesis 40:13 (Pym 74, 7040). -/
def v2_385 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Vav, .He, .Shin, .Yod, .Bet, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav],
    [.Kaf, .Vav, .Samekh],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Yod, .Tav],
    [.Mem, .Shin, .Qof, .He, .Vav]
  ]
theorem v2_385_pair : verseCount .Hebrew v2_385 = 74 ∧ verseTotal .Hebrew v2_385 = 7040 := ⟨rfl, rfl⟩

/-- Genesis 40:14 (Pym 68, 4990). -/
def v2_386 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Zayin, .Kaf, .Resh, .Tav, .Nun, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Nun, .Alef],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Vav, .He, .Zayin, .Kaf, .Resh, .Tav, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Nun, .Yod],
    [.Mem, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v2_386_pair : verseCount .Hebrew v2_386 = 68 ∧ verseTotal .Hebrew v2_386 = 4990 := ⟨rfl, rfl⟩

/-- Genesis 40:15 (Pym 49, 3252). -/
def v2_387 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Nun, .Bet],
    [.Gimel, .Nun, .Bet, .Tav, .Yod],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Pe, .He],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Vav],
    [.Alef, .Tav, .Yod],
    [.Bet, .Bet, .Vav, .Resh]
  ]
theorem v2_387_pair : verseCount .Hebrew v2_387 = 49 ∧ verseTotal .Hebrew v2_387 = 3252 := ⟨rfl, rfl⟩

/-- Genesis 40:16 (Pym 61, 3892). -/
def v2_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Shin, .Resh],
    [.He, .Alef, .Pe, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Pe, .Tav, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Bet, .Het, .Lamed, .Vav, .Mem, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Lamed, .Shin, .He],
    [.Samekh, .Lamed, .Yod],
    [.Het, .Resh, .Yod],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod]
  ]
theorem v2_388_pair : verseCount .Hebrew v2_388 = 61 ∧ verseTotal .Hebrew v2_388 = 3892 := ⟨rfl, rfl⟩

/-- Genesis 40:17 (Pym 51, 2801). -/
def v2_389 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Samekh, .Lamed],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Ayin, .Shin, .He],
    [.Alef, .Pe, .He],
    [.Vav, .He, .Ayin, .Vav, .PeFinal],
    [.Alef, .Kaf, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Samekh, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod]
  ]
theorem v2_389_pair : verseCount .Hebrew v2_389 = 51 ∧ verseTotal .Hebrew v2_389 = 2801 := ⟨rfl, rfl⟩

/-- Genesis 40:18 (Pym 39, 3647). -/
def v2_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.Pe, .Tav, .Resh, .Nun, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.He, .MemFinal]
  ]
theorem v2_390_pair : verseCount .Hebrew v2_390 = 39 ∧ verseTotal .Hebrew v2_390 = 3647 := ⟨rfl, rfl⟩

/-- Genesis 40:19 (Pym 61, 5409). -/
def v2_391 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Tav, .Lamed, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .KafFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v2_391_pair : verseCount .Hebrew v2_391 = 61 ∧ verseTotal .Hebrew v2_391 = 5409 := ⟨rfl, rfl⟩

/-- Genesis 40:20 (Pym 82, 7576). -/
def v2_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.He, .Lamed, .Dalet, .Tav],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .Tav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Alef],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Shin, .Resh],
    [.He, .Mem, .Shin, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Shin, .Resh],
    [.He, .Alef, .Pe, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v2_392_pair : verseCount .Hebrew v2_392 = 82 ∧ verseTotal .Hebrew v2_392 = 7576 := ⟨rfl, rfl⟩

/-- Genesis 40:21 (Pym 37, 3377). -/
def v2_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav],
    [.Shin, .Resh],
    [.He, .Mem, .Shin, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Qof, .He, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Kaf, .Vav, .Samekh],
    [.Ayin, .Lamed],
    [.Kaf, .PeFinal],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v2_393_pair : verseCount .Hebrew v2_393 = 37 ∧ verseTotal .Hebrew v2_393 = 3377 := ⟨rfl, rfl⟩

/-- Genesis 40:22 (Pym 27, 2910). -/
def v2_394 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh],
    [.He, .Alef, .Pe, .Yod, .MemFinal],
    [.Tav, .Lamed, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Pe, .Tav, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v2_394_pair : verseCount .Hebrew v2_394 = 27 ∧ verseTotal .Hebrew v2_394 = 2910 := ⟨rfl, rfl⟩

/-- Genesis 40:23 (Pym 27, 2171). -/
def v2_395 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Kaf, .Resh],
    [.Shin, .Resh],
    [.He, .Mem, .Shin, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Het, .He, .Vav]
  ]
theorem v2_395_pair : verseCount .Hebrew v2_395 = 27 ∧ verseTotal .Hebrew v2_395 = 2171 := ⟨rfl, rfl⟩

/-- Genesis 41:1 (Pym 37, 2096). -/
def v2_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Pe, .Resh, .Ayin, .He],
    [.Het, .Lamed, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Yod, .Alef, .Resh]
  ]
theorem v2_396_pair : verseCount .Hebrew v2_396 = 37 ∧ verseTotal .Hebrew v2_396 = 2096 := ⟨rfl, rfl⟩

/-- Genesis 41:2 (Pym 48, 4551). -/
def v2_397 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Mem, .NunFinal],
    [.He, .Yod, .Alef, .Resh],
    [.Ayin, .Lamed, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Resh, .Vav, .Tav],
    [.Yod, .Pe, .Vav, .Tav],
    [.Mem, .Resh, .Alef, .He],
    [.Vav, .Bet, .Resh, .Yod, .Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.Vav, .Tav, .Resh, .Ayin, .Yod, .Nun, .He],
    [.Bet, .Alef, .Het, .Vav]
  ]
theorem v2_397_pair : verseCount .Hebrew v2_397 = 48 ∧ verseTotal .Hebrew v2_397 = 4551 := ⟨rfl, rfl⟩

/-- Genesis 41:3 (Pym 72, 7248). -/
def v2_398 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Alef, .Resh],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Mem, .Resh, .Alef, .He],
    [.Vav, .Dalet, .Qof, .Vav, .Tav],
    [.Bet, .Shin, .Resh],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet, .Nun, .He],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Pe, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Alef, .Resh]
  ]
theorem v2_398_pair : verseCount .Hebrew v2_398 = 72 ∧ verseTotal .Hebrew v2_398 = 7248 := ⟨rfl, rfl⟩

/-- Genesis 41:4 (Pym 63, 6547). -/
def v2_399 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.He, .Pe, .Resh, .Vav, .Tav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.He, .Mem, .Resh, .Alef, .He],
    [.Vav, .Dalet, .Qof, .Tav],
    [.He, .Bet, .Shin, .Resh],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin],
    [.He, .Pe, .Resh, .Vav, .Tav],
    [.Yod, .Pe, .Tav],
    [.He, .Mem, .Resh, .Alef, .He],
    [.Vav, .He, .Bet, .Resh, .Yod, .Alef, .Tav],
    [.Vav, .Yod, .Yod, .Qof, .TsadiFinal],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v2_399_pair : verseCount .Hebrew v2_399 = 63 ∧ verseTotal .Hebrew v2_399 = 6547 := ⟨rfl, rfl⟩
