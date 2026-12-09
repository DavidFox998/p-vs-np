/-!
# The Tapestry — Tanakh 14-Ezek, part 1 of 4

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


/-- Ezekiel 1:1 (Pym 74, 5065). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Nun, .He, .Resh],
    [.Kaf, .Bet, .Resh],
    [.Nun, .Pe, .Tav, .Het, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Mem, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 74 ∧ verseTotal .Hebrew v0_0 = 5065 := ⟨rfl, rfl⟩

/-- Ezekiel 1:2 (Pym 38, 2516). -/
def v0_1 : VerseOf .Hebrew := [
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .Alef],
    [.He, .Shin, .Nun, .He],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod, .Tav],
    [.Lamed, .Gimel, .Lamed, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Yod, .Kaf, .Yod, .NunFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 38 ∧ verseTotal .Hebrew v0_1 = 2516 := ⟨rfl, rfl⟩

/-- Ezekiel 1:3 (Pym 64, 2777). -/
def v0_2 : VerseOf .Hebrew := [
    [.He, .Yod, .He],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Het, .Zayin, .Qof, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Bet, .Vav, .Zayin, .Yod],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Nun, .He, .Resh],
    [.Kaf, .Bet, .Resh],
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 64 ∧ verseTotal .Hebrew v0_2 = 2777 := ⟨rfl, rfl⟩

/-- Ezekiel 1:4 (Pym 73, 4606). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Vav, .Het],
    [.Samekh, .Ayin, .Resh, .He],
    [.Bet, .Alef, .He],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Ayin, .Nun, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Shin],
    [.Mem, .Tav, .Lamed, .Qof, .Het, .Tav],
    [.Vav, .Nun, .Gimel, .He],
    [.Lamed, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Mem, .Tav, .Vav, .Kaf, .He],
    [.Kaf, .Ayin, .Yod, .NunFinal],
    [.He, .Het, .Shin, .Mem, .Lamed],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 73 ∧ verseTotal .Hebrew v0_3 = 4606 := ⟨rfl, rfl⟩

/-- Ezekiel 1:5 (Pym 38, 2533). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav, .Vav, .Kaf, .He],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Het, .Yod, .Vav, .Tav],
    [.Vav, .Zayin, .He],
    [.Mem, .Resh, .Alef, .Yod, .He, .NunFinal],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .He, .Nun, .He]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 38 ∧ verseTotal .Hebrew v0_4 = 2533 := ⟨rfl, rfl⟩

/-- Ezekiel 1:6 (Pym 31, 1896). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Het, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Lamed, .Alef, .Het, .Tav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 31 ∧ verseTotal .Hebrew v0_5 = 1896 := ⟨rfl, rfl⟩

/-- Ezekiel 1:7 (Pym 49, 3246). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Gimel, .Lamed],
    [.Yod, .Shin, .Resh, .He],
    [.Vav, .Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed],
    [.Ayin, .Gimel, .Lamed],
    [.Vav, .Nun, .Tsadi, .Tsadi, .Yod, .MemFinal],
    [.Kaf, .Ayin, .Yod, .NunFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Qof, .Lamed, .Lamed]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 49 ∧ verseTotal .Hebrew v0_6 = 3246 := ⟨rfl, rfl⟩

/-- Ezekiel 1:8 (Pym 50, 3369). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Vav],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Resh, .Bet, .Ayin, .Yod, .He, .MemFinal],
    [.Vav, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 50 ∧ verseTotal .Hebrew v0_7 = 3369 := ⟨rfl, rfl⟩

/-- Ezekiel 1:9 (Pym 47, 3009). -/
def v0_8 : VerseOf .Hebrew := [
    [.Het, .Bet, .Resh, .Tav],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Vav, .Tav, .He],
    [.Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Bet, .Vav],
    [.Bet, .Lamed, .Kaf, .Tav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 47 ∧ verseTotal .Hebrew v0_8 = 3009 := ⟨rfl, rfl⟩

/-- Ezekiel 1:10 (Pym 73, 5353). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Mem, .Vav, .Tav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Pe, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Yod, .He],
    [.Alef, .Lamed],
    [.He, .Yod, .Mem, .Yod, .NunFinal],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .MemFinal],
    [.Vav, .Pe, .Nun, .Yod],
    [.Shin, .Vav, .Resh],
    [.Mem, .He, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .NunFinal],
    [.Vav, .Pe, .Nun, .Yod],
    [.Nun, .Shin, .Resh],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .NunFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 73 ∧ verseTotal .Hebrew v0_9 = 5353 := ⟨rfl, rfl⟩

/-- Ezekiel 1:11 (Pym 60, 5497). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Pe, .Resh, .Dalet, .Vav, .Tav],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Het, .Bet, .Resh, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Kaf, .Samekh, .Vav, .Tav],
    [.Alef, .Tav],
    [.Gimel, .Vav, .Yod, .Tav, .Yod, .He, .Nun, .He]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 60 ∧ verseTotal .Hebrew v0_10 = 5497 := ⟨rfl, rfl⟩

/-- Ezekiel 1:12 (Pym 52, 3115). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Mem, .He],
    [.He, .Resh, .Vav, .Het],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Bet, .Vav],
    [.Bet, .Lamed, .Kaf, .Tav, .NunFinal]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 52 ∧ verseTotal .Hebrew v0_11 = 3115 := ⟨rfl, rfl⟩

/-- Ezekiel 1:13 (Pym 76, 5274). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Mem, .Vav, .Tav],
    [.He, .Het, .Yod, .Vav, .Tav],
    [.Mem, .Resh, .Alef, .Yod, .He, .MemFinal],
    [.Kaf, .Gimel, .Het, .Lamed, .Yod],
    [.Alef, .Shin],
    [.Bet, .Ayin, .Resh, .Vav, .Tav],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.He, .Lamed, .Pe, .Dalet, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.Mem, .Tav, .He, .Lamed, .Kaf, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.He, .Het, .Yod, .Vav, .Tav],
    [.Vav, .Nun, .Gimel, .He],
    [.Lamed, .Alef, .Shin],
    [.Vav, .Mem, .NunFinal],
    [.He, .Alef, .Shin],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Bet, .Resh, .Qof]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 76 ∧ verseTotal .Hebrew v0_12 = 5274 := ⟨rfl, rfl⟩

/-- Ezekiel 1:14 (Pym 23, 1426). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Yod, .Vav, .Tav],
    [.Resh, .Tsadi, .Vav, .Alef],
    [.Vav, .Shin, .Vav, .Bet],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.He, .Bet, .Zayin, .Qof]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 23 ∧ verseTotal .Hebrew v0_13 = 1426 := ⟨rfl, rfl⟩

/-- Ezekiel 1:15 (Pym 42, 2545). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.He, .Het, .Yod, .Vav, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Vav, .Pe, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Het, .Yod, .Vav, .Tav],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 42 ∧ verseTotal .Hebrew v0_14 = 2545 := ⟨rfl, rfl⟩

/-- Ezekiel 1:16 (Pym 78, 5527). -/
def v0_15 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Alef, .He],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Kaf, .Ayin, .Yod, .NunFinal],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Vav, .Dalet, .Mem, .Vav, .Tav],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .NunFinal],
    [.Vav, .Mem, .Resh, .Alef, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.He, .Alef, .Vav, .Pe, .NunFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Vav, .Pe, .NunFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 78 ∧ verseTotal .Hebrew v0_15 = 5527 := ⟨rfl, rfl⟩

/-- Ezekiel 1:17 (Pym 33, 2279). -/
def v0_16 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Resh, .Bet, .Ayin, .Yod, .He, .NunFinal],
    [.Bet, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Bet, .Vav],
    [.Bet, .Lamed, .Kaf, .Tav, .NunFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 33 ∧ verseTotal .Hebrew v0_16 = 2279 := ⟨rfl, rfl⟩

/-- Ezekiel 1:18 (Pym 46, 2393). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Yod, .He, .NunFinal],
    [.Vav, .Gimel, .Bet, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Gimel, .Bet, .Tav, .MemFinal],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .NunFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 46 ∧ verseTotal .Hebrew v0_17 = 2393 := ⟨rfl, rfl⟩

/-- Ezekiel 1:19 (Pym 55, 3094). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Lamed, .Kaf, .Tav],
    [.He, .Het, .Yod, .Vav, .Tav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Lamed, .MemFinal],
    [.Vav, .Bet, .He, .Nun, .Shin, .Alef],
    [.He, .Het, .Yod, .Vav, .Tav],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Nun, .Shin, .Alef, .Vav],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 55 ∧ verseTotal .Hebrew v0_18 = 3094 := ⟨rfl, rfl⟩

/-- Ezekiel 1:20 (Pym 68, 4386). -/
def v0_19 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Shin, .MemFinal],
    [.He, .Resh, .Vav, .Het],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Shin, .Mem, .He],
    [.He, .Resh, .Vav, .Het],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Vav, .He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Yod, .Nun, .Shin, .Alef, .Vav],
    [.Lamed, .Ayin, .Mem, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.He, .Het, .Yod, .He],
    [.Bet, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 68 ∧ verseTotal .Hebrew v0_19 = 4386 := ⟨rfl, rfl⟩

/-- Ezekiel 1:21 (Pym 67, 3290). -/
def v0_20 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Bet, .Ayin, .Mem, .Dalet, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Bet, .He, .Nun, .Shin, .Alef, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Nun, .Shin, .Alef, .Vav],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.He, .Het, .Yod, .He],
    [.Bet, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 67 ∧ verseTotal .Hebrew v0_20 = 3290 := ⟨rfl, rfl⟩

/-- Ezekiel 1:22 (Pym 50, 3146). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Mem, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Het, .Yod, .He],
    [.Resh, .Qof, .Yod, .Ayin],
    [.Kaf, .Ayin, .Yod, .NunFinal],
    [.He, .Qof, .Resh, .Het],
    [.He, .Nun, .Vav, .Resh, .Alef],
    [.Nun, .Tet, .Vav, .Yod],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 50 ∧ verseTotal .Hebrew v0_21 = 3146 := ⟨rfl, rfl⟩

/-- Ezekiel 1:23 (Pym 74, 7372). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Tav],
    [.He, .Resh, .Qof, .Yod, .Ayin],
    [.Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Vav, .Tav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Kaf, .Samekh, .Vav, .Tav],
    [.Lamed, .He, .Nun, .He],
    [.Vav, .Lamed, .Alef, .Yod, .Shin],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Kaf, .Samekh, .Vav, .Tav],
    [.Lamed, .He, .Nun, .He],
    [.Alef, .Tav],
    [.Gimel, .Vav, .Yod, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 74 ∧ verseTotal .Hebrew v0_22 = 7372 := ⟨rfl, rfl⟩

/-- Ezekiel 1:24 (Pym 71, 4210). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Kaf, .Qof, .Vav, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Qof, .Vav, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Bet, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.He, .Mem, .Lamed, .He],
    [.Kaf, .Qof, .Vav, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Bet, .Ayin, .Mem, .Dalet, .MemFinal],
    [.Tav, .Resh, .Pe, .Yod, .Nun, .He],
    [.Kaf, .Nun, .Pe, .Yod, .He, .NunFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 71 ∧ verseTotal .Hebrew v0_23 = 4210 := ⟨rfl, rfl⟩

/-- Ezekiel 1:25 (Pym 41, 2975). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Resh, .Qof, .Yod, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Bet, .Ayin, .Mem, .Dalet, .MemFinal],
    [.Tav, .Resh, .Pe, .Yod, .Nun, .He],
    [.Kaf, .Nun, .Pe, .Yod, .He, .NunFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 41 ∧ verseTotal .Hebrew v0_24 = 2975 := ⟨rfl, rfl⟩

/-- Ezekiel 1:26 (Pym 71, 4672). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Resh, .Qof, .Yod, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Bet, .NunFinal],
    [.Samekh, .Pe, .Yod, .Resh],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Kaf, .Samekh, .Alef],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Mem, .Vav, .Tav],
    [.He, .Kaf, .Samekh, .Alef],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 71 ∧ verseTotal .Hebrew v0_25 = 4672 := ⟨rfl, rfl⟩

/-- Ezekiel 1:27 (Pym 82, 5047). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Kaf, .Ayin, .Yod, .NunFinal],
    [.Het, .Shin, .Mem, .Lamed],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin],
    [.Bet, .Yod, .Tav],
    [.Lamed, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Mem, .Mem, .Resh, .Alef, .He],
    [.Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Mem, .Mem, .Resh, .Alef, .He],
    [.Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin],
    [.Vav, .Nun, .Gimel, .He],
    [.Lamed, .Vav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 82 ∧ verseTotal .Hebrew v0_26 = 5047 := ⟨rfl, rfl⟩

/-- Ezekiel 1:28 (Pym 87, 4768). -/
def v0_27 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.He, .Qof, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Ayin, .Nun, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Gimel, .Shin, .MemFinal],
    [.Kaf, .NunFinal],
    [.Mem, .Resh, .Alef, .He],
    [.He, .Nun, .Gimel, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.He, .Vav, .Alef],
    [.Mem, .Resh, .Alef, .He],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .Alef, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 87 ∧ verseTotal .Hebrew v0_27 = 4768 := ⟨rfl, rfl⟩

/-- Ezekiel 2:1 (Pym 31, 1506). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 31 ∧ verseTotal .Hebrew v0_28 = 1506 := ⟨rfl, rfl⟩

/-- Ezekiel 2:2 (Pym 46, 3431). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Bet, .Yod],
    [.Resh, .Vav, .Het],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 46 ∧ verseTotal .Hebrew v0_29 = 3431 := ⟨rfl, rfl⟩

/-- Ezekiel 2:3 (Pym 83, 4344). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Vav, .Lamed, .Het],
    [.Alef, .Nun, .Yod],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Mem, .Vav, .Resh, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Resh, .Dalet, .Vav],
    [.Bet, .Yod],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Pe, .Shin, .Ayin, .Vav],
    [.Bet, .Yod],
    [.Ayin, .Dalet],
    [.Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 83 ∧ verseTotal .Hebrew v0_30 = 4344 := ⟨rfl, rfl⟩

/-- Ezekiel 2:4 (Pym 59, 2874). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Nun, .Yod, .MemFinal],
    [.Qof, .Shin, .Yod],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Het, .Zayin, .Qof, .Yod],
    [.Lamed, .Bet],
    [.Alef, .Nun, .Yod],
    [.Shin, .Vav, .Lamed, .Het],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 59 ∧ verseTotal .Hebrew v0_31 = 2874 := ⟨rfl, rfl⟩

/-- Ezekiel 2:5 (Pym 49, 2047). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Het, .Dalet, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Resh, .Yod],
    [.He, .Mem, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Yod, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 49 ∧ verseTotal .Hebrew v0_32 = 2047 := ⟨rfl, rfl⟩

/-- Ezekiel 2:6 (Pym 102, 7094). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .He, .MemFinal],
    [.Vav, .Mem, .Dalet, .Bet, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Samekh, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Samekh, .Lamed, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Yod, .Vav, .Shin, .Bet],
    [.Mem, .Dalet, .Bet, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Vav, .Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Resh, .Yod],
    [.He, .Mem, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 102 ∧ verseTotal .Hebrew v0_33 = 7094 := ⟨rfl, rfl⟩

/-- Ezekiel 2:7 (Pym 39, 2217). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Het, .Dalet, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Yod],
    [.He, .Mem, .He]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 39 ∧ verseTotal .Hebrew v0_34 = 2217 := ⟨rfl, rfl⟩

/-- Ezekiel 2:8 (Pym 69, 5438). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Mem, .Resh, .Yod],
    [.Kaf, .Bet, .Yod, .Tav],
    [.He, .Mem, .Resh, .Yod],
    [.Pe, .Tsadi, .He],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 69 ∧ verseTotal .Hebrew v0_35 = 5438 := ⟨rfl, rfl⟩

/-- Ezekiel 2:9 (Pym 32, 1570). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Yod, .Dalet],
    [.Shin, .Lamed, .Vav, .Het, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Vav],
    [.Mem, .Gimel, .Lamed, .Tav],
    [.Samekh, .Pe, .Resh]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 32 ∧ verseTotal .Hebrew v0_36 = 1570 := ⟨rfl, rfl⟩

/-- Ezekiel 2:10 (Pym 51, 2754). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Resh, .Shin],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .He, .Yod, .Alef],
    [.Kaf, .Tav, .Vav, .Bet, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Vav, .Resh],
    [.Vav, .Kaf, .Tav, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .He],
    [.Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .He],
    [.Vav, .He, .Yod]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 51 ∧ verseTotal .Hebrew v0_37 = 2754 := ⟨rfl, rfl⟩

/-- Ezekiel 3:1 (Pym 57, 4085). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 57 ∧ verseTotal .Hebrew v0_38 = 4085 := ⟨rfl, rfl⟩

/-- Ezekiel 3:2 (Pym 27, 2010). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 27 ∧ verseTotal .Hebrew v0_39 = 2010 := ⟨rfl, rfl⟩

/-- Ezekiel 3:3 (Pym 75, 5041). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Ayin, .Yod, .KafFinal],
    [.Tav, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Bet, .Pe, .Yod],
    [.Kaf, .Dalet, .Bet, .Shin],
    [.Lamed, .Mem, .Tav, .Vav, .Qof]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 75 ∧ verseTotal .Hebrew v0_40 = 5041 := ⟨rfl, rfl⟩

/-- Ezekiel 3:4 (Pym 42, 2348). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .KafFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 42 ∧ verseTotal .Hebrew v0_41 = 2348 := ⟨rfl, rfl⟩

/-- Ezekiel 3:5 (Pym 41, 2969). -/
def v0_42 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Ayin, .Mem, .Qof, .Yod],
    [.Shin, .Pe, .He],
    [.Vav, .Kaf, .Bet, .Dalet, .Yod],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Alef, .Tav, .He],
    [.Shin, .Lamed, .Vav, .Het],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 41 ∧ verseTotal .Hebrew v0_42 = 2969 := ⟨rfl, rfl⟩

/-- Ezekiel 3:6 (Pym 70, 4573). -/
def v0_43 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Mem, .Qof, .Yod],
    [.Shin, .Pe, .He],
    [.Vav, .Kaf, .Bet, .Dalet, .Yod],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .KafFinal],
    [.He, .Mem, .He],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 70 ∧ verseTotal .Hebrew v0_43 = 4573 := ⟨rfl, rfl⟩

/-- Ezekiel 3:7 (Pym 68, 3969). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Bet, .Vav],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Alef, .Bet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod],
    [.Mem, .Tsadi, .Het],
    [.Vav, .Qof, .Shin, .Yod],
    [.Lamed, .Bet],
    [.He, .Mem, .He]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 68 ∧ verseTotal .Hebrew v0_44 = 3969 := ⟨rfl, rfl⟩

/-- Ezekiel 3:8 (Pym 45, 3769). -/
def v0_45 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tsadi, .Het, .KafFinal],
    [.Het, .Zayin, .Qof],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Mem, .Tsadi, .Het, .MemFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 45 ∧ verseTotal .Hebrew v0_45 = 3769 := ⟨rfl, rfl⟩

/-- Ezekiel 3:9 (Pym 52, 4934). -/
def v0_46 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Mem, .Yod, .Resh],
    [.Het, .Zayin, .Qof],
    [.Mem, .Tsadi, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Mem, .Tsadi, .Het, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Tav],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Resh, .Yod],
    [.He, .Mem, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 52 ∧ verseTotal .Hebrew v0_46 = 4934 := ⟨rfl, rfl⟩

/-- Ezekiel 3:10 (Pym 49, 2501). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Qof, .Het],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Bet, .Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Shin, .Mem, .Ayin]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 49 ∧ verseTotal .Hebrew v0_47 = 2501 := ⟨rfl, rfl⟩

/-- Ezekiel 3:11 (Pym 68, 2722). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .KafFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Het, .Dalet, .Lamed, .Vav]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 68 ∧ verseTotal .Hebrew v0_48 = 2722 := ⟨rfl, rfl⟩

/-- Ezekiel 3:12 (Pym 46, 2884). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Alef, .Nun, .Yod],
    [.Resh, .Vav, .Het],
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Het, .Resh, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Resh, .Ayin, .Shin],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 46 ∧ verseTotal .Hebrew v0_49 = 2884 := ⟨rfl, rfl⟩

/-- Ezekiel 3:13 (Pym 56, 4013). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Vav, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod],
    [.He, .Het, .Yod, .Vav, .Tav],
    [.Mem, .Shin, .Yod, .Qof, .Vav, .Tav],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Vav, .Tav, .He],
    [.Vav, .Qof, .Vav, .Lamed],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Tav, .MemFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Resh, .Ayin, .Shin],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 56 ∧ verseTotal .Hebrew v0_50 = 4013 := ⟨rfl, rfl⟩

/-- Ezekiel 3:14 (Pym 44, 2852). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het],
    [.Nun, .Shin, .Alef, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .Qof, .Het, .Nun, .Yod],
    [.Vav, .Alef, .Lamed, .KafFinal],
    [.Mem, .Resh],
    [.Bet, .Het, .Mem, .Tav],
    [.Resh, .Vav, .Het, .Yod],
    [.Vav, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod],
    [.Het, .Zayin, .Qof, .He]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 44 ∧ verseTotal .Hebrew v0_51 = 2852 := ⟨rfl, rfl⟩

/-- Ezekiel 3:15 (Pym 71, 5100). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Tav, .Lamed],
    [.Alef, .Bet, .Yod, .Bet],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .He, .Resh],
    [.Kaf, .Bet, .Resh],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 71 ∧ verseTotal .Hebrew v0_52 = 5100 := ⟨rfl, rfl⟩

/-- Ezekiel 3:16 (Pym 34, 1713). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .Tsadi, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 34 ∧ verseTotal .Hebrew v0_53 = 1713 := ⟨rfl, rfl⟩

/-- Ezekiel 3:17 (Pym 47, 4497). -/
def v0_54 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Tsadi, .Pe, .He],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Mem, .Pe, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Vav, .He, .Zayin, .He, .Resh, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 47 ∧ verseTotal .Hebrew v0_54 = 4497 := ⟨rfl, rfl⟩

/-- Ezekiel 3:18 (Pym 83, 7284). -/
def v0_55 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.He, .Zayin, .He, .Resh, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .He, .Zayin, .He, .Yod, .Resh],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Shin, .Ayin, .He],
    [.Lamed, .Het, .Yod, .Tav, .Vav],
    [.He, .Vav, .Alef],
    [.Resh, .Shin, .Ayin],
    [.Bet, .Ayin, .Vav, .Nun, .Vav],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Dalet, .Mem, .Vav],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Alef, .Bet, .Qof, .Shin]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 83 ∧ verseTotal .Hebrew v0_55 = 7284 := ⟨rfl, rfl⟩

/-- Ezekiel 3:19 (Pym 61, 5830). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.He, .Zayin, .He, .Resh, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet],
    [.Mem, .Resh, .Shin, .Ayin, .Vav],
    [.Vav, .Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Shin, .Ayin, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Ayin, .Vav, .Nun, .Vav],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.He, .Tsadi, .Lamed, .Tav]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 61 ∧ verseTotal .Hebrew v0_56 = 5830 := ⟨rfl, rfl⟩

/-- Ezekiel 3:20 (Pym 94, 7442). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Vav, .Bet],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .Tsadi, .Dalet, .Qof, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Lamed],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Zayin, .He, .Resh, .Tav, .Vav],
    [.Bet, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh, .NunFinal],
    [.Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Dalet, .Mem, .Vav],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Alef, .Bet, .Qof, .Shin]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 94 ∧ verseTotal .Hebrew v0_57 = 7442 := ⟨rfl, rfl⟩

/-- Ezekiel 3:21 (Pym 64, 4167). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.He, .Zayin, .He, .Resh, .Tav, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Het, .Tet, .Alef],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Het, .Tet, .Alef],
    [.Het, .Yod, .Vav],
    [.Yod, .Het, .Yod, .He],
    [.Kaf, .Yod],
    [.Nun, .Zayin, .He, .Resh],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.He, .Tsadi, .Lamed, .Tav]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 64 ∧ verseTotal .Hebrew v0_58 = 4167 := ⟨rfl, rfl⟩

/-- Ezekiel 3:22 (Pym 46, 2639). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Vav, .MemFinal],
    [.Tsadi, .Alef],
    [.Alef, .Lamed],
    [.He, .Bet, .Qof, .Ayin, .He],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Vav, .Tav, .KafFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 46 ∧ verseTotal .Hebrew v0_59 = 2639 := ⟨rfl, rfl⟩

/-- Ezekiel 3:23 (Pym 63, 3150). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Vav, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.He, .Bet, .Qof, .Ayin, .He],
    [.Vav, .He, .Nun, .He],
    [.Shin, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Dalet],
    [.Kaf, .Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Nun, .He, .Resh],
    [.Kaf, .Bet, .Resh],
    [.Vav, .Alef, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 63 ∧ verseTotal .Hebrew v0_60 = 3150 := ⟨rfl, rfl⟩

/-- Ezekiel 3:24 (Pym 52, 3620). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Bet, .Yod],
    [.Resh, .Vav, .Het],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Alef],
    [.He, .Samekh, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 52 ∧ verseTotal .Hebrew v0_61 = 3620 := ⟨rfl, rfl⟩

/-- Ezekiel 3:25 (Pym 46, 3069). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Bet, .Vav, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Samekh, .Resh, .Vav, .KafFinal],
    [.Bet, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 46 ∧ verseTotal .Hebrew v0_62 = 3069 := ⟨rfl, rfl⟩

/-- Ezekiel 3:26 (Pym 52, 2834). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .KafFinal],
    [.Alef, .Dalet, .Bet, .Yod, .Qof],
    [.Alef, .Lamed],
    [.Het, .Kaf, .KafFinal],
    [.Vav, .Nun, .Alef, .Lamed, .Mem, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Mem, .Vav, .Kaf, .Yod, .Het],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Resh, .Yod],
    [.He, .Mem, .He]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 52 ∧ verseTotal .Hebrew v0_63 = 2834 := ⟨rfl, rfl⟩

/-- Ezekiel 3:27 (Pym 70, 4423). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Alef, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Mem, .Ayin],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Vav, .He, .Het, .Dalet, .Lamed],
    [.Yod, .Het, .Dalet, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Resh, .Yod],
    [.He, .Mem, .He]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 70 ∧ verseTotal .Hebrew v0_64 = 4423 := ⟨rfl, rfl⟩

/-- Ezekiel 4:1 (Pym 51, 4119). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Lamed, .Bet, .Nun, .He],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Het, .Qof, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Ayin, .Yod, .Resh],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 51 ∧ verseTotal .Hebrew v0_65 = 4119 := ⟨rfl, rfl⟩

/-- Ezekiel 4:2 (Pym 68, 5350). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Bet, .Nun, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Dalet, .Yod, .Qof],
    [.Vav, .Shin, .Pe, .Kaf, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Samekh, .Lamed, .Lamed, .He],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Het, .Nun, .Vav, .Tav],
    [.Vav, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 68 ∧ verseTotal .Hebrew v0_66 = 5350 := ⟨rfl, rfl⟩

/-- Ezekiel 4:3 (Pym 94, 7600). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Mem, .Het, .Bet, .Tav],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Vav, .Tav, .He],
    [.Qof, .Yod, .Resh],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Kaf, .Yod, .Nun, .Tav, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Tsadi, .Resh, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Vav, .Tav],
    [.He, .Yod, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 94 ∧ verseTotal .Hebrew v0_67 = 7600 := ⟨rfl, rfl⟩

/-- Ezekiel 4:4 (Pym 68, 6768). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet, .KafFinal],
    [.He, .Shin, .Mem, .Alef, .Lamed, .Yod],
    [.Vav, .Shin, .Mem, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .Shin, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .MemFinal]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 68 ∧ verseTotal .Hebrew v0_68 = 6768 := ⟨rfl, rfl⟩

/-- Ezekiel 4:5 (Pym 60, 6209). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Lamed, .Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 60 ∧ verseTotal .Hebrew v0_69 = 6209 := ⟨rfl, rfl⟩

/-- Ezekiel 4:6 (Pym 78, 6633). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He],
    [.Vav, .Shin, .Kaf, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet, .KafFinal],
    [.He, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .Nun, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Shin, .Nun, .He],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Shin, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 78 ∧ verseTotal .Hebrew v0_70 = 6633 := ⟨rfl, rfl⟩

/-- Ezekiel 4:7 (Pym 40, 2875). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .Kaf, .Yod, .NunFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Het, .Shin, .Vav, .Pe, .He],
    [.Vav, .Nun, .Bet, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 40 ∧ verseTotal .Hebrew v0_71 = 2875 := ⟨rfl, rfl⟩

/-- Ezekiel 4:8 (Pym 49, 3391). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Bet, .Vav, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Pe, .KafFinal],
    [.Mem, .Tsadi, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .KafFinal],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav, .KafFinal],
    [.Yod, .Mem, .Yod],
    [.Mem, .Tsadi, .Vav, .Resh, .KafFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 49 ∧ verseTotal .Hebrew v0_72 = 3391 := ⟨rfl, rfl⟩

/-- Ezekiel 4:9 (Pym 115, 9243). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Het, .Tet, .Yod, .NunFinal],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Pe, .Vav, .Lamed],
    [.Vav, .Ayin, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Dalet, .Het, .NunFinal],
    [.Vav, .Kaf, .Samekh, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Alef, .Het, .Dalet],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Lamed, .Het, .MemFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Shin, .Vav, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet, .KafFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 115 ∧ verseTotal .Hebrew v0_73 = 9243 := ⟨rfl, rfl⟩

/-- Ezekiel 4:10 (Pym 46, 4300). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Kaf, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Bet, .Mem, .Shin, .Qof, .Vav, .Lamed],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Mem, .Ayin, .Tav],
    [.Ayin, .Dalet],
    [.Ayin, .Tav],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 46 ∧ verseTotal .Hebrew v0_74 = 4300 := ⟨rfl, rfl⟩

/-- Ezekiel 4:11 (Pym 33, 4993). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Vav, .Resh, .He],
    [.Tav, .Shin, .Tav, .He],
    [.Shin, .Shin, .Yod, .Tav],
    [.He, .He, .Yod, .NunFinal],
    [.Mem, .Ayin, .Tav],
    [.Ayin, .Dalet],
    [.Ayin, .Tav],
    [.Tav, .Shin, .Tav, .He]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 33 ∧ verseTotal .Hebrew v0_75 = 4993 := ⟨rfl, rfl⟩

/-- Ezekiel 4:12 (Pym 43, 2986). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Gimel, .Tav],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Bet, .Gimel, .Lamed, .Lamed, .Yod],
    [.Tsadi, .Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Tav, .Ayin, .Gimel, .Nun, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 43 ∧ verseTotal .Hebrew v0_76 = 2986 := ⟨rfl, rfl⟩

/-- Ezekiel 4:13 (Pym 49, 2532). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Lamed, .Het, .Mem, .MemFinal],
    [.Tet, .Mem, .Alef],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Yod, .Het, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 49 ∧ verseTotal .Hebrew v0_77 = 2532 := ⟨rfl, rfl⟩

/-- Ezekiel 4:14 (Pym 73, 3544). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Tet, .Mem, .Alef, .He],
    [.Vav, .Nun, .Bet, .Lamed, .He],
    [.Vav, .Tet, .Resh, .Pe, .He],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Alef],
    [.Bet, .Pe, .Yod],
    [.Bet, .Shin, .Resh],
    [.Pe, .Gimel, .Vav, .Lamed]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 73 ∧ verseTotal .Hebrew v0_78 = 3544 := ⟨rfl, rfl⟩

/-- Ezekiel 4:15 (Pym 55, 4749). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .Ayin, .Yod],
    [.He, .Bet, .Qof, .Resh],
    [.Tav, .Het, .Tav],
    [.Gimel, .Lamed, .Lamed, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Lamed, .Het, .Mem, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 55 ∧ verseTotal .Hebrew v0_79 = 4749 := ⟨rfl, rfl⟩

/-- Ezekiel 4:16 (Pym 73, 4175). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Bet, .Resh],
    [.Mem, .Tet, .He],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Vav, .Bet, .Dalet, .Alef, .Gimel, .He],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Vav, .Resh, .He],
    [.Vav, .Bet, .Shin, .Mem, .Mem, .Vav, .NunFinal],
    [.Yod, .Shin, .Tav, .Vav]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 73 ∧ verseTotal .Hebrew v0_80 = 4175 := ⟨rfl, rfl⟩

/-- Ezekiel 4:17 (Pym 39, 1762). -/
def v0_81 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Het, .Samekh, .Resh, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Mem, .Vav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Nun, .Mem, .Qof, .Vav],
    [.Bet, .Ayin, .Vav, .Nun, .MemFinal]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 39 ∧ verseTotal .Hebrew v0_81 = 1762 := ⟨rfl, rfl⟩

/-- Ezekiel 5:1 (Pym 76, 5610). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Het, .Resh, .Bet],
    [.Het, .Dalet, .He],
    [.Tav, .Ayin, .Resh],
    [.He, .Gimel, .Lamed, .Bet, .Yod, .MemFinal],
    [.Tav, .Qof, .Het, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Ayin, .Bet, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Zayin, .Qof, .Nun, .KafFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Vav, .Het, .Lamed, .Qof, .Tav, .MemFinal]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 76 ∧ verseTotal .Hebrew v0_82 = 5610 := ⟨rfl, rfl⟩

/-- Ezekiel 5:2 (Pym 92, 9356). -/
def v0_83 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Bet, .Alef, .Vav, .Resh],
    [.Tav, .Bet, .Ayin, .Yod, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Kaf, .Mem, .Lamed, .Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.He, .Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Tav, .Kaf, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .He],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Tav, .Zayin, .Resh, .He],
    [.Lamed, .Resh, .Vav, .Het],
    [.Vav, .Het, .Resh, .Bet],
    [.Alef, .Resh, .Yod, .Qof],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 92 ∧ verseTotal .Hebrew v0_83 = 9356 := ⟨rfl, rfl⟩

/-- Ezekiel 5:3 (Pym 30, 2750). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Shin, .MemFinal],
    [.Mem, .Ayin, .Tet],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Vav, .Tsadi, .Resh, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Kaf, .Nun, .Pe, .Yod, .KafFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 30 ∧ verseTotal .Hebrew v0_84 = 2750 := ⟨rfl, rfl⟩

/-- Ezekiel 5:4 (Pym 60, 6342). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Qof, .Het],
    [.Vav, .He, .Shin, .Lamed, .Kaf, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin],
    [.Vav, .Shin, .Resh, .Pe, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Mem, .Mem, .Nun, .Vav],
    [.Tav, .Tsadi, .Alef],
    [.Alef, .Shin],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 60 ∧ verseTotal .Hebrew v0_85 = 6342 := ⟨rfl, rfl⟩

/-- Ezekiel 5:5 (Pym 50, 3796). -/
def v0_86 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Shin, .Mem, .Tav, .Yod, .He],
    [.Vav, .Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .He],
    [.Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 50 ∧ verseTotal .Hebrew v0_86 = 3796 := ⟨rfl, rfl⟩

/-- Ezekiel 5:6 (Pym 77, 6211). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Resh],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Lamed, .Resh, .Shin, .Ayin, .He],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Qof, .Vav, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .He],
    [.Kaf, .Yod],
    [.Bet, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Vav, .Het, .Qof, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 77 ∧ verseTotal .Hebrew v0_87 = 6211 := ⟨rfl, rfl⟩

/-- Ezekiel 5:7 (Pym 102, 7127). -/
def v0_88 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Nun, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Het, .Qof, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Vav, .Kaf, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 102 ∧ verseTotal .Hebrew v0_88 = 7127 := ⟨rfl, rfl⟩

/-- Ezekiel 5:8 (Pym 56, 2763). -/
def v0_89 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 56 ∧ verseTotal .Hebrew v0_89 = 2763 := ⟨rfl, rfl⟩

/-- Ezekiel 5:9 (Pym 51, 5095). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Mem, .He, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Ayin, .NunFinal],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 51 ∧ verseTotal .Hebrew v0_90 = 5095 := ⟨rfl, rfl⟩

/-- Ezekiel 5:10 (Pym 71, 5316). -/
def v0_91 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Bet, .Vav, .Tav],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Resh, .Vav, .Het]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 71 ∧ verseTotal .Hebrew v0_91 = 5316 := ⟨rfl, rfl⟩

/-- Ezekiel 5:11 (Pym 91, 4673). -/
def v0_92 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Tet, .Mem, .Alef, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Gimel, .Resh, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Het, .Mem, .Vav, .Lamed]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 91 ∧ verseTotal .Hebrew v0_92 = 4673 := ⟨rfl, rfl⟩

/-- Ezekiel 5:12 (Pym 84, 6782). -/
def v0_93 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .Tav, .Yod, .KafFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .Mem, .Vav, .Tav, .Vav],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Shin, .Lamed, .Yod, .Shin, .Yod, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Resh, .Vav, .Het],
    [.Alef, .Zayin, .Resh, .He],
    [.Vav, .Het, .Resh, .Bet],
    [.Alef, .Resh, .Yod, .Qof],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 84 ∧ verseTotal .Hebrew v0_93 = 6782 := ⟨rfl, rfl⟩

/-- Ezekiel 5:13 (Pym 64, 4016). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .He],
    [.Alef, .Pe, .Yod],
    [.Vav, .He, .Nun, .Het, .Vav, .Tav, .Yod],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .MemFinal],
    [.Vav, .He, .Nun, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Bet, .Qof, .Nun, .Alef, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed, .Vav, .Tav, .Yod],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .MemFinal]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 64 ∧ verseTotal .Hebrew v0_94 = 4016 := ⟨rfl, rfl⟩

/-- Ezekiel 5:14 (Pym 43, 2621). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .KafFinal],
    [.Lamed, .Het, .Resh, .Bet, .He],
    [.Vav, .Lamed, .Het, .Resh, .Pe, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Bet, .Resh]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 43 ∧ verseTotal .Hebrew v0_95 = 2621 := ⟨rfl, rfl⟩

/-- Ezekiel 5:15 (Pym 83, 5611). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Het, .Resh, .Pe, .He],
    [.Vav, .Gimel, .Dalet, .Vav, .Pe, .He],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Vav, .Mem, .Shin, .Mem, .He],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Bet, .Ayin, .Shin, .Vav, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Bet, .Alef, .PeFinal],
    [.Vav, .Bet, .Het, .Mem, .He],
    [.Vav, .Bet, .Tav, .Kaf, .Het, .Vav, .Tav],
    [.Het, .Mem, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 83 ∧ verseTotal .Hebrew v0_96 = 5611 := ⟨rfl, rfl⟩

/-- Ezekiel 5:16 (Pym 78, 6632). -/
def v0_97 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Lamed, .Het, .Yod],
    [.Alef, .Tav],
    [.Het, .Tsadi, .Yod],
    [.He, .Resh, .Ayin, .Bet],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Shin, .Lamed, .Het],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Shin, .Het, .Tav, .Kaf, .MemFinal],
    [.Vav, .Resh, .Ayin, .Bet],
    [.Alef, .Samekh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Bet, .Resh, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Tet, .He],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 78 ∧ verseTotal .Hebrew v0_97 = 6632 := ⟨rfl, rfl⟩

/-- Ezekiel 5:17 (Pym 63, 3505). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Resh, .Ayin, .Bet],
    [.Vav, .Het, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Vav, .Shin, .Kaf, .Lamed, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Vav, .Dalet, .MemFinal],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Bet, .KafFinal],
    [.Vav, .Het, .Resh, .Bet],
    [.Alef, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 63 ∧ verseTotal .Hebrew v0_98 = 3505 := ⟨rfl, rfl⟩

/-- Ezekiel 6:1 (Pym 18, 575). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 18 ∧ verseTotal .Hebrew v0_99 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 6:2 (Pym 32, 1544). -/
def v0_100 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Nun, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 32 ∧ verseTotal .Hebrew v0_100 = 1544 := ⟨rfl, rfl⟩

/-- Ezekiel 6:3 (Pym 98, 5546). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Lamed, .Alef, .Pe, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Alef, .Yod, .Tav],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Bet, .Mem, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 98 ∧ verseTotal .Hebrew v0_101 = 5546 := ⟨rfl, rfl⟩

/-- Ezekiel 6:4 (Pym 49, 2645). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Vav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Shin, .Bet, .Resh, .Vav],
    [.Het, .Mem, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod],
    [.Het, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 49 ∧ verseTotal .Hebrew v0_102 = 2645 := ⟨rfl, rfl⟩

/-- Ezekiel 6:5 (Pym 61, 5180). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Gimel, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Zayin, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 61 ∧ verseTotal .Hebrew v0_103 = 5180 := ⟨rfl, rfl⟩

/-- Ezekiel 6:6 (Pym 101, 6806). -/
def v0_104 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Het, .Resh, .Bet, .Nun, .He],
    [.Vav, .He, .Bet, .Mem, .Vav, .Tav],
    [.Tav, .Yod, .Shin, .Mem, .Nun, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Het, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Alef, .Shin, .Mem, .Vav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Shin, .Bet, .Resh, .Vav],
    [.Vav, .Nun, .Shin, .Bet, .Tav, .Vav],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Gimel, .Dalet, .Ayin, .Vav],
    [.Het, .Mem, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Mem, .Het, .Vav],
    [.Mem, .Ayin, .Shin, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 101 ∧ verseTotal .Hebrew v0_104 = 6806 := ⟨rfl, rfl⟩

/-- Ezekiel 6:7 (Pym 28, 1369). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Lamed],
    [.Het, .Lamed, .Lamed],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 28 ∧ verseTotal .Hebrew v0_105 = 1369 := ⟨rfl, rfl⟩

/-- Ezekiel 6:8 (Pym 43, 3339). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tav, .Resh, .Tav, .Yod],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Pe, .Lamed, .Yod, .Tet, .Yod],
    [.Het, .Resh, .Bet],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .He, .Zayin, .Resh, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 43 ∧ verseTotal .Hebrew v0_106 = 3339 := ⟨rfl, rfl⟩

/-- Ezekiel 6:9 (Pym 118, 9398). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Zayin, .Vav, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.He, .Zayin, .Nun, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Qof, .Tet, .Vav],
    [.Bet, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 118 ∧ verseTotal .Hebrew v0_107 = 9398 := ⟨rfl, rfl⟩

/-- Ezekiel 6:10 (Pym 42, 2563). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Alef, .Lamed],
    [.Het, .Nun, .MemFinal],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 42 ∧ verseTotal .Hebrew v0_108 = 2563 := ⟨rfl, rfl⟩

/-- Ezekiel 6:11 (Pym 77, 5317). -/
def v0_109 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Kaf, .He],
    [.Bet, .Kaf, .Pe, .KafFinal],
    [.Vav, .Resh, .Qof, .Ayin],
    [.Bet, .Resh, .Gimel, .Lamed, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Het],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Yod, .Pe, .Lamed, .Vav]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 77 ∧ verseTotal .Hebrew v0_109 = 5317 := ⟨rfl, rfl⟩

/-- Ezekiel 6:12 (Pym 59, 4265). -/
def v0_110 : VerseOf .Hebrew := [
    [.He, .Resh, .Het, .Vav, .Qof],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .He, .Qof, .Resh, .Vav, .Bet],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Vav, .He, .Nun, .Shin, .Alef, .Resh],
    [.Vav, .He, .Nun, .Tsadi, .Vav, .Resh],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Kaf, .Lamed, .Yod, .Tav, .Yod],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .MemFinal]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 59 ∧ verseTotal .Hebrew v0_110 = 4265 := ⟨rfl, rfl⟩

/-- Ezekiel 6:13 (Pym 130, 8774). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Het, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Ayin, .He],
    [.Resh, .Mem, .He],
    [.Bet, .Kaf, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Ayin, .Bet, .Tav, .He],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Kaf, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 130 ∧ verseTotal .Hebrew v0_111 = 8774 := ⟨rfl, rfl⟩

/-- Ezekiel 6:14 (Pym 72, 5205). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tet, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Mem, .Shin, .Mem, .He],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Lamed, .Tav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 72 ∧ verseTotal .Hebrew v0_112 = 5205 := ⟨rfl, rfl⟩

/-- Ezekiel 7:1 (Pym 18, 575). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 18 ∧ verseTotal .Hebrew v0_113 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 7:2 (Pym 55, 3895). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .TsadiFinal],
    [.Bet, .Alef],
    [.He, .Qof, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Kaf, .Nun, .Pe, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 55 ∧ verseTotal .Hebrew v0_114 = 3895 := ⟨rfl, rfl⟩

/-- Ezekiel 7:3 (Pym 54, 5121). -/
def v0_115 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.He, .Qof, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Pe, .Yod],
    [.Bet, .KafFinal],
    [.Vav, .Shin, .Pe, .Tet, .Tav, .Yod, .KafFinal],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 54 ∧ verseTotal .Hebrew v0_115 = 5121 := ⟨rfl, rfl⟩

/-- Ezekiel 7:4 (Pym 71, 4258). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Mem, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 71 ∧ verseTotal .Hebrew v0_116 = 4258 := ⟨rfl, rfl⟩

/-- Ezekiel 7:5 (Pym 28, 1384). -/
def v0_117 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Ayin, .He],
    [.Alef, .Het, .Tav],
    [.Resh, .Ayin, .He],
    [.He, .Nun, .He],
    [.Bet, .Alef, .He]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 28 ∧ verseTotal .Hebrew v0_117 = 1384 := ⟨rfl, rfl⟩

/-- Ezekiel 7:6 (Pym 23, 725). -/
def v0_118 : VerseOf .Hebrew := [
    [.Qof, .TsadiFinal],
    [.Bet, .Alef],
    [.Bet, .Alef],
    [.He, .Qof, .TsadiFinal],
    [.He, .Qof, .Yod, .TsadiFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Bet, .Alef, .He]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 23 ∧ verseTotal .Hebrew v0_118 = 725 := ⟨rfl, rfl⟩

/-- Ezekiel 7:7 (Pym 48, 2317). -/
def v0_119 : VerseOf .Hebrew := [
    [.Bet, .Alef, .He],
    [.He, .Tsadi, .Pe, .Yod, .Resh, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef],
    [.He, .Ayin, .Tav],
    [.Qof, .Resh, .Vav, .Bet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .He, .Vav, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Dalet],
    [.He, .Resh, .Yod, .MemFinal]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 48 ∧ verseTotal .Hebrew v0_119 = 2317 := ⟨rfl, rfl⟩

/-- Ezekiel 7:8 (Pym 66, 5867). -/
def v0_120 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Mem, .Qof, .Resh, .Vav, .Bet],
    [.Alef, .Shin, .Pe, .Vav, .KafFinal],
    [.Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Kaf, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Pe, .Yod],
    [.Bet, .KafFinal],
    [.Vav, .Shin, .Pe, .Tet, .Tav, .Yod, .KafFinal],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 66 ∧ verseTotal .Hebrew v0_120 = 5867 := ⟨rfl, rfl⟩

/-- Ezekiel 7:9 (Pym 69, 4183). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Mem, .Vav, .Lamed],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .He]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 69 ∧ verseTotal .Hebrew v0_121 = 4183 := ⟨rfl, rfl⟩

/-- Ezekiel 7:10 (Pym 36, 1274). -/
def v0_122 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Nun, .He],
    [.Bet, .Alef, .He],
    [.Yod, .Tsadi, .Alef, .He],
    [.He, .Tsadi, .Pe, .Resh, .He],
    [.Tsadi, .TsadiFinal],
    [.He, .Mem, .Tet, .He],
    [.Pe, .Resh, .Het],
    [.He, .Zayin, .Dalet, .Vav, .NunFinal]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 36 ∧ verseTotal .Hebrew v0_122 = 1274 := ⟨rfl, rfl⟩

/-- Ezekiel 7:11 (Pym 43, 1547). -/
def v0_123 : VerseOf .Hebrew := [
    [.He, .Het, .Mem, .Samekh],
    [.Qof, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.Mem, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .He, .Mem, .Vav, .Nun, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .He, .Mem, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .He],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 43 ∧ verseTotal .Hebrew v0_123 = 1547 := ⟨rfl, rfl⟩

/-- Ezekiel 7:12 (Pym 52, 2414). -/
def v0_124 : VerseOf .Hebrew := [
    [.Bet, .Alef],
    [.He, .Ayin, .Tav],
    [.He, .Gimel, .Yod, .Ayin],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Qof, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Mem, .Het],
    [.Vav, .He, .Mem, .Vav, .Kaf, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Tav, .Alef, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 52 ∧ verseTotal .Hebrew v0_124 = 2414 := ⟨rfl, rfl⟩

/-- Ezekiel 7:13 (Pym 75, 3674). -/
def v0_125 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Mem, .Vav, .Kaf, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Mem, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Bet, .Het, .Yod, .Yod, .MemFinal],
    [.Het, .Yod, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Vav, .Nun, .Vav],
    [.Het, .Yod, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Het, .Zayin, .Qof, .Vav]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 75 ∧ verseTotal .Hebrew v0_125 = 3674 := ⟨rfl, rfl⟩

/-- Ezekiel 7:14 (Pym 46, 2066). -/
def v0_126 : VerseOf .Hebrew := [
    [.Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Tav, .Qof, .Vav, .Ayin],
    [.Vav, .He, .Kaf, .Yod, .NunFinal],
    [.He, .Kaf, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Kaf, .Yod],
    [.Het, .Resh, .Vav, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 46 ∧ verseTotal .Hebrew v0_126 = 2066 := ⟨rfl, rfl⟩

/-- Ezekiel 7:15 (Pym 58, 4143). -/
def v0_127 : VerseOf .Hebrew := [
    [.He, .Het, .Resh, .Bet],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Vav, .He, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Resh, .Ayin, .Bet],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Resh, .Ayin, .Bet],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .Vav]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 58 ∧ verseTotal .Hebrew v0_127 = 4143 := ⟨rfl, rfl⟩

/-- Ezekiel 7:16 (Pym 49, 2140). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Tet, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .Yod, .He, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod, .Vav, .Nun, .Yod],
    [.He, .Gimel, .Alef, .Yod, .Vav, .Tav],
    [.Kaf, .Lamed, .MemFinal],
    [.He, .Mem, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Vav, .Nun, .Vav]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 49 ∧ verseTotal .Hebrew v0_128 = 2140 := ⟨rfl, rfl⟩

/-- Ezekiel 7:17 (Pym 29, 1787). -/
def v0_129 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Yod, .Dalet, .Yod, .MemFinal],
    [.Tav, .Resh, .Pe, .Yod, .Nun, .He],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Tav, .Lamed, .Kaf, .Nun, .He],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 29 ∧ verseTotal .Hebrew v0_129 = 1787 := ⟨rfl, rfl⟩

/-- Ezekiel 7:18 (Pym 50, 3724). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Het, .Gimel, .Resh, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Tav, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Pe, .Lamed, .Tsadi, .Vav, .Tav],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Bet, .Vav, .Shin, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Qof, .Resh, .Het, .He]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 50 ∧ verseTotal .Hebrew v0_130 = 3724 := ⟨rfl, rfl⟩

/-- Ezekiel 7:19 (Pym 100, 4375). -/
def v0_131 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .Pe, .MemFinal],
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Vav, .Zayin, .He, .Bet, .MemFinal],
    [.Lamed, .Nun, .Dalet, .He],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Samekh, .Pe, .MemFinal],
    [.Vav, .Zayin, .He, .Bet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Vav, .Mem, .Ayin, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.He, .Yod, .He]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 100 ∧ verseTotal .Hebrew v0_131 = 4375 := ⟨rfl, rfl⟩

/-- Ezekiel 7:20 (Pym 56, 3868). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Yod],
    [.Ayin, .Dalet, .Yod, .Vav],
    [.Lamed, .Gimel, .Alef, .Vav, .NunFinal],
    [.Shin, .Mem, .He, .Vav],
    [.Vav, .Tsadi, .Lamed, .Mem, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .MemFinal],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Nun, .Tav, .Tav, .Yod, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Nun, .Dalet, .He]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 56 ∧ verseTotal .Hebrew v0_132 = 3868 := ⟨rfl, rfl⟩

/-- Ezekiel 7:21 (Pym 36, 2570). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod, .Vav],
    [.Bet, .Yod, .Dalet],
    [.He, .Zayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Zayin],
    [.Vav, .Lamed, .Resh, .Shin, .Ayin, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Vav, .Het, .Lamed, .Lamed, .He]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 36 ∧ verseTotal .Hebrew v0_133 = 2570 := ⟨rfl, rfl⟩

/-- Ezekiel 7:22 (Pym 43, 1968). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Bet, .Vav, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Mem, .He, .MemFinal],
    [.Vav, .Het, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .Nun, .Yod],
    [.Vav, .Bet, .Alef, .Vav],
    [.Bet, .He],
    [.Pe, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Het, .Lamed, .Lamed, .Vav, .He]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 43 ∧ verseTotal .Hebrew v0_134 = 1968 := ⟨rfl, rfl⟩

/-- Ezekiel 7:23 (Pym 38, 2486). -/
def v0_135 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.He, .Resh, .Tav, .Vav, .Qof],
    [.Kaf, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Lamed, .Alef, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Mem, .Lamed, .Alef, .He],
    [.Het, .Mem, .Samekh]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 38 ∧ verseTotal .Hebrew v0_135 = 2486 := ⟨rfl, rfl⟩

/-- Ezekiel 7:24 (Pym 51, 3652). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Resh, .Ayin, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Nun, .Het, .Lamed, .Vav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 51 ∧ verseTotal .Hebrew v0_136 = 3652 := ⟨rfl, rfl⟩

/-- Ezekiel 7:25 (Pym 19, 1049). -/
def v0_137 : VerseOf .Hebrew := [
    [.Qof, .Pe, .Dalet, .He],
    [.Bet, .Alef],
    [.Vav, .Bet, .Qof, .Shin, .Vav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 19 ∧ verseTotal .Hebrew v0_137 = 1049 := ⟨rfl, rfl⟩

/-- Ezekiel 7:26 (Pym 65, 3979). -/
def v0_138 : VerseOf .Hebrew := [
    [.He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Vav, .He],
    [.Tav, .Bet, .Vav, .Alef],
    [.Vav, .Shin, .Mem, .Ayin, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Ayin, .He],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Bet, .Qof, .Shin, .Vav],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Mem, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Tav, .Vav, .Resh, .He],
    [.Tav, .Alef, .Bet, .Dalet],
    [.Mem, .Kaf, .He, .NunFinal],
    [.Vav, .Ayin, .Tsadi, .He],
    [.Mem, .Zayin, .Qof, .Nun, .Yod, .MemFinal]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 65 ∧ verseTotal .Hebrew v0_138 = 3979 := ⟨rfl, rfl⟩

/-- Ezekiel 7:27 (Pym 79, 4822). -/
def v0_139 : VerseOf .Hebrew := [
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Tav, .Alef, .Bet, .Lamed],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Yod, .Lamed, .Bet, .Shin],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Yod, .Dalet, .Yod],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Bet, .He, .Lamed, .Nun, .He],
    [.Mem, .Dalet, .Resh, .Kaf, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Bet, .Mem, .Shin, .Pe, .Tet, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Pe, .Tet, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 79 ∧ verseTotal .Hebrew v0_139 = 4822 := ⟨rfl, rfl⟩

/-- Ezekiel 8:1 (Pym 77, 5327). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Shin, .Yod, .Tav],
    [.Bet, .Shin, .Shin, .Yod],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Alef, .Nun, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Bet, .Yod, .Tav, .Yod],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .Dalet],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 77 ∧ verseTotal .Hebrew v0_140 = 5327 := ⟨rfl, rfl⟩

/-- Ezekiel 8:2 (Pym 68, 4228). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin],
    [.Mem, .Mem, .Resh, .Alef, .He],
    [.Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Alef, .Shin],
    [.Vav, .Mem, .Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Zayin, .He, .Resh],
    [.Kaf, .Ayin, .Yod, .NunFinal],
    [.He, .Het, .Shin, .Mem, .Lamed, .He]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 68 ∧ verseTotal .Hebrew v0_141 = 4228 := ⟨rfl, rfl⟩

/-- Ezekiel 8:3 (Pym 125, 10557). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Yod, .Dalet],
    [.Vav, .Yod, .Qof, .Het, .Nun, .Yod],
    [.Bet, .Tsadi, .Yod, .Tsadi, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Vav, .Tav, .Shin, .Alef],
    [.Alef, .Tav, .Yod],
    [.Resh, .Vav, .Het],
    [.Bet, .Yod, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Tav, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Mem, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.He, .Pe, .Vav, .Nun, .He],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Mem, .Vav, .Shin, .Bet],
    [.Samekh, .Mem, .Lamed],
    [.He, .Qof, .Nun, .Alef, .He],
    [.He, .Mem, .Qof, .Nun, .He]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 125 ∧ verseTotal .Hebrew v0_142 = 10557 := ⟨rfl, rfl⟩

/-- Ezekiel 8:4 (Pym 37, 2592). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Shin, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Bet, .Qof, .Ayin, .He]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 37 ∧ verseTotal .Hebrew v0_143 = 2592 := ⟨rfl, rfl⟩

/-- Ezekiel 8:5 (Pym 79, 3577). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Alef, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Mem, .Lamed],
    [.He, .Qof, .Nun, .Alef, .He],
    [.He, .Zayin, .He],
    [.Bet, .Bet, .Alef, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 79 ∧ verseTotal .Hebrew v0_144 = 3577 := ⟨rfl, rfl⟩

/-- Ezekiel 8:6 (Pym 91, 8467). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Resh, .Alef, .He],
    [.Alef, .Tav, .He],
    [.Mem, .He, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Pe, .He],
    [.Lamed, .Resh, .Het, .Qof, .He],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Tav, .Shin, .Vav, .Bet],
    [.Tav, .Resh, .Alef, .He],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 91 ∧ verseTotal .Hebrew v0_145 = 8467 := ⟨rfl, rfl⟩

/-- Ezekiel 8:7 (Pym 34, 2064). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.He, .Het, .Tsadi, .Resh],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Het, .Resh],
    [.Alef, .Het, .Dalet],
    [.Bet, .Qof, .Yod, .Resh]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 34 ∧ verseTotal .Hebrew v0_146 = 2064 := ⟨rfl, rfl⟩

/-- Ezekiel 8:8 (Pym 41, 2860). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Tav, .Resh],
    [.Nun, .Alef],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .Alef, .Het, .Tav, .Resh],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Pe, .Tav, .Het],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 41 ∧ verseTotal .Hebrew v0_147 = 2860 := ⟨rfl, rfl⟩

/-- Ezekiel 8:9 (Pym 39, 3535). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Alef],
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Pe, .He]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 39 ∧ verseTotal .Hebrew v0_148 = 3535 := ⟨rfl, rfl⟩

/-- Ezekiel 8:10 (Pym 66, 4099). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Vav, .Alef],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Lamed],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Resh, .Mem, .Shin],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Shin, .Qof, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Het, .Qof, .He],
    [.Ayin, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 66 ∧ verseTotal .Hebrew v0_149 = 4099 := ⟨rfl, rfl⟩

/-- Ezekiel 8:11 (Pym 83, 6196). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Zayin, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Qof, .Tet, .Resh, .Tav, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Ayin, .Tav, .Resh],
    [.Ayin, .Nun, .NunFinal],
    [.He, .Qof, .Tet, .Resh, .Tav],
    [.Ayin, .Lamed, .He]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 83 ∧ verseTotal .Hebrew v0_150 = 6196 := ⟨rfl, rfl⟩

/-- Ezekiel 8:12 (Pym 89, 6566). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Resh, .Alef, .Yod, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Dalet, .Resh, .Yod],
    [.Mem, .Shin, .Kaf, .Yod, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Ayin, .Zayin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 89 ∧ verseTotal .Hebrew v0_151 = 6566 := ⟨rfl, rfl⟩

/-- Ezekiel 8:13 (Pym 40, 3990). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Shin, .Vav, .Bet],
    [.Tav, .Resh, .Alef, .He],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Ayin, .Shin, .Yod, .MemFinal]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 40 ∧ verseTotal .Hebrew v0_152 = 3990 := ⟨rfl, rfl⟩

/-- Ezekiel 8:14 (Pym 61, 5581). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Lamed],
    [.He, .Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .He, .Nun, .He],
    [.Shin, .MemFinal],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav, .Tav],
    [.Mem, .Bet, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Tav, .Mem, .Vav, .Zayin]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 61 ∧ verseTotal .Hebrew v0_153 = 5581 := ⟨rfl, rfl⟩

/-- Ezekiel 8:15 (Pym 44, 3808). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Resh, .Alef, .Yod, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Shin, .Vav, .Bet],
    [.Tav, .Resh, .Alef, .He],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Mem, .Alef, .Lamed, .He]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 44 ∧ verseTotal .Hebrew v0_154 = 3808 := ⟨rfl, rfl⟩

/-- Ezekiel 8:16 (Pym 118, 6826). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Het, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Pe, .Tav, .Het],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Alef, .Vav, .Lamed, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Qof, .Dalet, .Mem, .He],
    [.Vav, .He, .Mem, .He],
    [.Mem, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .MemFinal],
    [.Qof, .Dalet, .Mem, .He],
    [.Lamed, .Shin, .Mem, .Shin]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 118 ∧ verseTotal .Hebrew v0_155 = 6826 := ⟨rfl, rfl⟩

/-- Ezekiel 8:17 (Pym 103, 7532). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Resh, .Alef, .Yod, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Qof, .Lamed],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Pe, .He],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Samekh],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Nun, .Yod],
    [.Vav, .He, .Nun, .MemFinal],
    [.Shin, .Lamed, .Het, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .Mem, .Vav, .Resh, .He],
    [.Alef, .Lamed],
    [.Alef, .Pe, .MemFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 103 ∧ verseTotal .Hebrew v0_156 = 7532 := ⟨rfl, rfl⟩

/-- Ezekiel 8:18 (Pym 59, 2759). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Bet, .Het, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Mem, .Lamed],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 59 ∧ verseTotal .Hebrew v0_157 = 2759 := ⟨rfl, rfl⟩

/-- Ezekiel 9:1 (Pym 50, 3173). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Bet, .Vav],
    [.Pe, .Qof, .Dalet, .Vav, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Shin, .Het, .Tav, .Vav],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 50 ∧ verseTotal .Hebrew v0_158 = 3173 := ⟨rfl, rfl⟩

/-- Ezekiel 9:2 (Pym 112, 7359). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Shin, .Shin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Pe, .Nun, .He],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Pe, .Tsadi, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Shin],
    [.Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Qof, .Samekh, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Alef, .Tsadi, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Nun, .Het, .Shin, .Tav]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 112 ∧ verseTotal .Hebrew v0_159 = 7359 := ⟨rfl, rfl⟩

/-- Ezekiel 9:3 (Pym 82, 5784). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Ayin, .Lamed, .He],
    [.Mem, .Ayin, .Lamed],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Pe, .Tav, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Lamed, .Bet, .Shin],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Qof, .Samekh, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .Vav]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 82 ∧ verseTotal .Hebrew v0_160 = 5784 := ⟨rfl, rfl⟩

/-- Ezekiel 9:4 (Pym 91, 7331). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Vav],
    [.Ayin, .Bet, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Tav, .Vav, .Yod, .Tav],
    [.Tav, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Het, .Vav, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Nun, .Alef, .Nun, .Het, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Alef, .Nun, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Nun, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 91 ∧ verseTotal .Hebrew v0_161 = 7331 := ⟨rfl, rfl⟩

/-- Ezekiel 9:5 (Pym 49, 2494). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Lamed, .He],
    [.Alef, .Mem, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .He, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.Tav, .Het, .Samekh],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Mem, .Lamed, .Vav]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 49 ∧ verseTotal .Hebrew v0_162 = 2494 := ⟨rfl, rfl⟩

/-- Ezekiel 9:6 (Pym 95, 7667). -/
def v0_163 : VerseOf .Hebrew := [
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Het, .Vav, .Resh],
    [.Vav, .Bet, .Tav, .Vav, .Lamed, .He],
    [.Vav, .Tet, .PeFinal],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Tav, .He, .Resh, .Gimel, .Vav],
    [.Lamed, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Shin, .Vav],
    [.Vav, .Mem, .Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Tav, .Het, .Lamed, .Vav],
    [.Vav, .Yod, .Het, .Lamed, .Vav],
    [.Bet, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 95 ∧ verseTotal .Hebrew v0_163 = 7667 := ⟨rfl, rfl⟩

/-- Ezekiel 9:7 (Pym 54, 3057). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Tet, .Mem, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Tsadi, .Alef, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .He, .Kaf, .Vav],
    [.Bet, .Ayin, .Yod, .Resh]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 54 ∧ verseTotal .Hebrew v0_164 = 3057 := ⟨rfl, rfl⟩

/-- Ezekiel 9:8 (Pym 91, 7085). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Kaf, .Vav, .Tav, .MemFinal],
    [.Vav, .Nun, .Alef, .Shin, .Alef, .Resh],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Pe, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Vav, .Alef, .Zayin, .Ayin, .Qof],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Pe, .Kaf, .KafFinal],
    [.Alef, .Tav],
    [.Het, .Mem, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 91 ∧ verseTotal .Hebrew v0_165 = 7085 := ⟨rfl, rfl⟩

/-- Ezekiel 9:9 (Pym 91, 4214). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Mem, .Lamed, .Alef, .He],
    [.Mem, .Tet, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Zayin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .He]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 91 ∧ verseTotal .Hebrew v0_166 = 4214 := ⟨rfl, rfl⟩

/-- Ezekiel 9:10 (Pym 36, 2538). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Mem, .Lamed],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 36 ∧ verseTotal .Hebrew v0_167 = 2538 := ⟨rfl, rfl⟩

/-- Ezekiel 9:11 (Pym 55, 5055). -/
def v0_168 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Shin],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Samekh, .Tav],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .Vav],
    [.Mem, .Shin, .Yod, .Bet],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 55 ∧ verseTotal .Hebrew v0_168 = 5055 := ⟨rfl, rfl⟩

/-- Ezekiel 10:1 (Pym 59, 3705). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Resh, .Qof, .Yod, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Alef, .Bet, .NunFinal],
    [.Samekh, .Pe, .Yod, .Resh],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Kaf, .Samekh, .Alef],
    [.Nun, .Resh, .Alef, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 59 ∧ verseTotal .Hebrew v0_169 = 3705 := ⟨rfl, rfl⟩

/-- Ezekiel 10:2 (Pym 94, 5243). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Shin],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Nun, .Vav, .Tav],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Lamed, .Kaf, .Resh, .Vav, .Bet],
    [.Vav, .Mem, .Lamed, .Alef],
    [.Het, .Pe, .Nun, .Yod, .KafFinal],
    [.Gimel, .Het, .Lamed, .Yod],
    [.Alef, .Shin],
    [.Mem, .Bet, .Yod, .Nun, .Vav, .Tav],
    [.Lamed, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Qof],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 94 ∧ verseTotal .Hebrew v0_170 = 5243 := ⟨rfl, rfl⟩

/-- Ezekiel 10:3 (Pym 50, 2917). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Bet, .Bet, .Alef, .Vav],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .He, .Ayin, .Nun, .NunFinal],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 50 ∧ verseTotal .Hebrew v0_171 = 2917 := ⟨rfl, rfl⟩

/-- Ezekiel 10:4 (Pym 67, 3756). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Lamed],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Pe, .Tav, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Vav, .He, .Het, .Tsadi, .Resh],
    [.Mem, .Lamed, .Alef, .He],
    [.Alef, .Tav],
    [.Nun, .Gimel, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 67 ∧ verseTotal .Hebrew v0_172 = 3756 := ⟨rfl, rfl⟩

/-- Ezekiel 10:5 (Pym 45, 2305). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Vav, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Ayin, .Dalet],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Nun, .He],
    [.Kaf, .Qof, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Bet, .Dalet, .Bet, .Resh, .Vav]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 45 ∧ verseTotal .Hebrew v0_173 = 2305 := ⟨rfl, rfl⟩

/-- Ezekiel 10:6 (Pym 72, 4157). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Tsadi, .Vav, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Shin],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Het],
    [.Alef, .Shin],
    [.Mem, .Bet, .Yod, .Nun, .Vav, .Tav],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Mem, .Bet, .Yod, .Nun, .Vav, .Tav],
    [.Lamed, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Alef, .Vav, .Pe, .NunFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 72 ∧ verseTotal .Hebrew v0_174 = 4157 := ⟨rfl, rfl⟩

/-- Ezekiel 10:7 (Pym 77, 4993). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Mem, .Bet, .Yod, .Nun, .Vav, .Tav],
    [.Lamed, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Het, .Pe, .Nun, .Yod],
    [.Lamed, .Bet, .Shin],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Vav, .Yod, .Tsadi, .Alef]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 77 ∧ verseTotal .Hebrew v0_175 = 4993 := ⟨rfl, rfl⟩

/-- Ezekiel 10:8 (Pym 29, 2453). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Lamed, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Yod, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 29 ∧ verseTotal .Hebrew v0_176 = 2453 := ⟨rfl, rfl⟩

/-- Ezekiel 10:9 (Pym 91, 4045). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Vav, .Pe, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Vav, .Pe, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Het, .Dalet],
    [.Vav, .Mem, .Resh, .Alef, .He],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Kaf, .Ayin, .Yod, .NunFinal],
    [.Alef, .Bet, .NunFinal],
    [.Tav, .Resh, .Shin, .Yod, .Shin]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 91 ∧ verseTotal .Hebrew v0_177 = 4045 := ⟨rfl, rfl⟩

/-- Ezekiel 10:10 (Pym 43, 2771). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Resh, .Alef, .Yod, .He, .MemFinal],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.He, .Alef, .Vav, .Pe, .NunFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Vav, .Pe, .NunFinal]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 43 ∧ verseTotal .Hebrew v0_178 = 2771 := ⟨rfl, rfl⟩

/-- Ezekiel 10:11 (Pym 71, 4455). -/
def v0_179 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Resh, .Bet, .Ayin, .Yod, .He, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Bet, .Vav],
    [.Bet, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Pe, .Nun, .He],
    [.He, .Resh, .Alef, .Shin],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Bet, .Vav],
    [.Bet, .Lamed, .Kaf, .Tav, .MemFinal]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 71 ∧ verseTotal .Hebrew v0_179 = 4455 := ⟨rfl, rfl⟩

/-- Ezekiel 10:12 (Pym 61, 2448). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh, .MemFinal],
    [.Vav, .Gimel, .Bet, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Vav, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 61 ∧ verseTotal .Hebrew v0_180 = 2448 := ⟨rfl, rfl⟩

/-- Ezekiel 10:13 (Pym 24, 740). -/
def v0_181 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Qof, .Vav, .Resh, .Alef],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Bet, .Alef, .Zayin, .Nun, .Yod]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 24 ∧ verseTotal .Hebrew v0_181 = 740 := ⟨rfl, rfl⟩

/-- Ezekiel 10:14 (Pym 70, 3744). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Het, .Dalet],
    [.Pe, .Nun, .Yod],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.Vav, .Pe, .Nun, .Yod],
    [.He, .Shin, .Nun, .Yod],
    [.Pe, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Pe, .Nun, .Yod],
    [.Alef, .Resh, .Yod, .He],
    [.Vav, .He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Pe, .Nun, .Yod],
    [.Nun, .Shin, .Resh]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 70 ∧ verseTotal .Hebrew v0_182 = 3744 := ⟨rfl, rfl⟩

/-- Ezekiel 10:15 (Pym 34, 2190). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Mem, .Vav],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.He, .Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Nun, .He, .Resh],
    [.Kaf, .Bet, .Resh]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 34 ∧ verseTotal .Hebrew v0_183 = 2190 := ⟨rfl, rfl⟩

/-- Ezekiel 10:16 (Pym 80, 4060). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Lamed, .Kaf, .Tav],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Lamed, .MemFinal],
    [.Vav, .Bet, .Shin, .Alef, .Tav],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Vav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Bet, .Vav],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Mem, .Alef, .Tsadi, .Lamed, .MemFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 80 ∧ verseTotal .Hebrew v0_184 = 4060 := ⟨rfl, rfl⟩

/-- Ezekiel 10:17 (Pym 37, 1608). -/
def v0_185 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Mem, .Dalet, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Bet, .Resh, .Vav, .Mem, .MemFinal],
    [.Yod, .Resh, .Vav, .Mem, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.He, .Het, .Yod, .He],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 37 ∧ verseTotal .Hebrew v0_185 = 1608 := ⟨rfl, rfl⟩

/-- Ezekiel 10:18 (Pym 37, 1805). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Pe, .Tav, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 37 ∧ verseTotal .Hebrew v0_186 = 1805 := ⟨rfl, rfl⟩

/-- Ezekiel 10:19 (Pym 105, 6183). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Vav, .Mem, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Vav, .He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Tav, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Qof, .Dalet, .Mem, .Vav, .Nun, .Yod],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 105 ∧ verseTotal .Hebrew v0_187 = 6183 := ⟨rfl, rfl⟩

/-- Ezekiel 10:20 (Pym 49, 3479). -/
def v0_188 : VerseOf .Hebrew := [
    [.He, .Yod, .Alef],
    [.He, .Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Tav, .Het, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Nun, .He, .Resh],
    [.Kaf, .Bet, .Resh],
    [.Vav, .Alef, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.He, .Mem, .He]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 49 ∧ verseTotal .Hebrew v0_188 = 3479 := ⟨rfl, rfl⟩

/-- Ezekiel 10:21 (Pym 52, 2839). -/
def v0_189 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Vav, .Dalet, .Mem, .Vav, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 52 ∧ verseTotal .Hebrew v0_189 = 2839 := ⟨rfl, rfl⟩

/-- Ezekiel 10:22 (Pym 61, 4150). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Mem, .Vav, .Tav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.He, .Mem, .He],
    [.He, .Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Nun, .He, .Resh],
    [.Kaf, .Bet, .Resh],
    [.Mem, .Resh, .Alef, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 61 ∧ verseTotal .Hebrew v0_190 = 4150 := ⟨rfl, rfl⟩

/-- Ezekiel 11:1 (Pym 116, 8923). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Alef],
    [.Alef, .Tav, .Yod],
    [.Resh, .Vav, .Het],
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Qof, .Dalet, .Mem, .Vav, .Nun, .Yod],
    [.He, .Pe, .Vav, .Nun, .He],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Alef, .Zayin, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Pe, .Lamed, .Tet, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Shin, .Resh, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 116 ∧ verseTotal .Hebrew v0_191 = 8923 := ⟨rfl, rfl⟩

/-- Ezekiel 11:2 (Pym 51, 3015). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Lamed, .He],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Het, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .He, .Yod, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Tav],
    [.Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 51 ∧ verseTotal .Hebrew v0_192 = 3015 := ⟨rfl, rfl⟩

/-- Ezekiel 11:3 (Pym 38, 2466). -/
def v0_193 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Qof, .Resh, .Vav, .Bet],
    [.Bet, .Nun, .Vav, .Tav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.He, .Samekh, .Yod, .Resh],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.He, .Bet, .Shin, .Resh]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 38 ∧ verseTotal .Hebrew v0_193 = 2466 := ⟨rfl, rfl⟩

/-- Ezekiel 11:4 (Pym 21, 468). -/
def v0_194 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 21 ∧ verseTotal .Hebrew v0_194 = 468 := ⟨rfl, rfl⟩

/-- Ezekiel 11:5 (Pym 69, 4787). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Resh, .Vav, .Het, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod, .He]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 69 ∧ verseTotal .Hebrew v0_195 = 4787 := ⟨rfl, rfl⟩

/-- Ezekiel 11:6 (Pym 35, 2594). -/
def v0_196 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet, .Yod, .Tav, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Mem, .Lamed, .Alef, .Tav, .MemFinal],
    [.Het, .Vav, .Tsadi, .Tav, .Yod, .He],
    [.Het, .Lamed, .Lamed]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 35 ∧ verseTotal .Hebrew v0_196 = 2594 := ⟨rfl, rfl⟩

/-- Ezekiel 11:7 (Pym 64, 4213). -/
def v0_197 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.He, .Mem, .He],
    [.He, .Bet, .Shin, .Resh],
    [.Vav, .He, .Yod, .Alef],
    [.He, .Samekh, .Yod, .Resh],
    [.Vav, .Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Mem, .Tav, .Vav, .Kaf, .He]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 64 ∧ verseTotal .Hebrew v0_197 = 4213 := ⟨rfl, rfl⟩

/-- Ezekiel 11:8 (Pym 32, 1443). -/
def v0_198 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet],
    [.Yod, .Resh, .Alef, .Tav, .MemFinal],
    [.Vav, .Het, .Resh, .Bet],
    [.Alef, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 32 ∧ verseTotal .Hebrew v0_198 = 1443 := ⟨rfl, rfl⟩

/-- Ezekiel 11:9 (Pym 46, 4347). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Tav, .Vav, .Kaf, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 46 ∧ verseTotal .Hebrew v0_199 = 4347 := ⟨rfl, rfl⟩

/-- Ezekiel 11:10 (Pym 43, 2914). -/
def v0_200 : VerseOf .Hebrew := [
    [.Bet, .Het, .Resh, .Bet],
    [.Tav, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Pe, .Vav, .Tet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 43 ∧ verseTotal .Hebrew v0_200 = 2914 := ⟨rfl, rfl⟩

/-- Ezekiel 11:11 (Pym 52, 4154). -/
def v0_201 : VerseOf .Hebrew := [
    [.He, .Yod, .Alef],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Samekh, .Yod, .Resh],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .He, .Yod, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Lamed, .Bet, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Pe, .Tet],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 52 ∧ verseTotal .Hebrew v0_201 = 4154 := ⟨rfl, rfl⟩

/-- Ezekiel 11:12 (Pym 71, 5490). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Qof, .Yod],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Vav, .Kaf, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 71 ∧ verseTotal .Hebrew v0_202 = 5490 := ⟨rfl, rfl⟩

/-- Ezekiel 11:13 (Pym 82, 4582). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Nun, .Bet, .Alef, .Yod],
    [.Vav, .Pe, .Lamed, .Tet, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Yod, .He],
    [.Mem, .Tav],
    [.Vav, .Alef, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Vav, .Alef, .Zayin, .Ayin, .Qof],
    [.Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed, .He],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 82 ∧ verseTotal .Hebrew v0_203 = 4582 := ⟨rfl, rfl⟩

/-- Ezekiel 11:14 (Pym 18, 575). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 18 ∧ verseTotal .Hebrew v0_204 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 11:15 (Pym 87, 5749). -/
def v0_205 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Gimel, .Alef, .Lamed, .Tav, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Resh, .Het, .Qof, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Vav],
    [.He, .Yod, .Alef],
    [.Nun, .Tav, .Nun, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Mem, .Vav, .Resh, .Shin, .He]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 87 ∧ verseTotal .Hebrew v0_205 = 5749 := ⟨rfl, rfl⟩

/-- Ezekiel 11:16 (Pym 79, 5167). -/
def v0_206 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Resh, .Het, .Qof, .Tav, .Yod, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Yod],
    [.He, .Pe, .Yod, .Tsadi, .Vav, .Tav, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Alef, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Qof, .Dalet, .Shin],
    [.Mem, .Ayin, .Tet],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 79 ∧ verseTotal .Hebrew v0_206 = 5167 := ⟨rfl, rfl⟩

/-- Ezekiel 11:17 (Pym 85, 7389). -/
def v0_207 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Samekh, .Pe, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Tsadi, .Vav, .Tav, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 85 ∧ verseTotal .Hebrew v0_207 = 7389 := ⟨rfl, rfl⟩

/-- Ezekiel 11:18 (Pym 40, 3100). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Samekh, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .He],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 40 ∧ verseTotal .Hebrew v0_208 = 3100 := ⟨rfl, rfl⟩

/-- Ezekiel 11:19 (Pym 60, 5166). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Bet],
    [.Alef, .Het, .Dalet],
    [.Vav, .Resh, .Vav, .Het],
    [.Het, .Dalet, .Shin, .He],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Vav, .He, .Samekh, .Resh, .Tav, .Yod],
    [.Lamed, .Bet],
    [.He, .Alef, .Bet, .NunFinal],
    [.Mem, .Bet, .Shin, .Resh, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Bet],
    [.Bet, .Shin, .Resh]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 60 ∧ verseTotal .Hebrew v0_209 = 5166 := ⟨rfl, rfl⟩

/-- Ezekiel 11:20 (Pym 59, 3487). -/
def v0_210 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Bet, .Het, .Qof, .Tav, .Yod],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 59 ∧ verseTotal .Hebrew v0_210 = 3487 := ⟨rfl, rfl⟩

/-- Ezekiel 11:21 (Pym 52, 3541). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Lamed, .Bet],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .He, .MemFinal],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Lamed, .KafFinal],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 52 ∧ verseTotal .Hebrew v0_211 = 3541 := ⟨rfl, rfl⟩

/-- Ezekiel 11:22 (Pym 58, 2985). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Tav, .MemFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 58 ∧ verseTotal .Hebrew v0_212 = 2985 := ⟨rfl, rfl⟩

/-- Ezekiel 11:23 (Pym 43, 2460). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.He, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Resh]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 43 ∧ verseTotal .Hebrew v0_213 = 2460 := ⟨rfl, rfl⟩

/-- Ezekiel 11:24 (Pym 65, 4158). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het],
    [.Nun, .Shin, .Alef, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Kaf, .Shin, .Dalet, .Yod, .Mem, .He],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Bet, .Mem, .Resh, .Alef, .He],
    [.Bet, .Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.He, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 65 ∧ verseTotal .Hebrew v0_214 = 4158 := ⟨rfl, rfl⟩

/-- Ezekiel 11:25 (Pym 32, 1753). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Alef, .Nun, .Yod]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 32 ∧ verseTotal .Hebrew v0_215 = 1753 := ⟨rfl, rfl⟩

/-- Ezekiel 12:1 (Pym 18, 575). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 18 ∧ verseTotal .Hebrew v0_216 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 12:2 (Pym 73, 5360). -/
def v0_217 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Resh, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Shin, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Alef, .Vav],
    [.Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Resh, .Yod],
    [.He, .MemFinal]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 73 ∧ verseTotal .Hebrew v0_217 = 5360 := ⟨rfl, rfl⟩

/-- Ezekiel 12:3 (Pym 82, 3735). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Lamed, .Yod],
    [.Gimel, .Vav, .Lamed, .He],
    [.Vav, .Gimel, .Lamed, .He],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Gimel, .Lamed, .Yod, .Tav],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .KafFinal],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Resh, .Yod],
    [.He, .Mem, .He]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 82 ∧ verseTotal .Hebrew v0_218 = 3735 := ⟨rfl, rfl⟩

/-- Ezekiel 12:4 (Pym 57, 2626). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Kaf, .Lamed, .Yod],
    [.Gimel, .Vav, .Lamed, .He],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Tsadi, .Alef],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Mem, .Vav, .Tsadi, .Alef, .Yod],
    [.Gimel, .Vav, .Lamed, .He]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 57 ∧ verseTotal .Hebrew v0_219 = 2626 := ⟨rfl, rfl⟩

/-- Ezekiel 12:5 (Pym 24, 1701). -/
def v0_220 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Het, .Tav, .Resh],
    [.Lamed, .KafFinal],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav],
    [.Bet, .Vav]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 24 ∧ verseTotal .Hebrew v0_220 = 1701 := ⟨rfl, rfl⟩

/-- Ezekiel 12:6 (Pym 66, 6543). -/
def v0_221 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Tav, .Shin, .Alef],
    [.Bet, .Ayin, .Lamed, .Tet, .He],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Tav, .Kaf, .Samekh, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Pe, .Tav],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 66 ∧ verseTotal .Hebrew v0_221 = 6543 := ⟨rfl, rfl⟩

/-- Ezekiel 12:7 (Pym 83, 6146). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Shin],
    [.Kaf, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Kaf, .Lamed, .Yod],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Kaf, .Kaf, .Lamed, .Yod],
    [.Gimel, .Vav, .Lamed, .He],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Bet, .Ayin, .Resh, .Bet],
    [.Het, .Tav, .Resh, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Qof, .Yod, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Bet, .Ayin, .Lamed, .Tet, .He],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 83 ∧ verseTotal .Hebrew v0_222 = 6146 := ⟨rfl, rfl⟩

/-- Ezekiel 12:8 (Pym 22, 879). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 22 ∧ verseTotal .Hebrew v0_223 = 879 := ⟨rfl, rfl⟩

/-- Ezekiel 12:9 (Pym 39, 2887). -/
def v0_224 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Resh, .Yod],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .He]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 39 ∧ verseTotal .Hebrew v0_224 = 2887 := ⟨rfl, rfl⟩

/-- Ezekiel 12:10 (Pym 62, 4029). -/
def v0_225 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.He, .Mem, .Shin, .Alef],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 62 ∧ verseTotal .Hebrew v0_225 = 4029 := ⟨rfl, rfl⟩

/-- Ezekiel 12:11 (Pym 43, 3155). -/
def v0_226 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Vav, .Pe, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Gimel, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Bet, .Yod],
    [.Yod, .Lamed, .Kaf, .Vav]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 43 ∧ verseTotal .Hebrew v0_226 = 3155 := ⟨rfl, rfl⟩

/-- Ezekiel 12:12 (Pym 81, 5480). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Shin, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Yod, .Shin, .Alef],
    [.Bet, .Ayin, .Lamed, .Tet, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Qof, .Yod, .Resh],
    [.Yod, .Het, .Tav, .Resh, .Vav],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Bet, .Vav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Yod, .Kaf, .Samekh, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Lamed, .Ayin, .Yod, .NunFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 81 ∧ verseTotal .Hebrew v0_227 = 5480 := ⟨rfl, rfl⟩

/-- Ezekiel 12:13 (Pym 67, 6813). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Resh, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Resh, .Shin, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Tav, .Pe, .Shin],
    [.Bet, .Mem, .Tsadi, .Vav, .Dalet, .Tav, .Yod],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Bet, .Bet, .Lamed, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Vav, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Shin, .MemFinal],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 67 ∧ verseTotal .Hebrew v0_228 = 6813 := ⟨rfl, rfl⟩

/-- Ezekiel 12:14 (Pym 49, 2783). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Vav],
    [.Ayin, .Zayin, .Resh, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Gimel, .Pe, .Yod, .Vav],
    [.Alef, .Zayin, .Resh, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Resh, .Vav, .Het],
    [.Vav, .Het, .Resh, .Bet],
    [.Alef, .Resh, .Yod, .Qof],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 49 ∧ verseTotal .Hebrew v0_229 = 2783 := ⟨rfl, rfl⟩

/-- Ezekiel 12:15 (Pym 45, 2697). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Pe, .Yod, .Tsadi, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 45 ∧ verseTotal .Hebrew v0_230 = 2697 := ⟨rfl, rfl⟩

/-- Ezekiel 12:16 (Pym 80, 5727). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tav, .Resh, .Tav, .Yod],
    [.Mem, .He, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Mem, .Het, .Resh, .Bet],
    [.Mem, .Resh, .Ayin, .Bet],
    [.Vav, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 80 ∧ verseTotal .Hebrew v0_231 = 5727 := ⟨rfl, rfl⟩

/-- Ezekiel 12:17 (Pym 18, 575). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 18 ∧ verseTotal .Hebrew v0_232 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 12:18 (Pym 38, 2687). -/
def v0_233 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Het, .Mem, .KafFinal],
    [.Bet, .Resh, .Ayin, .Shin],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Yod, .Mem, .Yod, .KafFinal],
    [.Bet, .Resh, .Gimel, .Zayin, .He],
    [.Vav, .Bet, .Dalet, .Alef, .Gimel, .He],
    [.Tav, .Shin, .Tav, .He]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 38 ∧ verseTotal .Hebrew v0_233 = 2687 := ⟨rfl, rfl⟩

/-- Ezekiel 12:19 (Pym 110, 6821). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Het, .Mem, .MemFinal],
    [.Bet, .Dalet, .Alef, .Gimel, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Mem, .Yod, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .Shin, .Mem, .Mem, .Vav, .NunFinal],
    [.Yod, .Shin, .Tav, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Shin, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Mem, .Mem, .Lamed, .Alef, .He],
    [.Mem, .Het, .Mem, .Samekh],
    [.Kaf, .Lamed],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .He]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 110 ∧ verseTotal .Hebrew v0_234 = 6821 := ⟨rfl, rfl⟩

/-- Ezekiel 12:20 (Pym 47, 3519). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Nun, .Vav, .Shin, .Bet, .Vav, .Tav],
    [.Tav, .Het, .Resh, .Bet, .Nun, .He],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 47 ∧ verseTotal .Hebrew v0_235 = 3519 := ⟨rfl, rfl⟩

/-- Ezekiel 12:21 (Pym 18, 575). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 18 ∧ verseTotal .Hebrew v0_236 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 12:22 (Pym 52, 2457). -/
def v0_237 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .He],
    [.He, .Mem, .Shin, .Lamed],
    [.He, .Zayin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Alef, .Resh, .Kaf, .Vav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Dalet],
    [.Kaf, .Lamed],
    [.Het, .Zayin, .Vav, .NunFinal]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 52 ∧ verseTotal .Hebrew v0_237 = 2457 := ⟨rfl, rfl⟩

/-- Ezekiel 12:23 (Pym 89, 4856). -/
def v0_238 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Lamed],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Shin, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Qof, .Resh, .Bet, .Vav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Kaf, .Lamed],
    [.Het, .Zayin, .Vav, .NunFinal]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 89 ∧ verseTotal .Hebrew v0_238 = 4856 := ⟨rfl, rfl⟩

/-- Ezekiel 12:24 (Pym 40, 2364). -/
def v0_239 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Lamed],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Shin, .Vav, .Alef],
    [.Vav, .Mem, .Qof, .Samekh, .MemFinal],
    [.Het, .Lamed, .Qof],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 40 ∧ verseTotal .Hebrew v0_239 = 2364 := ⟨rfl, rfl⟩

/-- Ezekiel 12:25 (Pym 79, 5117). -/
def v0_240 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Ayin, .Shin, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Shin, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Resh, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 79 ∧ verseTotal .Hebrew v0_240 = 5117 := ⟨rfl, rfl⟩

/-- Ezekiel 12:26 (Pym 18, 575). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 18 ∧ verseTotal .Hebrew v0_241 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 12:27 (Pym 62, 3733). -/
def v0_242 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Het, .Zayin, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Het, .Zayin, .He],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Ayin, .Tav, .Yod, .MemFinal],
    [.Resh, .Het, .Vav, .Qof, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Nun, .Bet, .Alef]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 62 ∧ verseTotal .Hebrew v0_242 = 3733 := ⟨rfl, rfl⟩

/-- Ezekiel 12:28 (Pym 65, 3408). -/
def v0_243 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Shin, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Ayin, .Shin, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 65 ∧ verseTotal .Hebrew v0_243 = 3408 := ⟨rfl, rfl⟩

/-- Ezekiel 13:1 (Pym 18, 575). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 18 ∧ verseTotal .Hebrew v0_244 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 13:2 (Pym 53, 2418). -/
def v0_245 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Nun, .Bet, .Yod, .Alef, .Yod],
    [.Mem, .Lamed, .Bet, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 53 ∧ verseTotal .Hebrew v0_245 = 2418 := ⟨rfl, rfl⟩

/-- Ezekiel 13:3 (Pym 55, 2487). -/
def v0_246 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Resh, .Vav, .Het, .MemFinal],
    [.Vav, .Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Resh, .Alef, .Vav]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 55 ∧ verseTotal .Hebrew v0_246 = 2487 := ⟨rfl, rfl⟩

/-- Ezekiel 13:4 (Pym 26, 1743). -/
def v0_247 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Bet, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Vav]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 26 ∧ verseTotal .Hebrew v0_247 = 1743 := ⟨rfl, rfl⟩

/-- Ezekiel 13:5 (Pym 50, 3591). -/
def v0_248 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .Yod, .Tav, .MemFinal],
    [.Bet, .Pe, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Tav, .Gimel, .Dalet, .Resh, .Vav],
    [.Gimel, .Dalet, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 50 ∧ verseTotal .Hebrew v0_248 = 3591 := ⟨rfl, rfl⟩

/-- Ezekiel 13:6 (Pym 49, 1863). -/
def v0_249 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Vav],
    [.Shin, .Vav, .Alef],
    [.Vav, .Qof, .Samekh, .MemFinal],
    [.Kaf, .Zayin, .Bet],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Het, .Lamed, .Vav],
    [.Lamed, .Qof, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 49 ∧ verseTotal .Hebrew v0_249 = 1863 := ⟨rfl, rfl⟩

/-- Ezekiel 13:7 (Pym 53, 2958). -/
def v0_250 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Mem, .Het, .Zayin, .He],
    [.Shin, .Vav, .Alef],
    [.Het, .Zayin, .Yod, .Tav, .MemFinal],
    [.Vav, .Mem, .Qof, .Samekh, .MemFinal],
    [.Kaf, .Zayin, .Bet],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 53 ∧ verseTotal .Hebrew v0_250 = 2958 := ⟨rfl, rfl⟩

/-- Ezekiel 13:8 (Pym 59, 2158). -/
def v0_251 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Dalet, .Bet, .Resh, .Kaf, .MemFinal],
    [.Shin, .Vav, .Alef],
    [.Vav, .Het, .Zayin, .Yod, .Tav, .MemFinal],
    [.Kaf, .Zayin, .Bet],
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 59 ∧ verseTotal .Hebrew v0_251 = 2158 := ⟨rfl, rfl⟩

/-- Ezekiel 13:9 (Pym 105, 5157). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .MemFinal],
    [.Shin, .Vav, .Alef],
    [.Vav, .He, .Qof, .Samekh, .Mem, .Yod, .MemFinal],
    [.Kaf, .Zayin, .Bet],
    [.Bet, .Samekh, .Vav, .Dalet],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Vav, .Bet, .Kaf, .Tav, .Bet],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Tav, .Bet, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 105 ∧ verseTotal .Hebrew v0_252 = 5157 := ⟨rfl, rfl⟩

/-- Ezekiel 13:10 (Pym 57, 3237). -/
def v0_253 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Vav, .Bet, .Yod, .Ayin, .NunFinal],
    [.He, .Tet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Nun, .He],
    [.Het, .Yod, .TsadiFinal],
    [.Vav, .He, .Nun, .MemFinal],
    [.Tet, .Het, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Tav, .Pe, .Lamed]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 57 ∧ verseTotal .Hebrew v0_253 = 3237 := ⟨rfl, rfl⟩

/-- Ezekiel 13:11 (Pym 58, 4657). -/
def v0_254 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tet, .Het, .Yod],
    [.Tav, .Pe, .Lamed],
    [.Vav, .Yod, .Pe, .Lamed],
    [.He, .Yod, .He],
    [.Gimel, .Shin, .MemFinal],
    [.Shin, .Vav, .Tet, .PeFinal],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Alef, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Gimel, .Bet, .Yod, .Shin],
    [.Tav, .Pe, .Lamed, .Nun, .He],
    [.Vav, .Resh, .Vav, .Het],
    [.Samekh, .Ayin, .Resh, .Vav, .Tav],
    [.Tav, .Bet, .Qof, .Ayin]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 58 ∧ verseTotal .Hebrew v0_254 = 4657 := ⟨rfl, rfl⟩

/-- Ezekiel 13:12 (Pym 38, 1941). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Nun, .Pe, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Yod, .He],
    [.He, .Tet, .Yod, .Het],
    [.Alef, .Shin, .Resh],
    [.Tet, .Het, .Tav, .MemFinal]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 38 ∧ verseTotal .Hebrew v0_255 = 1941 := ⟨rfl, rfl⟩

/-- Ezekiel 13:13 (Pym 69, 3871). -/
def v0_256 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Qof, .Ayin, .Tav, .Yod],
    [.Resh, .Vav, .Het],
    [.Samekh, .Ayin, .Resh, .Vav, .Tav],
    [.Bet, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Gimel, .Shin, .MemFinal],
    [.Shin, .Tet, .PeFinal],
    [.Bet, .Alef, .Pe, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Gimel, .Bet, .Yod, .Shin],
    [.Bet, .Het, .Mem, .He],
    [.Lamed, .Kaf, .Lamed, .He]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 69 ∧ verseTotal .Hebrew v0_256 = 3871 := ⟨rfl, rfl⟩

/-- Ezekiel 13:14 (Pym 76, 5628). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Samekh, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Qof, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tet, .Het, .Tav, .MemFinal],
    [.Tav, .Pe, .Lamed],
    [.Vav, .He, .Gimel, .Ayin, .Tav, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Gimel, .Lamed, .He],
    [.Yod, .Samekh, .Dalet, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .He],
    [.Vav, .Kaf, .Lamed, .Yod, .Tav, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 76 ∧ verseTotal .Hebrew v0_257 = 5628 := ⟨rfl, rfl⟩

/-- Ezekiel 13:15 (Pym 54, 3898). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Tav, .Pe, .Lamed],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.He, .Qof, .Yod, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.He, .Tet, .Het, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 54 ∧ verseTotal .Hebrew v0_258 = 3898 := ⟨rfl, rfl⟩

/-- Ezekiel 13:16 (Pym 57, 2510). -/
def v0_259 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Het, .Zayin, .Yod, .MemFinal],
    [.Lamed, .He],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 57 ∧ verseTotal .Hebrew v0_259 = 2510 := ⟨rfl, rfl⟩

/-- Ezekiel 13:17 (Pym 48, 2898). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Vav, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Mem, .Tav, .Nun, .Bet, .Alef, .Vav, .Tav],
    [.Mem, .Lamed, .Bet, .He, .NunFinal],
    [.Vav, .He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 48 ∧ verseTotal .Hebrew v0_260 = 2898 := ⟨rfl, rfl⟩

/-- Ezekiel 13:18 (Pym 111, 9515). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Yod],
    [.Lamed, .Mem, .Tav, .Pe, .Resh, .Vav, .Tav],
    [.Kaf, .Samekh, .Tav, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Tsadi, .Yod, .Lamed, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Mem, .Samekh, .Pe, .Het, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Qof, .Vav, .Mem, .He],
    [.Lamed, .Tsadi, .Vav, .Dalet, .Dalet],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.He, .Nun, .Pe, .Shin, .Vav, .Tav],
    [.Tav, .Tsadi, .Vav, .Dalet, .Dalet, .Nun, .He],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.Vav, .Nun, .Pe, .Shin, .Vav, .Tav],
    [.Lamed, .Kaf, .Nun, .He],
    [.Tav, .Het, .Yod, .Yod, .Nun, .He]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 111 ∧ verseTotal .Hebrew v0_261 = 9515 := ⟨rfl, rfl⟩

/-- Ezekiel 13:19 (Pym 95, 8860). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Lamed, .Lamed, .Nun, .He],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Shin, .Ayin, .Lamed, .Yod],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Pe, .Tav, .Vav, .Tav, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav, .Nun, .He],
    [.Vav, .Lamed, .Het, .Yod, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Het, .Yod, .Yod, .Nun, .He],
    [.Bet, .Kaf, .Zayin, .Bet, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Kaf, .Zayin, .Bet]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 95 ∧ verseTotal .Hebrew v0_262 = 8860 := ⟨rfl, rfl⟩

/-- Ezekiel 13:20 (Pym 118, 12582). -/
def v0_263 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Samekh, .Tav, .Vav, .Tav, .Yod, .Kaf, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Nun, .He],
    [.Mem, .Tsadi, .Dalet, .Dalet, .Vav, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Pe, .Shin, .Vav, .Tav],
    [.Lamed, .Pe, .Resh, .Het, .Vav, .Tav],
    [.Vav, .Qof, .Resh, .Ayin, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Zayin, .Resh, .Vav, .Ayin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Nun, .Pe, .Shin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Tsadi, .Dalet, .Dalet, .Vav, .Tav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Het, .Tav]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 118 ∧ verseTotal .Hebrew v0_263 = 12582 := ⟨rfl, rfl⟩

/-- Ezekiel 13:21 (Pym 68, 4097). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Samekh, .Pe, .Het, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Yod, .Dalet, .Kaf, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .Dalet, .Kaf, .NunFinal],
    [.Lamed, .Mem, .Tsadi, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 68 ∧ verseTotal .Hebrew v0_264 = 4097 := ⟨rfl, rfl⟩

/-- Ezekiel 13:22 (Pym 63, 4469). -/
def v0_265 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.He, .Kaf, .Alef, .Vav, .Tav],
    [.Lamed, .Bet],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Shin, .Qof, .Resh],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.He, .Kaf, .Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Het, .Zayin, .Qof],
    [.Yod, .Dalet, .Yod],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Vav, .Bet],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Ayin],
    [.Lamed, .He, .Het, .Yod, .Tav, .Vav]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 63 ∧ verseTotal .Hebrew v0_265 = 4469 := ⟨rfl, rfl⟩

/-- Ezekiel 13:23 (Pym 60, 3733). -/
def v0_266 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Het, .Zayin, .Yod, .Nun, .He],
    [.Vav, .Qof, .Samekh, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Samekh, .Mem, .Nun, .He],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Yod, .Dalet, .Kaf, .NunFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 60 ∧ verseTotal .Hebrew v0_266 = 3733 := ⟨rfl, rfl⟩

/-- Ezekiel 14:1 (Pym 32, 1709). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 32 ∧ verseTotal .Hebrew v0_267 = 1709 := ⟨rfl, rfl⟩

/-- Ezekiel 14:2 (Pym 18, 575). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 18 ∧ verseTotal .Hebrew v0_268 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 14:3 (Pym 65, 3378). -/
def v0_269 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Ayin, .Lamed, .Vav],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Nun, .Kaf, .Het],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.He, .Alef, .Dalet, .Resh, .Shin],
    [.Alef, .Dalet, .Resh, .Shin],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 65 ∧ verseTotal .Hebrew v0_269 = 3378 := ⟨rfl, rfl⟩

/-- Ezekiel 14:4 (Pym 125, 6864). -/
def v0_270 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Ayin, .Vav, .Nun, .Vav],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Het],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Ayin, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Bet, .He],
    [.Bet, .Resh, .Bet],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Vav]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 125 ∧ verseTotal .Hebrew v0_270 = 6864 := ⟨rfl, rfl⟩

/-- Ezekiel 14:5 (Pym 43, 3528). -/
def v0_271 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Pe, .Shin],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Lamed, .Bet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Zayin, .Resh, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Bet, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 43 ∧ verseTotal .Hebrew v0_271 = 3528 := ⟨rfl, rfl⟩

/-- Ezekiel 14:6 (Pym 73, 4271). -/
def v0_272 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Vav, .Bet, .Vav],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Shin, .Yod, .Bet, .Vav],
    [.Pe, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 73 ∧ verseTotal .Hebrew v0_272 = 4271 := ⟨rfl, rfl⟩

/-- Ezekiel 14:7 (Pym 114, 6082). -/
def v0_273 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .He, .Gimel, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Zayin, .Resh],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Ayin, .Vav, .Nun, .Vav],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Het],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Lamed, .Vav],
    [.Bet, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Ayin, .Nun, .He],
    [.Lamed, .Vav],
    [.Bet, .Yod]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 114 ∧ verseTotal .Hebrew v0_273 = 6082 := ⟨rfl, rfl⟩

/-- Ezekiel 14:8 (Pym 64, 4881). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Bet, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Vav, .He, .Shin, .Mem, .Tav, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 64 ∧ verseTotal .Hebrew v0_274 = 4881 := ⟨rfl, rfl⟩

/-- Ezekiel 14:9 (Pym 77, 5414). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Bet, .Yod, .Alef],
    [.Kaf, .Yod],
    [.Yod, .Pe, .Tav, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Tav, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Nun, .Tet, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Shin, .Mem, .Dalet, .Tav, .Yod, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 77 ∧ verseTotal .Hebrew v0_275 = 5414 := ⟨rfl, rfl⟩

/-- Ezekiel 14:10 (Pym 30, 1428). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Kaf, .Ayin, .Vav, .NunFinal],
    [.He, .Dalet, .Resh, .Shin],
    [.Kaf, .Ayin, .Vav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 30 ∧ verseTotal .Hebrew v0_276 = 1428 := ⟨rfl, rfl⟩

/-- Ezekiel 14:11 (Pym 83, 3407). -/
def v0_277 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Ayin, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tet, .Mem, .Alef, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod, .He, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 83 ∧ verseTotal .Hebrew v0_277 = 3407 := ⟨rfl, rfl⟩

/-- Ezekiel 14:12 (Pym 18, 575). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 18 ∧ verseTotal .Hebrew v0_278 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 14:13 (Pym 80, 4812). -/
def v0_279 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Tav, .Het, .Tet, .Alef],
    [.Lamed, .Yod],
    [.Lamed, .Mem, .Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Vav, .Nun, .Tet, .Yod, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Shin, .Bet, .Resh, .Tav, .Yod],
    [.Lamed, .He],
    [.Mem, .Tet, .He],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .He, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Bet, .He],
    [.Resh, .Ayin, .Bet],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .Mem, .Nun, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 80 ∧ verseTotal .Hebrew v0_279 = 4812 := ⟨rfl, rfl⟩

/-- Ezekiel 14:14 (Pym 63, 3629). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Nun, .Het],
    [.Dalet, .Nun, .Alef, .Lamed],
    [.Vav, .Alef, .Yod, .Vav, .Bet],
    [.He, .Mem, .He],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .MemFinal],
    [.Yod, .Nun, .Tsadi, .Lamed, .Vav],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 63 ∧ verseTotal .Hebrew v0_280 = 3629 := ⟨rfl, rfl⟩

/-- Ezekiel 14:15 (Pym 48, 3050). -/
def v0_281 : VerseOf .Hebrew := [
    [.Lamed, .Vav],
    [.Het, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Alef, .Ayin, .Bet, .Yod, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Kaf, .Lamed, .Tav, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Shin, .Mem, .Mem, .He],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Het, .Yod, .He]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 48 ∧ verseTotal .Hebrew v0_281 = 3050 := ⟨rfl, rfl⟩

/-- Ezekiel 14:16 (Pym 78, 4384). -/
def v0_282 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Tsadi, .Yod, .Lamed, .Vav],
    [.He, .Mem, .He],
    [.Lamed, .Bet, .Dalet, .MemFinal],
    [.Yod, .Nun, .Tsadi, .Lamed, .Vav],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .He, .Yod, .He],
    [.Shin, .Mem, .Mem, .He]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 78 ∧ verseTotal .Hebrew v0_282 = 4384 := ⟨rfl, rfl⟩

/-- Ezekiel 14:17 (Pym 54, 3359). -/
def v0_283 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Het, .Resh, .Bet],
    [.Alef, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Het, .Resh, .Bet],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .Mem, .Nun, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 54 ∧ verseTotal .Hebrew v0_283 = 3359 := ⟨rfl, rfl⟩

/-- Ezekiel 14:18 (Pym 65, 3257). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Kaf, .Yod],
    [.He, .MemFinal],
    [.Lamed, .Bet, .Dalet, .MemFinal],
    [.Yod, .Nun, .Tsadi, .Lamed, .Vav]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 65 ∧ verseTotal .Hebrew v0_284 = 3257 := ⟨rfl, rfl⟩

/-- Ezekiel 14:19 (Pym 54, 3238). -/
def v0_285 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Shin, .Pe, .Kaf, .Tav, .Yod],
    [.Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He],
    [.Bet, .Dalet, .MemFinal],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Mem, .Mem, .Nun, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 54 ∧ verseTotal .Hebrew v0_285 = 3238 := ⟨rfl, rfl⟩

/-- Ezekiel 14:20 (Pym 64, 2852). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het],
    [.Dalet, .Nun, .Alef, .Lamed],
    [.Vav, .Alef, .Yod, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .MemFinal],
    [.Bet, .Tav],
    [.Yod, .Tsadi, .Yod, .Lamed, .Vav],
    [.He, .Mem, .He],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .MemFinal],
    [.Yod, .Tsadi, .Yod, .Lamed, .Vav],
    [.Nun, .Pe, .Shin, .MemFinal]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 64 ∧ verseTotal .Hebrew v0_286 = 2852 := ⟨rfl, rfl⟩

/-- Ezekiel 14:21 (Pym 82, 5167). -/
def v0_287 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Shin, .Pe, .Tet, .Yod],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Vav, .Resh, .Ayin, .Bet],
    [.Vav, .Het, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Mem, .Mem, .Nun, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 82 ∧ verseTotal .Hebrew v0_287 = 5167 := ⟨rfl, rfl⟩

/-- Ezekiel 14:22 (Pym 111, 8298). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Nun, .Vav, .Tav, .Resh, .He],
    [.Bet, .He],
    [.Pe, .Lamed, .Tet, .He],
    [.He, .Mem, .Vav, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.He, .Nun, .MemFinal],
    [.Yod, .Vav, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .MemFinal],
    [.Vav, .Nun, .Het, .Mem, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 111 ∧ verseTotal .Hebrew v0_288 = 8298 := ⟨rfl, rfl⟩

/-- Ezekiel 14:23 (Pym 74, 6276). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Mem, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Het, .Nun, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 74 ∧ verseTotal .Hebrew v0_289 = 6276 := ⟨rfl, rfl⟩

/-- Ezekiel 15:1 (Pym 18, 575). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 18 ∧ verseTotal .Hebrew v0_290 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 15:2 (Pym 42, 1961). -/
def v0_291 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .TsadiFinal],
    [.He, .Gimel, .Pe, .NunFinal],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.He, .Zayin, .Mem, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Bet, .Ayin, .Tsadi, .Yod],
    [.He, .Yod, .Ayin, .Resh]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 42 ∧ verseTotal .Hebrew v0_291 = 1961 := ⟨rfl, rfl⟩

/-- Ezekiel 15:3 (Pym 48, 3158). -/
def v0_292 : VerseOf .Hebrew := [
    [.He, .Yod, .Qof, .Het],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .TsadiFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .MemFinal],
    [.Yod, .Qof, .Het, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .Tav, .Dalet],
    [.Lamed, .Tav, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 48 ∧ verseTotal .Hebrew v0_292 = 3158 := ⟨rfl, rfl⟩

/-- Ezekiel 15:4 (Pym 51, 3677). -/
def v0_293 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Lamed, .Alef, .Shin],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Kaf, .Lamed, .He],
    [.He, .Alef, .Shin],
    [.Vav, .Tav, .Vav, .Kaf, .Vav],
    [.Nun, .Het, .Resh],
    [.He, .Yod, .Tsadi, .Lamed, .Het],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 51 ∧ verseTotal .Hebrew v0_293 = 3677 := ⟨rfl, rfl⟩

/-- Ezekiel 15:5 (Pym 55, 3256). -/
def v0_294 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Bet, .He, .Yod, .Vav, .Tav, .Vav],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .Tav, .He, .Vav],
    [.Vav, .Yod, .Het, .Resh],
    [.Vav, .Nun, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 55 ∧ verseTotal .Hebrew v0_294 = 3256 := ⟨rfl, rfl⟩

/-- Ezekiel 15:6 (Pym 67, 5746). -/
def v0_295 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .TsadiFinal],
    [.He, .Gimel, .Pe, .NunFinal],
    [.Bet, .Ayin, .TsadiFinal],
    [.He, .Yod, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod, .Vav],
    [.Lamed, .Alef, .Shin],
    [.Lamed, .Alef, .Kaf, .Lamed, .He],
    [.Kaf, .NunFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 67 ∧ verseTotal .Hebrew v0_295 = 5746 := ⟨rfl, rfl⟩

/-- Ezekiel 15:7 (Pym 58, 4303). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Bet, .He, .MemFinal],
    [.Mem, .He, .Alef, .Shin],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .He, .Alef, .Shin],
    [.Tav, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Vav, .Mem, .Yod],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 58 ∧ verseTotal .Hebrew v0_296 = 4303 := ⟨rfl, rfl⟩

/-- Ezekiel 15:8 (Pym 36, 2546). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 36 ∧ verseTotal .Hebrew v0_297 = 2546 := ⟨rfl, rfl⟩

/-- Ezekiel 16:1 (Pym 18, 575). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 18 ∧ verseTotal .Hebrew v0_298 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 16:2 (Pym 26, 2463). -/
def v0_299 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Vav, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .He]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 26 ∧ verseTotal .Hebrew v0_299 = 2463 := ⟨rfl, rfl⟩

/-- Ezekiel 16:3 (Pym 65, 4530). -/
def v0_300 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Kaf, .Resh, .Tav, .Yod, .KafFinal],
    [.Vav, .Mem, .Lamed, .Dalet, .Tav, .Yod, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Mem, .KafFinal],
    [.Het, .Tav, .Yod, .Tav]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 65 ∧ verseTotal .Hebrew v0_300 = 4530 := ⟨rfl, rfl⟩

/-- Ezekiel 16:4 (Pym 68, 5815). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Lamed, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Vav, .Lamed, .Dalet, .Tav],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Kaf, .Resh, .Tav],
    [.Shin, .Resh, .KafFinal],
    [.Vav, .Bet, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Resh, .Het, .Tsadi, .Tav],
    [.Lamed, .Mem, .Shin, .Ayin, .Yod],
    [.Vav, .He, .Mem, .Lamed, .Het],
    [.Lamed, .Alef],
    [.He, .Mem, .Lamed, .Het, .Tav],
    [.Vav, .He, .Het, .Tav, .Lamed],
    [.Lamed, .Alef],
    [.Het, .Tav, .Lamed, .Tav]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 68 ∧ verseTotal .Hebrew v0_301 = 5815 := ⟨rfl, rfl⟩

/-- Ezekiel 16:5 (Pym 69, 4672). -/
def v0_302 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Het, .Samekh, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Yod, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Het, .Tav],
    [.Mem, .Alef, .Lamed, .He],
    [.Lamed, .Het, .Mem, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Tav, .Shin, .Lamed, .Kaf, .Yod],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Gimel, .Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Lamed, .Dalet, .Tav],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 69 ∧ verseTotal .Hebrew v0_302 = 4672 := ⟨rfl, rfl⟩

/-- Ezekiel 16:6 (Pym 54, 2483). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Resh, .Alef, .KafFinal],
    [.Mem, .Tav, .Bet, .Vav, .Samekh, .Samekh, .Tav],
    [.Bet, .Dalet, .Mem, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Bet, .Dalet, .Mem, .Yod, .KafFinal],
    [.Het, .Yod, .Yod],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Bet, .Dalet, .Mem, .Yod, .KafFinal],
    [.Het, .Yod, .Yod]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 54 ∧ verseTotal .Hebrew v0_303 = 2483 := ⟨rfl, rfl⟩

/-- Ezekiel 16:7 (Pym 69, 5493). -/
def v0_304 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Bet, .He],
    [.Kaf, .Tsadi, .Mem, .Het],
    [.He, .Shin, .Dalet, .He],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Vav, .Tav, .Resh, .Bet, .Yod],
    [.Vav, .Tav, .Gimel, .Dalet, .Lamed, .Yod],
    [.Vav, .Tav, .Bet, .Alef, .Yod],
    [.Bet, .Ayin, .Dalet, .Yod],
    [.Ayin, .Dalet, .Yod, .Yod, .MemFinal],
    [.Shin, .Dalet, .Yod, .MemFinal],
    [.Nun, .Kaf, .Nun, .Vav],
    [.Vav, .Shin, .Ayin, .Resh, .KafFinal],
    [.Tsadi, .Mem, .Het],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .MemFinal],
    [.Vav, .Ayin, .Resh, .Yod, .He]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 69 ∧ verseTotal .Hebrew v0_304 = 5493 := ⟨rfl, rfl⟩

/-- Ezekiel 16:8 (Pym 88, 5519). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Resh, .Alef, .KafFinal],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Tav, .KafFinal],
    [.Ayin, .Tav],
    [.Dalet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Pe, .Resh, .Shin],
    [.Kaf, .Nun, .Pe, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Kaf, .Samekh, .He],
    [.Ayin, .Resh, .Vav, .Tav, .KafFinal],
    [.Vav, .Alef, .Shin, .Bet, .Ayin],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Bet, .Vav, .Alef],
    [.Bet, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Tav, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .He, .Yod, .Yod],
    [.Lamed, .Yod]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 88 ∧ verseTotal .Hebrew v0_305 = 5519 := ⟨rfl, rfl⟩

/-- Ezekiel 16:9 (Pym 33, 1556). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Het, .Tsadi, .KafFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Tet, .PeFinal],
    [.Dalet, .Mem, .Yod, .KafFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Samekh, .Kaf, .KafFinal],
    [.Bet, .Shin, .Mem, .NunFinal]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 33 ∧ verseTotal .Hebrew v0_306 = 1556 := ⟨rfl, rfl⟩

/-- Ezekiel 16:10 (Pym 37, 2995). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Bet, .Yod, .Shin, .KafFinal],
    [.Resh, .Qof, .Mem, .He],
    [.Vav, .Alef, .Nun, .Ayin, .Lamed, .KafFinal],
    [.Tav, .Het, .Shin],
    [.Vav, .Alef, .Het, .Bet, .Shin, .KafFinal],
    [.Bet, .Shin, .Shin],
    [.Vav, .Alef, .Kaf, .Samekh, .KafFinal],
    [.Mem, .Shin, .Yod]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 37 ∧ verseTotal .Hebrew v0_307 = 2995 := ⟨rfl, rfl⟩

/-- Ezekiel 16:11 (Pym 37, 1586). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Dalet, .KafFinal],
    [.Ayin, .Dalet, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Tsadi, .Mem, .Yod, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Vav, .Resh, .Bet, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Gimel, .Resh, .Vav, .Nun, .KafFinal]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 37 ∧ verseTotal .Hebrew v0_308 = 1586 := ⟨rfl, rfl⟩

/-- Ezekiel 16:12 (Pym 41, 3401). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Nun, .Zayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .KafFinal],
    [.Vav, .Ayin, .Gimel, .Yod, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Vav, .Ayin, .Tet, .Resh, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Bet, .Resh, .Alef, .Shin, .KafFinal]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 41 ∧ verseTotal .Hebrew v0_309 = 3401 := ⟨rfl, rfl⟩

/-- Ezekiel 16:13 (Pym 71, 5323). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Dalet, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Mem, .Lamed, .Bet, .Vav, .Shin, .KafFinal],
    [.Shin, .Shin, .Yod],
    [.Vav, .Mem, .Shin, .Yod],
    [.Vav, .Resh, .Qof, .Mem, .He],
    [.Samekh, .Lamed, .Tav],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Vav, .Tav, .Yod, .Pe, .Yod],
    [.Bet, .Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Tav, .Tsadi, .Lamed, .Het, .Yod],
    [.Lamed, .Mem, .Lamed, .Vav, .Kaf, .He]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 71 ∧ verseTotal .Hebrew v0_310 = 5323 := ⟨rfl, rfl⟩

/-- Ezekiel 16:14 (Pym 54, 2596). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .Pe, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.He, .Vav, .Alef],
    [.Bet, .He, .Dalet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 54 ∧ verseTotal .Hebrew v0_311 = 2596 := ⟨rfl, rfl⟩

/-- Ezekiel 16:15 (Pym 49, 4089). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Tet, .Het, .Yod],
    [.Bet, .Yod, .Pe, .Yod, .KafFinal],
    [.Vav, .Tav, .Zayin, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .Tav, .Shin, .Pe, .Kaf, .Yod],
    [.Alef, .Tav],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 49 ∧ verseTotal .Hebrew v0_312 = 4089 := ⟨rfl, rfl⟩

/-- Ezekiel 16:16 (Pym 50, 3468). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het, .Yod],
    [.Mem, .Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Vav, .Tav, .Ayin, .Shin, .Yod],
    [.Lamed, .KafFinal],
    [.Bet, .Mem, .Vav, .Tav],
    [.Tet, .Lamed, .Alef, .Vav, .Tav],
    [.Vav, .Tav, .Zayin, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 50 ∧ verseTotal .Hebrew v0_313 = 3468 := ⟨rfl, rfl⟩

/-- Ezekiel 16:17 (Pym 55, 5124). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het, .Yod],
    [.Kaf, .Lamed, .Yod],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal],
    [.Mem, .Zayin, .He, .Bet, .Yod],
    [.Vav, .Mem, .Kaf, .Samekh, .Pe, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Tav, .Ayin, .Shin, .Yod],
    [.Lamed, .KafFinal],
    [.Tsadi, .Lamed, .Mem, .Yod],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Tav, .Zayin, .Nun, .Yod],
    [.Bet, .MemFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 55 ∧ verseTotal .Hebrew v0_314 = 5124 := ⟨rfl, rfl⟩

/-- Ezekiel 16:18 (Pym 43, 4446). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het, .Yod],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Resh, .Qof, .Mem, .Tav, .KafFinal],
    [.Vav, .Tav, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .Yod],
    [.Vav, .Qof, .Tet, .Resh, .Tav, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 43 ∧ verseTotal .Hebrew v0_315 = 4446 := ⟨rfl, rfl⟩

/-- Ezekiel 16:19 (Pym 68, 4818). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Het, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Samekh, .Lamed, .Tav],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Vav, .Dalet, .Bet, .Shin],
    [.He, .Alef, .Kaf, .Lamed, .Tav, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Vav, .Yod, .He, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 68 ∧ verseTotal .Hebrew v0_316 = 4818 := ⟨rfl, rfl⟩

/-- Ezekiel 16:20 (Pym 54, 4563). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Tav, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.He, .Mem, .Ayin, .Tet],
    [.Mem, .Tav, .Zayin, .Nun, .Tav, .KafFinal]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 54 ∧ verseTotal .Hebrew v0_317 = 4563 := ⟨rfl, rfl⟩

/-- Ezekiel 16:21 (Pym 30, 2913). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Het, .Tet, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Vav, .Tav, .Tav, .Nun, .Yod, .MemFinal],
    [.Bet, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 30 ∧ verseTotal .Hebrew v0_318 = 2913 := ⟨rfl, rfl⟩

/-- Ezekiel 16:22 (Pym 66, 6246). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Tav, .Zayin, .Nun, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Bet, .He, .Yod, .Vav, .Tav, .KafFinal],
    [.Ayin, .Resh, .MemFinal],
    [.Vav, .Ayin, .Resh, .Yod, .He],
    [.Mem, .Tav, .Bet, .Vav, .Samekh, .Samekh, .Tav],
    [.Bet, .Dalet, .Mem, .KafFinal],
    [.He, .Yod, .Yod, .Tav]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 66 ∧ verseTotal .Hebrew v0_319 = 6246 := ⟨rfl, rfl⟩

/-- Ezekiel 16:23 (Pym 33, 1256). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Tav, .KafFinal],
    [.Alef, .Vav, .Yod],
    [.Alef, .Vav, .Yod],
    [.Lamed, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 33 ∧ verseTotal .Hebrew v0_320 = 1256 := ⟨rfl, rfl⟩

/-- Ezekiel 16:24 (Pym 26, 1872). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Nun, .Yod],
    [.Lamed, .KafFinal],
    [.Gimel, .Bet],
    [.Vav, .Tav, .Ayin, .Shin, .Yod],
    [.Lamed, .KafFinal],
    [.Resh, .Mem, .He],
    [.Bet, .Kaf, .Lamed],
    [.Resh, .Het, .Vav, .Bet]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 26 ∧ verseTotal .Hebrew v0_321 = 1872 := ⟨rfl, rfl⟩

/-- Ezekiel 16:25 (Pym 62, 7151). -/
def v0_322 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Nun, .Yod, .Tav],
    [.Resh, .Mem, .Tav, .KafFinal],
    [.Vav, .Tav, .Tav, .Ayin, .Bet, .Yod],
    [.Alef, .Tav],
    [.Yod, .Pe, .Yod, .KafFinal],
    [.Vav, .Tav, .Pe, .Shin, .Qof, .Yod],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Vav, .Tav, .Resh, .Bet, .Yod],
    [.Alef, .Tav],
    [.Tav, .Zayin, .Nun, .Tav, .KafFinal]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 62 ∧ verseTotal .Hebrew v0_322 = 7151 := ⟨rfl, rfl⟩

/-- Ezekiel 16:26 (Pym 47, 4046). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Zayin, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Kaf, .Nun, .Yod, .KafFinal],
    [.Gimel, .Dalet, .Lamed, .Yod],
    [.Bet, .Shin, .Resh],
    [.Vav, .Tav, .Resh, .Bet, .Yod],
    [.Alef, .Tav],
    [.Tav, .Zayin, .Nun, .Tav, .KafFinal],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Nun, .Yod]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 47 ∧ verseTotal .Hebrew v0_323 = 4046 := ⟨rfl, rfl⟩

/-- Ezekiel 16:27 (Pym 65, 5008). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Nun, .Tet, .Yod, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Gimel, .Resh, .Ayin],
    [.Het, .Qof, .KafFinal],
    [.Vav, .Alef, .Tav, .Nun, .KafFinal],
    [.Bet, .Nun, .Pe, .Shin],
    [.Shin, .Nun, .Alef, .Vav, .Tav, .Yod, .KafFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Nun, .Kaf, .Lamed, .Mem, .Vav, .Tav],
    [.Mem, .Dalet, .Resh, .Kaf, .KafFinal],
    [.Zayin, .Mem, .He]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 65 ∧ verseTotal .Hebrew v0_324 = 5008 := ⟨rfl, rfl⟩

/-- Ezekiel 16:28 (Pym 39, 3712). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Zayin, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Mem, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Bet, .Ayin, .Tav, .KafFinal],
    [.Vav, .Tav, .Zayin, .Nun, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Bet, .Ayin, .Tav]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 39 ∧ verseTotal .Hebrew v0_325 = 3712 := ⟨rfl, rfl⟩

/-- Ezekiel 16:29 (Pym 41, 4055). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Bet, .Yod],
    [.Alef, .Tav],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .Mem, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Shin, .Bet, .Ayin, .Tav]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 41 ∧ verseTotal .Hebrew v0_326 = 4055 := ⟨rfl, rfl⟩

/-- Ezekiel 16:30 (Pym 49, 3568). -/
def v0_327 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .Mem, .Lamed, .He],
    [.Lamed, .Bet, .Tav, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Shin, .Vav, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Mem, .Ayin, .Shin, .He],
    [.Alef, .Shin, .He],
    [.Zayin, .Vav, .Nun, .He],
    [.Shin, .Lamed, .Tet, .Tav]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 49 ∧ verseTotal .Hebrew v0_327 = 3568 := ⟨rfl, rfl⟩

/-- Ezekiel 16:31 (Pym 57, 4297). -/
def v0_328 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Gimel, .Bet, .KafFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Vav, .Resh, .Mem, .Tav, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Resh, .Het, .Vav, .Bet],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Zayin, .Vav, .Nun, .He],
    [.Lamed, .Qof, .Lamed, .Samekh],
    [.Alef, .Tav, .Nun, .NunFinal]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 57 ∧ verseTotal .Hebrew v0_328 = 4297 := ⟨rfl, rfl⟩

/-- Ezekiel 16:32 (Pym 26, 3177). -/
def v0_329 : VerseOf .Hebrew := [
    [.He, .Alef, .Shin, .He],
    [.He, .Mem, .Nun, .Alef, .Pe, .Tav],
    [.Tav, .Het, .Tav],
    [.Alef, .Yod, .Shin, .He],
    [.Tav, .Qof, .Het],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 26 ∧ verseTotal .Hebrew v0_329 = 3177 := ⟨rfl, rfl⟩

/-- Ezekiel 16:33 (Pym 67, 5302). -/
def v0_330 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Lamed],
    [.Zayin, .Nun, .Vav, .Tav],
    [.Yod, .Tav, .Nun, .Vav],
    [.Nun, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Nun, .Tav, .Tav],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Nun, .Yod, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Alef, .He, .Bet, .Yod, .KafFinal],
    [.Vav, .Tav, .Shin, .Het, .Dalet, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Bet, .Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 67 ∧ verseTotal .Hebrew v0_330 = 5302 := ⟨rfl, rfl⟩

/-- Ezekiel 16:34 (Pym 65, 4865). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .KafFinal],
    [.He, .Pe, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Zayin, .Vav, .Nun, .He],
    [.Vav, .Bet, .Tav, .Tav, .KafFinal],
    [.Alef, .Tav, .Nun, .NunFinal],
    [.Vav, .Alef, .Tav, .Nun, .NunFinal],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .He, .Pe, .KafFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 65 ∧ verseTotal .Hebrew v0_331 = 4865 := ⟨rfl, rfl⟩

/-- Ezekiel 16:35 (Pym 18, 820). -/
def v0_332 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Zayin, .Vav, .Nun, .He],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 18 ∧ verseTotal .Hebrew v0_332 = 820 := ⟨rfl, rfl⟩

/-- Ezekiel 16:36 (Pym 87, 6620). -/
def v0_333 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.He, .Shin, .Pe, .KafFinal],
    [.Nun, .Het, .Shin, .Tav, .KafFinal],
    [.Vav, .Tav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav, .KafFinal],
    [.Bet, .Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Alef, .He, .Bet, .Yod, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Kaf, .Dalet, .Mem, .Yod],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 87 ∧ verseTotal .Hebrew v0_333 = 6620 := ⟨rfl, rfl⟩

/-- Ezekiel 16:37 (Pym 102, 8956). -/
def v0_334 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Alef, .He, .Bet, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Resh, .Bet, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Nun, .Alef, .Tav],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Ayin, .Resh, .Vav, .Tav, .KafFinal],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Vav, .Tav, .KafFinal]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 102 ∧ verseTotal .Hebrew v0_334 = 8956 := ⟨rfl, rfl⟩

/-- Ezekiel 16:38 (Pym 40, 3796). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Tet, .Tav, .Yod, .KafFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Nun, .Alef, .Pe, .Vav, .Tav],
    [.Vav, .Shin, .Pe, .Kaf, .Tav],
    [.Dalet, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Dalet, .MemFinal],
    [.Het, .Mem, .He],
    [.Vav, .Qof, .Nun, .Alef, .He]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 40 ∧ verseTotal .Hebrew v0_335 = 3796 := ⟨rfl, rfl⟩

/-- Ezekiel 16:39 (Pym 77, 5782). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .He, .Resh, .Samekh, .Vav],
    [.Gimel, .Bet, .KafFinal],
    [.Vav, .Nun, .Tav, .Tsadi, .Vav],
    [.Resh, .Mem, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Pe, .Shin, .Yod, .Tet, .Vav],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal],
    [.Vav, .He, .Nun, .Yod, .Het, .Vav, .KafFinal],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Vav, .Ayin, .Resh, .Yod, .He]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 77 ∧ verseTotal .Hebrew v0_336 = 5782 := ⟨rfl, rfl⟩

/-- Ezekiel 16:40 (Pym 38, 2311). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Qof, .He, .Lamed],
    [.Vav, .Resh, .Gimel, .Mem, .Vav],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Alef, .Bet, .NunFinal],
    [.Vav, .Bet, .Tav, .Qof, .Vav, .KafFinal],
    [.Bet, .Het, .Resh, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 38 ∧ verseTotal .Hebrew v0_337 = 2311 := ⟨rfl, rfl⟩

/-- Ezekiel 16:41 (Pym 64, 5720). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .Pe, .Vav],
    [.Bet, .Tav, .Yod, .KafFinal],
    [.Bet, .Alef, .Shin],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Bet, .KafFinal],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .KafFinal],
    [.Mem, .Zayin, .Vav, .Nun, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav, .Nun, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Yod],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 64 ∧ verseTotal .Hebrew v0_338 = 5720 := ⟨rfl, rfl⟩

/-- Ezekiel 16:42 (Pym 40, 2984). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Het, .Tav, .Yod],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Vav, .Samekh, .Resh, .He],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Shin, .Qof, .Tet, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Kaf, .Ayin, .Samekh],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 40 ∧ verseTotal .Hebrew v0_339 = 2984 := ⟨rfl, rfl⟩

/-- Ezekiel 16:43 (Pym 94, 7118). -/
def v0_340 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Vav, .Tav, .Resh, .Gimel, .Zayin, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.He, .Alef],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.Nun, .Tav, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Zayin, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 94 ∧ verseTotal .Hebrew v0_340 = 7118 := ⟨rfl, rfl⟩

/-- Ezekiel 16:44 (Pym 28, 1739). -/
def v0_341 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Kaf, .Lamed],
    [.He, .Mem, .Shin, .Lamed],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .Mem, .Shin, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Alef, .Mem, .He],
    [.Bet, .Tav, .He]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 28 ∧ verseTotal .Hebrew v0_341 = 1739 := ⟨rfl, rfl⟩

/-- Ezekiel 16:45 (Pym 69, 5431). -/
def v0_342 : VerseOf .Hebrew := [
    [.Bet, .Tav],
    [.Alef, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Gimel, .Ayin, .Lamed, .Tav],
    [.Alef, .Yod, .Shin, .He],
    [.Vav, .Bet, .Nun, .Yod, .He],
    [.Vav, .Alef, .Het, .Vav, .Tav],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Ayin, .Lamed, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .He, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .NunFinal],
    [.Alef, .Mem, .Kaf, .NunFinal],
    [.Het, .Tav, .Yod, .Tav],
    [.Vav, .Alef, .Bet, .Yod, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 69 ∧ verseTotal .Hebrew v0_342 = 5431 := ⟨rfl, rfl⟩

/-- Ezekiel 16:46 (Pym 77, 4991). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Vav, .Tav, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.He, .Yod, .Vav, .Shin, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Alef, .Vav, .Lamed, .KafFinal],
    [.Vav, .Alef, .Het, .Vav, .Tav, .KafFinal],
    [.He, .Qof, .Tet, .Nun, .He],
    [.Mem, .Mem, .KafFinal],
    [.He, .Yod, .Vav, .Shin, .Bet, .Tav],
    [.Mem, .Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 77 ∧ verseTotal .Hebrew v0_343 = 4991 := ⟨rfl, rfl⟩

/-- Ezekiel 16:47 (Pym 53, 4303). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .He, .NunFinal],
    [.He, .Lamed, .Kaf, .Tav],
    [.Vav, .Bet, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .He, .NunFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Qof, .Tet],
    [.Vav, .Tav, .Shin, .Het, .Tav, .Yod],
    [.Mem, .He, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 53 ∧ verseTotal .Hebrew v0_344 = 4303 := ⟨rfl, rfl⟩

/-- Ezekiel 16:48 (Pym 57, 4307). -/
def v0_345 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Ayin, .Shin, .Tav, .He],
    [.Samekh, .Dalet, .MemFinal],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 57 ∧ verseTotal .Hebrew v0_345 = 4307 := ⟨rfl, rfl⟩

/-- Ezekiel 16:49 (Pym 72, 3778). -/
def v0_346 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Zayin, .He],
    [.He, .Yod, .He],
    [.Ayin, .Vav, .NunFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Shin, .Lamed, .Vav, .Tav],
    [.He, .Shin, .Qof, .Tet],
    [.He, .Yod, .He],
    [.Lamed, .He],
    [.Vav, .Lamed, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Yod, .Dalet],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Het, .Zayin, .Yod, .Qof, .He]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 72 ∧ verseTotal .Hebrew v0_346 = 3778 := ⟨rfl, rfl⟩

/-- Ezekiel 16:50 (Pym 42, 3850). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Bet, .He, .Yod, .Nun, .He],
    [.Vav, .Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Alef, .Samekh, .Yod, .Resh],
    [.Alef, .Tav, .He, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 42 ∧ verseTotal .Hebrew v0_347 = 3850 := ⟨rfl, rfl⟩

/-- Ezekiel 16:51 (Pym 73, 6968). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Kaf, .Het, .Tsadi, .Yod],
    [.Het, .Tet, .Alef, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Het, .Tet, .Alef, .He],
    [.Vav, .Tav, .Resh, .Bet, .Yod],
    [.Alef, .Tav],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Mem, .He, .Nun, .He],
    [.Vav, .Tav, .Tsadi, .Dalet, .Qof, .Yod],
    [.Alef, .Tav],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 73 ∧ verseTotal .Hebrew v0_348 = 6968 := ⟨rfl, rfl⟩

/-- Ezekiel 16:52 (Pym 82, 8099). -/
def v0_349 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Yod],
    [.Kaf, .Lamed, .Mem, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Lamed, .Lamed, .Tav],
    [.Lamed, .Alef, .Het, .Vav, .Tav, .KafFinal],
    [.Bet, .Het, .Tet, .Alef, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Ayin, .Bet, .Tav],
    [.Mem, .He, .NunFinal],
    [.Tav, .Tsadi, .Dalet, .Qof, .Nun, .He],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Vav, .Shin, .Yod],
    [.Vav, .Shin, .Alef, .Yod],
    [.Kaf, .Lamed, .Mem, .Tav, .KafFinal],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Alef, .Het, .Yod, .Vav, .Tav, .KafFinal]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 82 ∧ verseTotal .Hebrew v0_349 = 8099 := ⟨rfl, rfl⟩

/-- Ezekiel 16:53 (Pym 66, 7724). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Yod, .Tav, .He, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Yod, .Tav],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Shin, .Bet, .Yod, .Tav],
    [.Shin, .Bet, .Yod, .Tav, .Yod, .KafFinal],
    [.Bet, .Tav, .Vav, .Kaf, .He, .Nun, .He]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 66 ∧ verseTotal .Hebrew v0_350 = 7724 := ⟨rfl, rfl⟩

/-- Ezekiel 16:54 (Pym 37, 3899). -/
def v0_351 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Shin, .Alef, .Yod],
    [.Kaf, .Lamed, .Mem, .Tav, .KafFinal],
    [.Vav, .Nun, .Kaf, .Lamed, .Mem, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Bet, .Nun, .Het, .Mem, .KafFinal],
    [.Alef, .Tav, .NunFinal]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 37 ∧ verseTotal .Hebrew v0_351 = 3899 := ⟨rfl, rfl⟩

/-- Ezekiel 16:55 (Pym 73, 7179). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Vav, .Tav, .Yod, .KafFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Tav, .Shin, .Bet, .NunFinal],
    [.Lamed, .Qof, .Dalet, .Mem, .Tav, .NunFinal],
    [.Vav, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Tav, .Shin, .Bet, .NunFinal],
    [.Lamed, .Qof, .Dalet, .Mem, .Tav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Tav, .Shin, .Bet, .Yod, .Nun, .He],
    [.Lamed, .Qof, .Dalet, .Mem, .Tav, .Kaf, .NunFinal]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 73 ∧ verseTotal .Hebrew v0_352 = 7179 := ⟨rfl, rfl⟩

/-- Ezekiel 16:56 (Pym 36, 1713). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Vav, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Samekh, .Dalet, .MemFinal],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.Lamed, .Shin, .Mem, .Vav, .Ayin, .He],
    [.Bet, .Pe, .Yod, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Gimel, .Alef, .Vav, .Nun, .Yod, .KafFinal]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 36 ∧ verseTotal .Hebrew v0_353 = 1713 := ⟨rfl, rfl⟩

/-- Ezekiel 16:57 (Pym 64, 6433). -/
def v0_354 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Tav, .Gimel, .Lamed, .He],
    [.Resh, .Ayin, .Tav, .KafFinal],
    [.Kaf, .Mem, .Vav],
    [.Ayin, .Tav],
    [.Het, .Resh, .Pe, .Tav],
    [.Bet, .Nun, .Vav, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Shin, .Alef, .Tet, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 64 ∧ verseTotal .Hebrew v0_354 = 6433 := ⟨rfl, rfl⟩

/-- Ezekiel 16:58 (Pym 32, 3508). -/
def v0_355 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Zayin, .Mem, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Shin, .Alef, .Tav, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 32 ∧ verseTotal .Hebrew v0_355 = 3508 := ⟨rfl, rfl⟩

/-- Ezekiel 16:59 (Pym 50, 4784). -/
def v0_356 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Zayin, .Yod, .Tav],
    [.Alef, .Lamed, .He],
    [.Lamed, .He, .Pe, .Resh],
    [.Bet, .Resh, .Yod, .Tav]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 50 ∧ verseTotal .Hebrew v0_356 = 4784 := ⟨rfl, rfl⟩

/-- Ezekiel 16:60 (Pym 47, 3947). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Vav, .He, .Qof, .Mem, .Vav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 47 ∧ verseTotal .Hebrew v0_357 = 3947 := ⟨rfl, rfl⟩

/-- Ezekiel 16:61 (Pym 76, 7028). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Vav, .Nun, .Kaf, .Lamed, .Mem, .Tav],
    [.Bet, .Qof, .Het, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Vav, .Tav, .Yod, .KafFinal],
    [.He, .Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Mem, .Mem, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Qof, .Tet, .Nun, .Vav, .Tav],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .He, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Bet, .Resh, .Yod, .Tav, .KafFinal]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 76 ∧ verseTotal .Hebrew v0_358 = 7028 := ⟨rfl, rfl⟩

/-- Ezekiel 16:62 (Pym 35, 2689). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Yod, .Mem, .Vav, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 35 ∧ verseTotal .Hebrew v0_359 = 2689 := ⟨rfl, rfl⟩

/-- Ezekiel 16:63 (Pym 69, 4956). -/
def v0_360 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Zayin, .Kaf, .Resh, .Yod],
    [.Vav, .Bet, .Shin, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Pe, .Tav, .Het, .Vav, .NunFinal],
    [.Pe, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed, .Mem, .Tav, .KafFinal],
    [.Bet, .Kaf, .Pe, .Resh, .Yod],
    [.Lamed, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 69 ∧ verseTotal .Hebrew v0_360 = 4956 := ⟨rfl, rfl⟩

/-- Ezekiel 17:1 (Pym 18, 575). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 18 ∧ verseTotal .Hebrew v0_361 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 17:2 (Pym 29, 1872). -/
def v0_362 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Vav, .Dalet],
    [.Het, .Yod, .Dalet, .He],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Mem, .Shin, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 29 ∧ verseTotal .Hebrew v0_362 = 1872 := ⟨rfl, rfl⟩

/-- Ezekiel 17:3 (Pym 86, 5043). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Shin, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .KafFinal],
    [.He, .Alef, .Bet, .Resh],
    [.Mem, .Lamed, .Alef],
    [.He, .Nun, .Vav, .Tsadi, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.He, .Resh, .Qof, .Mem, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Tsadi, .Mem, .Resh, .Tav],
    [.He, .Alef, .Resh, .Zayin]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 86 ∧ verseTotal .Hebrew v0_363 = 5043 := ⟨rfl, rfl⟩

/-- Ezekiel 17:4 (Pym 44, 3163). -/
def v0_364 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Yod, .Nun, .Yod, .Qof, .Vav, .Tav, .Yod, .Vav],
    [.Qof, .Tet, .PeFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Resh, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 44 ∧ verseTotal .Hebrew v0_364 = 3163 := ⟨rfl, rfl⟩

/-- Ezekiel 17:5 (Pym 44, 3043). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Bet, .Shin, .Dalet, .He],
    [.Zayin, .Resh, .Ayin],
    [.Qof, .Het],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Tsadi, .Pe, .Tsadi, .Pe, .He],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 44 ∧ verseTotal .Hebrew v0_365 = 3043 := ⟨rfl, rfl⟩

/-- Ezekiel 17:6 (Pym 82, 7580). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Mem, .Het],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Gimel, .Pe, .NunFinal],
    [.Samekh, .Resh, .Het, .Tav],
    [.Shin, .Pe, .Lamed, .Tav],
    [.Qof, .Vav, .Mem, .He],
    [.Lamed, .Pe, .Nun, .Vav, .Tav],
    [.Dalet, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Shin, .Resh, .Shin, .Yod, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Yod, .He, .Yod, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Gimel, .Pe, .NunFinal],
    [.Vav, .Tav, .Ayin, .Shin],
    [.Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Pe, .Alef, .Resh, .Vav, .Tav]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 82 ∧ verseTotal .Hebrew v0_366 = 7580 := ⟨rfl, rfl⟩

/-- Ezekiel 17:7 (Pym 89, 5889). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Nun, .Shin, .Resh],
    [.Alef, .Het, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Nun, .Vav, .Tsadi, .He],
    [.Vav, .He, .Nun, .He],
    [.He, .Gimel, .Pe, .NunFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Pe, .Nun, .He],
    [.Shin, .Resh, .Shin, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Dalet, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.Shin, .Lamed, .Het, .He],
    [.Lamed, .Vav],
    [.Lamed, .He, .Shin, .Qof, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .He],
    [.Mem, .Ayin, .Resh, .Gimel, .Vav, .Tav],
    [.Mem, .Tet, .Ayin, .He]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 89 ∧ verseTotal .Hebrew v0_367 = 5889 := ⟨rfl, rfl⟩

/-- Ezekiel 17:8 (Pym 54, 4739). -/
def v0_368 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Shin, .Dalet, .He],
    [.Tet, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.Shin, .Tav, .Vav, .Lamed, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Nun, .PeFinal],
    [.Vav, .Lamed, .Shin, .Alef, .Tav],
    [.Pe, .Resh, .Yod],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Gimel, .Pe, .NunFinal],
    [.Alef, .Dalet, .Resh, .Tav]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 54 ∧ verseTotal .Hebrew v0_368 = 4739 := ⟨rfl, rfl⟩

/-- Ezekiel 17:9 (Pym 99, 8132). -/
def v0_369 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Tsadi, .Lamed, .Het],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav],
    [.Shin, .Resh, .Shin, .Yod, .He],
    [.Yod, .Nun, .Tav, .Qof],
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh, .Yod, .He],
    [.Yod, .Qof, .Vav, .Samekh, .Samekh],
    [.Vav, .Yod, .Bet, .Shin],
    [.Kaf, .Lamed],
    [.Tet, .Resh, .Pe, .Yod],
    [.Tsadi, .Mem, .Het, .He],
    [.Tav, .Yod, .Bet, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Zayin, .Resh, .Ayin],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Bet, .Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Lamed, .Mem, .Shin, .Alef, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .He],
    [.Mem, .Shin, .Resh, .Shin, .Yod, .He]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 99 ∧ verseTotal .Hebrew v0_369 = 8132 := ⟨rfl, rfl⟩

/-- Ezekiel 17:10 (Pym 53, 4907). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Shin, .Tav, .Vav, .Lamed, .He],
    [.He, .Tav, .Tsadi, .Lamed, .Het],
    [.He, .Lamed, .Vav, .Alef],
    [.Kaf, .Gimel, .Ayin, .Tav],
    [.Bet, .He],
    [.Resh, .Vav, .Het],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Tav, .Yod, .Bet, .Shin],
    [.Yod, .Bet, .Shin],
    [.Ayin, .Lamed],
    [.Ayin, .Resh, .Gimel, .Tav],
    [.Tsadi, .Mem, .Het, .He],
    [.Tav, .Yod, .Bet, .Shin]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 53 ∧ verseTotal .Hebrew v0_370 = 4907 := ⟨rfl, rfl⟩

/-- Ezekiel 17:11 (Pym 18, 575). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 18 ∧ verseTotal .Hebrew v0_371 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 17:12 (Pym 79, 4738). -/
def v0_372 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Nun, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Mem, .Resh, .Yod],
    [.He, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Bet, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .Yod, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 79 ∧ verseTotal .Hebrew v0_372 = 4738 := ⟨rfl, rfl⟩

/-- Ezekiel 17:13 (Pym 51, 3558). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav, .Vav],
    [.Bet, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Lamed, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Qof, .Het]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 51 ∧ verseTotal .Hebrew v0_373 = 3558 := ⟨rfl, rfl⟩

/-- Ezekiel 17:14 (Pym 40, 3967). -/
def v0_374 : VerseOf .Hebrew := [
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .He],
    [.Shin, .Pe, .Lamed, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Tav, .Nun, .Shin, .Alef],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Lamed, .Ayin, .Mem, .Dalet, .He]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 40 ∧ verseTotal .Hebrew v0_374 = 3967 := ⟨rfl, rfl⟩

/-- Ezekiel 17:15 (Pym 67, 4174). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Resh, .Dalet],
    [.Bet, .Vav],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Vav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Resh, .Bet],
    [.He, .Yod, .Tsadi, .Lamed, .Het],
    [.He, .Yod, .Mem, .Lamed, .Tet],
    [.He, .Ayin, .Shin, .He],
    [.Alef, .Lamed, .He],
    [.Vav, .He, .Pe, .Resh],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Nun, .Mem, .Lamed, .Tet]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 67 ∧ verseTotal .Hebrew v0_375 = 4174 := ⟨rfl, rfl⟩

/-- Ezekiel 17:16 (Pym 78, 5657). -/
def v0_376 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Mem, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Zayin, .He],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Tav, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Pe, .Resh],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 78 ∧ verseTotal .Hebrew v0_376 = 5657 := ⟨rfl, rfl⟩

/-- Ezekiel 17:17 (Pym 68, 4969). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Bet, .Het, .Yod, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Qof, .He, .Lamed],
    [.Resh, .Bet],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Tav, .Vav],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Shin, .Pe, .KafFinal],
    [.Samekh, .Lamed, .Lamed, .He],
    [.Vav, .Bet, .Bet, .Nun, .Vav, .Tav],
    [.Dalet, .Yod, .Qof],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Resh, .Bet, .Vav, .Tav]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 68 ∧ verseTotal .Hebrew v0_377 = 4969 := ⟨rfl, rfl⟩

/-- Ezekiel 17:18 (Pym 40, 2156). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Zayin, .He],
    [.Alef, .Lamed, .He],
    [.Lamed, .He, .Pe, .Resh],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 40 ∧ verseTotal .Hebrew v0_378 = 2156 := ⟨rfl, rfl⟩

/-- Ezekiel 17:19 (Pym 59, 4369). -/
def v0_379 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Zayin, .He],
    [.Vav, .Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Yod, .Resh],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 59 ∧ verseTotal .Hebrew v0_379 = 4369 := ⟨rfl, rfl⟩

/-- Ezekiel 17:20 (Pym 64, 6301). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Resh, .Shin, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Shin, .Tav, .Yod],
    [.Vav, .Nun, .Tav, .Pe, .Shin],
    [.Bet, .Mem, .Tsadi, .Vav, .Dalet, .Tav, .Yod],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav, .Tav, .Yod, .He, .Vav],
    [.Bet, .Bet, .Lamed, .He],
    [.Vav, .Nun, .Shin, .Pe, .Tet, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Yod]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 64 ∧ verseTotal .Hebrew v0_380 = 6301 := ⟨rfl, rfl⟩

/-- Ezekiel 17:21 (Pym 65, 3968). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Resh, .Het, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Gimel, .Pe, .Yod, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Vav, .He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Resh, .Vav, .Het],
    [.Yod, .Pe, .Resh, .Shin, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 65 ∧ verseTotal .Hebrew v0_381 = 3968 := ⟨rfl, rfl⟩

/-- Ezekiel 17:22 (Pym 78, 6598). -/
def v0_382 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Mem, .Tsadi, .Mem, .Resh, .Tav],
    [.He, .Alef, .Resh, .Zayin],
    [.He, .Resh, .Mem, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Mem, .Resh, .Alef, .Shin],
    [.Yod, .Nun, .Qof, .Vav, .Tav, .Yod, .Vav],
    [.Resh, .KafFinal],
    [.Alef, .Qof, .Tet, .PeFinal],
    [.Vav, .Shin, .Tav, .Lamed, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Gimel, .Bet, .He],
    [.Vav, .Tav, .Lamed, .Vav, .Lamed]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 78 ∧ verseTotal .Hebrew v0_382 = 6598 := ⟨rfl, rfl⟩

/-- Ezekiel 17:23 (Pym 80, 6723). -/
def v0_383 : VerseOf .Hebrew := [
    [.Bet, .He, .Resh],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Tav, .Lamed, .Nun, .Vav],
    [.Vav, .Nun, .Shin, .Alef],
    [.Ayin, .Nun, .PeFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Pe, .Resh, .Yod],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .Resh, .Zayin],
    [.Alef, .Dalet, .Yod, .Resh],
    [.Vav, .Shin, .Kaf, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Kaf, .Nun, .PeFinal],
    [.Bet, .Tsadi, .Lamed],
    [.Dalet, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.Tav, .Shin, .Kaf, .Nun, .He]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 80 ∧ verseTotal .Hebrew v0_383 = 6723 := ⟨rfl, rfl⟩

/-- Ezekiel 17:24 (Pym 85, 6338). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Pe, .Lamed, .Tav, .Yod],
    [.Ayin, .TsadiFinal],
    [.Gimel, .Bet, .He],
    [.He, .Gimel, .Bet, .He, .Tav, .Yod],
    [.Ayin, .TsadiFinal],
    [.Shin, .Pe, .Lamed],
    [.He, .Vav, .Bet, .Shin, .Tav, .Yod],
    [.Ayin, .TsadiFinal],
    [.Lamed, .Het],
    [.Vav, .He, .Pe, .Resh, .Het, .Tav, .Yod],
    [.Ayin, .TsadiFinal],
    [.Yod, .Bet, .Shin],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 85 ∧ verseTotal .Hebrew v0_384 = 6338 := ⟨rfl, rfl⟩

/-- Ezekiel 18:1 (Pym 18, 575). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 18 ∧ verseTotal .Hebrew v0_385 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 18:2 (Pym 64, 4927). -/
def v0_386 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Lamed],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Vav, .Tav],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Samekh, .Resh],
    [.Vav, .Shin, .Nun, .Yod],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Tav, .Qof, .He, .Yod, .Nun, .He]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 64 ∧ verseTotal .Hebrew v0_386 = 4927 := ⟨rfl, rfl⟩

/-- Ezekiel 18:3 (Pym 44, 1807). -/
def v0_387 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Shin, .Lamed],
    [.He, .Mem, .Shin, .Lamed],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 44 ∧ verseTotal .Hebrew v0_387 = 1807 := ⟨rfl, rfl⟩

/-- Ezekiel 18:4 (Pym 51, 3837). -/
def v0_388 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin, .Vav, .Tav],
    [.Lamed, .Yod],
    [.He, .Nun, .He],
    [.Kaf, .Nun, .Pe, .Shin],
    [.He, .Alef, .Bet],
    [.Vav, .Kaf, .Nun, .Pe, .Shin],
    [.He, .Bet, .NunFinal],
    [.Lamed, .Yod],
    [.He, .Nun, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.He, .Yod, .Alef],
    [.Tav, .Mem, .Vav, .Tav]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 51 ∧ verseTotal .Hebrew v0_388 = 3837 := ⟨rfl, rfl⟩

/-- Ezekiel 18:5 (Pym 27, 1596). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 27 ∧ verseTotal .Hebrew v0_389 = 1596 := ⟨rfl, rfl⟩

/-- Ezekiel 18:6 (Pym 68, 4185). -/
def v0_390 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.Alef, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Lamed, .Alef],
    [.Tet, .Mem, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Shin, .He],
    [.Nun, .Dalet, .He],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Bet]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 68 ∧ verseTotal .Hebrew v0_390 = 4185 := ⟨rfl, rfl⟩

/-- Ezekiel 18:7 (Pym 55, 2605). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Nun, .He],
    [.Het, .Bet, .Lamed, .Tav, .Vav],
    [.Het, .Vav, .Bet],
    [.Yod, .Shin, .Yod, .Bet],
    [.Gimel, .Zayin, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Zayin, .Lamed],
    [.Lamed, .Het, .Mem, .Vav],
    [.Lamed, .Resh, .Ayin, .Bet],
    [.Yod, .Tav, .NunFinal],
    [.Vav, .Ayin, .Yod, .Resh, .MemFinal],
    [.Yod, .Kaf, .Samekh, .He],
    [.Bet, .Gimel, .Dalet]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 55 ∧ verseTotal .Hebrew v0_391 = 2605 := ⟨rfl, rfl⟩

/-- Ezekiel 18:8 (Pym 52, 4487). -/
def v0_392 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Shin, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Vav, .Tav, .Resh, .Bet, .Yod, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Het],
    [.Mem, .Ayin, .Vav, .Lamed],
    [.Yod, .Shin, .Yod, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Mem, .Tav],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Yod, .Shin]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 52 ∧ verseTotal .Hebrew v0_392 = 4487 := ⟨rfl, rfl⟩

/-- Ezekiel 18:9 (Pym 52, 3277). -/
def v0_393 : VerseOf .Hebrew := [
    [.Bet, .Het, .Qof, .Vav, .Tav, .Yod],
    [.Yod, .He, .Lamed, .KafFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Mem, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.He, .Vav, .Alef],
    [.Het, .Yod, .He],
    [.Yod, .Het, .Yod, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 52 ∧ verseTotal .Hebrew v0_393 = 3277 := ⟨rfl, rfl⟩

/-- Ezekiel 18:10 (Pym 31, 1456). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Lamed, .Yod, .Dalet],
    [.Bet, .NunFinal],
    [.Pe, .Resh, .Yod, .TsadiFinal],
    [.Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Het],
    [.Mem, .Alef, .Het, .Dalet],
    [.Mem, .Alef, .Lamed, .He]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 31 ∧ verseTotal .Hebrew v0_394 = 1456 := ⟨rfl, rfl⟩

/-- Ezekiel 18:11 (Pym 43, 2765). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Tet, .Mem, .Alef]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 43 ∧ verseTotal .Hebrew v0_395 = 2765 := ⟨rfl, rfl⟩

/-- Ezekiel 18:12 (Pym 56, 2666). -/
def v0_396 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.He, .Vav, .Nun, .He],
    [.Gimel, .Zayin, .Lamed, .Vav, .Tav],
    [.Gimel, .Zayin, .Lamed],
    [.Het, .Bet, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Bet],
    [.Vav, .Alef, .Lamed],
    [.He, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Ayin, .Shin, .He]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 56 ∧ verseTotal .Hebrew v0_396 = 2666 := ⟨rfl, rfl⟩

/-- Ezekiel 18:13 (Pym 60, 4872). -/
def v0_397 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Shin, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Vav, .Tav, .Resh, .Bet, .Yod, .Tav],
    [.Lamed, .Qof, .Het],
    [.Vav, .Het, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Shin, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Dalet, .Mem, .Yod, .Vav],
    [.Bet, .Vav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 60 ∧ verseTotal .Hebrew v0_397 = 4872 := ⟨rfl, rfl⟩

/-- Ezekiel 18:14 (Pym 48, 2873). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Yod, .Resh, .Alef, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Kaf, .He, .NunFinal]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 48 ∧ verseTotal .Hebrew v0_398 = 2873 := ⟨rfl, rfl⟩

/-- Ezekiel 18:15 (Pym 52, 3503). -/
def v0_399 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.Alef, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Lamed, .Alef],
    [.Tet, .Mem, .Alef]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 52 ∧ verseTotal .Hebrew v0_399 = 3503 := ⟨rfl, rfl⟩
