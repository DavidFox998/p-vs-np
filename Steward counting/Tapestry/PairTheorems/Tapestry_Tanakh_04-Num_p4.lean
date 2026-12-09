/-!
# The Tapestry — Tanakh 04-Num, part 4 of 4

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


/-- Numbers 33:44 (Pym 33, 1186). -/
def v3_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Alef, .Bet, .Tav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Yod, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v3_0_pair : verseCount .Hebrew v3_0 = 33 ∧ verseTotal .Hebrew v3_0 = 1186 := ⟨rfl, rfl⟩

/-- Numbers 33:45 (Pym 22, 477). -/
def v3_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Ayin, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Dalet, .Yod, .Bet, .NunFinal],
    [.Gimel, .Dalet]
  ]
theorem v3_1_pair : verseCount .Hebrew v3_1 = 22 ∧ verseTotal .Hebrew v3_1 = 477 := ⟨rfl, rfl⟩

/-- Numbers 33:46 (Pym 29, 1028). -/
def v3_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Dalet, .Yod, .Bet, .NunFinal],
    [.Gimel, .Dalet],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Lamed, .Mem, .NunFinal],
    [.Dalet, .Bet, .Lamed, .Tav, .Yod, .Mem, .He]
  ]
theorem v3_2_pair : verseCount .Hebrew v3_2 = 29 ∧ verseTotal .Hebrew v3_2 = 1028 := ⟨rfl, rfl⟩

/-- Numbers 33:47 (Pym 39, 1725). -/
def v3_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Ayin, .Lamed, .Mem, .NunFinal],
    [.Dalet, .Bet, .Lamed, .Tav, .Yod, .Mem, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .He, .Resh, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Nun, .Bet, .Vav]
  ]
theorem v3_3_pair : verseCount .Hebrew v3_3 = 39 ∧ verseTotal .Hebrew v3_3 = 1725 := ⟨rfl, rfl⟩

/-- Numbers 33:48 (Pym 39, 2125). -/
def v3_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .He, .Resh, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav]
  ]
theorem v3_4_pair : verseCount .Hebrew v3_4 = 39 ∧ verseTotal .Hebrew v3_4 = 2125 := ⟨rfl, rfl⟩

/-- Numbers 33:49 (Pym 40, 2850). -/
def v3_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Yod, .Shin, .Mem, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Bet, .Lamed],
    [.He, .Shin, .Tet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v3_5_pair : verseCount .Hebrew v3_5 = 40 ∧ verseTotal .Hebrew v3_5 = 2850 := ⟨rfl, rfl⟩

/-- Numbers 33:50 (Pym 37, 2206). -/
def v3_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v3_6_pair : verseCount .Hebrew v3_6 = 37 ∧ verseTotal .Hebrew v3_6 = 2206 := ⟨rfl, rfl⟩

/-- Numbers 33:51 (Pym 48, 3538). -/
def v3_7 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v3_7_pair : verseCount .Hebrew v3_7 = 48 ∧ verseTotal .Hebrew v3_7 = 3538 := ⟨rfl, rfl⟩

/-- Numbers 33:52 (Pym 75, 7279). -/
def v3_8 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Kaf, .Yod, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tsadi, .Lamed, .Mem, .Yod],
    [.Mem, .Samekh, .Kaf, .Tav, .MemFinal],
    [.Tav, .Alef, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Mem, .Tav, .MemFinal],
    [.Tav, .Shin, .Mem, .Yod, .Dalet, .Vav]
  ]
theorem v3_8_pair : verseCount .Hebrew v3_8 = 75 ∧ verseTotal .Hebrew v3_8 = 7279 := ⟨rfl, rfl⟩

/-- Numbers 33:53 (Pym 43, 5432). -/
def v3_9 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Bet, .Tav, .MemFinal],
    [.Bet, .He],
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav, .He]
  ]
theorem v3_9_pair : verseCount .Hebrew v3_9 = 43 ∧ verseTotal .Hebrew v3_9 = 5432 := ⟨rfl, rfl⟩

/-- Numbers 33:54 (Pym 100, 9295). -/
def v3_10 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Tav, .Resh, .Bet, .Vav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Vav, .Lamed, .Mem, .Ayin, .Tet],
    [.Tav, .Mem, .Ayin, .Yod, .Tet],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Vav],
    [.Shin, .Mem, .He],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Mem, .Tet, .Vav, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Tav, .Nun, .Het, .Lamed, .Vav]
  ]
theorem v3_10_pair : verseCount .Hebrew v3_10 = 100 ∧ verseTotal .Hebrew v3_10 = 9295 := ⟨rfl, rfl⟩

/-- Numbers 33:55 (Pym 96, 7607). -/
def v3_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Resh, .Yod, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Vav, .Tav, .Yod, .Resh, .Vav],
    [.Mem, .He, .MemFinal],
    [.Lamed, .Shin, .Kaf, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Tsadi, .Nun, .Yod, .Nun, .MemFinal],
    [.Bet, .Tsadi, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tsadi, .Resh, .Resh, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .He]
  ]
theorem v3_11_pair : verseCount .Hebrew v3_11 = 96 ∧ verseTotal .Hebrew v3_11 = 7607 := ⟨rfl, rfl⟩

/-- Numbers 33:56 (Pym 28, 2358). -/
def v3_12 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Mem, .Yod, .Tav, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v3_12_pair : verseCount .Hebrew v3_12 = 28 ∧ verseTotal .Hebrew v3_12 = 2358 := ⟨rfl, rfl⟩

/-- Numbers 34:1 (Pym 18, 895). -/
def v3_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v3_13_pair : verseCount .Hebrew v3_13 = 18 ∧ verseTotal .Hebrew v3_13 = 895 := ⟨rfl, rfl⟩

/-- Numbers 34:2 (Pym 75, 5725). -/
def v3_14 : VerseOf .Hebrew := [
    [.Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Pe, .Lamed],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Lamed, .Gimel, .Bet, .Lamed, .Tav, .Yod, .He]
  ]
theorem v3_14_pair : verseCount .Hebrew v3_14 = 75 ∧ verseTotal .Hebrew v3_14 = 5725 := ⟨rfl, rfl⟩

/-- Numbers 34:3 (Pym 57, 1982). -/
def v3_15 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Gimel, .Bet],
    [.Mem, .Qof, .Tsadi, .He],
    [.Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het],
    [.Qof, .Dalet, .Mem, .He]
  ]
theorem v3_15_pair : verseCount .Hebrew v3_15 = 57 ∧ verseTotal .Hebrew v3_15 = 1982 := ⟨rfl, rfl⟩

/-- Numbers 34:4 (Pym 76, 4302). -/
def v3_16 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Ayin, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Tsadi, .Nun, .He],
    [.Vav, .He, .Yod, .He],
    [.Tav, .Vav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Het, .Tsadi, .Resh],
    [.Alef, .Dalet, .Resh],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Ayin, .Tsadi, .Mem, .Nun, .He]
  ]
theorem v3_16_pair : verseCount .Hebrew v3_16 = 76 ∧ verseTotal .Hebrew v3_16 = 4302 := ⟨rfl, rfl⟩

/-- Numbers 34:5 (Pym 39, 1933). -/
def v3_17 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Bet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Ayin, .Tsadi, .Mem, .Vav, .NunFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Vav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.He, .Yod, .Mem, .He]
  ]
theorem v3_17_pair : verseCount .Hebrew v3_17 = 39 ∧ verseTotal .Hebrew v3_17 = 1933 := ⟨rfl, rfl⟩

/-- Numbers 34:6 (Pym 42, 586). -/
def v3_18 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .MemFinal]
  ]
theorem v3_18_pair : verseCount .Hebrew v3_18 = 42 ∧ verseTotal .Hebrew v3_18 = 586 := ⟨rfl, rfl⟩

/-- Numbers 34:7 (Pym 39, 1904). -/
def v3_19 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Tav, .Tav, .Alef, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Resh],
    [.He, .He, .Resh]
  ]
theorem v3_19_pair : verseCount .Hebrew v3_19 = 39 ∧ verseTotal .Hebrew v3_19 = 1904 := ⟨rfl, rfl⟩

/-- Numbers 34:8 (Pym 33, 2810). -/
def v3_20 : VerseOf .Hebrew := [
    [.Mem, .He, .Resh],
    [.He, .He, .Resh],
    [.Tav, .Tav, .Alef, .Vav],
    [.Lamed, .Bet, .Alef],
    [.Het, .Mem, .Tav],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Vav, .Tsadi, .Alef, .Tav],
    [.He, .Gimel, .Bet, .Lamed],
    [.Tsadi, .Dalet, .Dalet, .He]
  ]
theorem v3_20_pair : verseCount .Hebrew v3_20 = 33 ∧ verseTotal .Hebrew v3_20 = 2810 := ⟨rfl, rfl⟩

/-- Numbers 34:9 (Pym 48, 2306). -/
def v3_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Bet, .Lamed],
    [.Zayin, .Pe, .Resh, .Nun, .He],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Vav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.Het, .Tsadi, .Resh],
    [.Ayin, .Yod, .Nun, .NunFinal],
    [.Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v3_21_pair : verseCount .Hebrew v3_21 = 48 ∧ verseTotal .Hebrew v3_21 = 2306 := ⟨rfl, rfl⟩

/-- Numbers 34:10 (Pym 32, 2121). -/
def v3_22 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Alef, .Vav, .Yod, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Gimel, .Bet, .Vav, .Lamed],
    [.Qof, .Dalet, .Mem, .He],
    [.Mem, .Het, .Tsadi, .Resh],
    [.Ayin, .Yod, .Nun, .NunFinal],
    [.Shin, .Pe, .Mem, .He]
  ]
theorem v3_22_pair : verseCount .Hebrew v3_22 = 32 ∧ verseTotal .Hebrew v3_22 = 2121 := ⟨rfl, rfl⟩

/-- Numbers 34:11 (Pym 53, 3100). -/
def v3_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Gimel, .Bet, .Lamed],
    [.Mem, .Shin, .Pe, .MemFinal],
    [.He, .Resh, .Bet, .Lamed, .He],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Yod, .NunFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Vav, .Mem, .Het, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Yod, .MemFinal],
    [.Kaf, .Nun, .Resh, .Tav],
    [.Qof, .Dalet, .Mem, .He]
  ]
theorem v3_23_pair : verseCount .Hebrew v3_23 = 53 ∧ verseTotal .Hebrew v3_23 = 3100 := ⟨rfl, rfl⟩

/-- Numbers 34:12 (Pym 57, 3381). -/
def v3_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.He, .Yod, .Resh, .Dalet, .Nun, .He],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Vav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het],
    [.Zayin, .Alef, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Gimel, .Bet, .Lamed, .Tav, .Yod, .He],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v3_24_pair : verseCount .Hebrew v3_24 = 57 ∧ verseTotal .Hebrew v3_24 = 3381 := ⟨rfl, rfl⟩

/-- Numbers 34:13 (Pym 76, 7769). -/
def v3_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .Nun, .Het, .Lamed, .Vav],
    [.Alef, .Tav, .He],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Tav, .Shin, .Ayin, .Tav],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Mem, .Tet, .He]
  ]
theorem v3_25_pair : verseCount .Hebrew v3_25 = 76 ∧ verseTotal .Hebrew v3_25 = 7769 := ⟨rfl, rfl⟩

/-- Numbers 34:14 (Pym 66, 3713). -/
def v3_26 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Qof, .Het, .Vav],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Vav, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Dalet, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .Qof, .Het, .Vav],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal]
  ]
theorem v3_26_pair : verseCount .Hebrew v3_26 = 66 ∧ verseTotal .Hebrew v3_26 = 3713 := ⟨rfl, rfl⟩

/-- Numbers 34:15 (Pym 47, 2904). -/
def v3_27 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Yod],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Mem, .Tet, .He],
    [.Lamed, .Qof, .Het, .Vav],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav],
    [.Qof, .Dalet, .Mem, .He],
    [.Mem, .Zayin, .Resh, .Het, .He]
  ]
theorem v3_27_pair : verseCount .Hebrew v3_27 = 47 ∧ verseTotal .Hebrew v3_27 = 2904 := ⟨rfl, rfl⟩

/-- Numbers 34:16 (Pym 18, 895). -/
def v3_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v3_28_pair : verseCount .Hebrew v3_28 = 18 ∧ verseTotal .Hebrew v3_28 = 895 := ⟨rfl, rfl⟩

/-- Numbers 34:17 (Pym 50, 3523). -/
def v3_29 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Het, .Lamed, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal]
  ]
theorem v3_29_pair : verseCount .Hebrew v3_29 = 50 ∧ verseTotal .Hebrew v3_29 = 3523 := ⟨rfl, rfl⟩

/-- Numbers 34:18 (Pym 33, 2177). -/
def v3_30 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Nun, .Shin, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Mem, .Mem, .Tet, .He],
    [.Tav, .Qof, .Het, .Vav],
    [.Lamed, .Nun, .Het, .Lamed],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_30_pair : verseCount .Hebrew v3_30 = 33 ∧ verseTotal .Hebrew v3_30 = 2177 := ⟨rfl, rfl⟩

/-- Numbers 34:19 (Pym 32, 1557). -/
def v3_31 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He]
  ]
theorem v3_31_pair : verseCount .Hebrew v3_31 = 32 ∧ verseTotal .Hebrew v3_31 = 1557 := ⟨rfl, rfl⟩

/-- Numbers 34:20 (Pym 26, 1182). -/
def v3_32 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .He, .Vav, .Dalet]
  ]
theorem v3_32_pair : verseCount .Hebrew v3_32 = 26 ∧ verseTotal .Hebrew v3_32 = 1182 := ⟨rfl, rfl⟩

/-- Numbers 34:21 (Pym 21, 503). -/
def v3_33 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Lamed, .Yod, .Dalet, .Dalet],
    [.Bet, .NunFinal],
    [.Kaf, .Samekh, .Lamed, .Vav, .NunFinal]
  ]
theorem v3_33_pair : verseCount .Hebrew v3_33 = 21 ∧ verseTotal .Hebrew v3_33 = 503 := ⟨rfl, rfl⟩

/-- Numbers 34:22 (Pym 23, 784). -/
def v3_34 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Nun, .Shin, .Yod, .Alef],
    [.Bet, .Qof, .Yod],
    [.Bet, .NunFinal],
    [.Yod, .Gimel, .Lamed, .Yod]
  ]
theorem v3_34_pair : verseCount .Hebrew v3_34 = 23 ∧ verseTotal .Hebrew v3_34 = 784 := ⟨rfl, rfl⟩

/-- Numbers 34:23 (Pym 33, 1386). -/
def v3_35 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Nun, .Shin, .Yod, .Alef],
    [.Het, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Pe, .Dalet]
  ]
theorem v3_35_pair : verseCount .Hebrew v3_35 = 33 ∧ verseTotal .Hebrew v3_35 = 1386 := ⟨rfl, rfl⟩

/-- Numbers 34:24 (Pym 28, 1512). -/
def v3_36 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef],
    [.Qof, .Mem, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .Tet, .NunFinal]
  ]
theorem v3_36_pair : verseCount .Hebrew v3_36 = 28 ∧ verseTotal .Hebrew v3_36 = 1512 := ⟨rfl, rfl⟩

/-- Numbers 34:25 (Pym 29, 1271). -/
def v3_37 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Nun, .Shin, .Yod, .Alef],
    [.Alef, .Lamed, .Yod, .Tsadi, .Pe, .NunFinal],
    [.Bet, .NunFinal],
    [.Pe, .Resh, .Nun, .KafFinal]
  ]
theorem v3_37_pair : verseCount .Hebrew v3_37 = 29 ∧ verseTotal .Hebrew v3_37 = 1271 := ⟨rfl, rfl⟩

/-- Numbers 34:26 (Pym 28, 1682). -/
def v3_38 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Nun, .Shin, .Yod, .Alef],
    [.Pe, .Lamed, .Tet, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .NunFinal]
  ]
theorem v3_38_pair : verseCount .Hebrew v3_38 = 28 ∧ verseTotal .Hebrew v3_38 = 1682 := ⟨rfl, rfl⟩

/-- Numbers 34:27 (Pym 27, 1480). -/
def v3_39 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Yod, .Alef],
    [.Alef, .Het, .Yod, .He, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod]
  ]
theorem v3_39_pair : verseCount .Hebrew v3_39 = 27 ∧ verseTotal .Hebrew v3_39 = 1480 := ⟨rfl, rfl⟩

/-- Numbers 34:28 (Pym 30, 1390). -/
def v3_40 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Pe, .Dalet, .He, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .He, .Vav, .Dalet]
  ]
theorem v3_40_pair : verseCount .Hebrew v3_40 = 30 ∧ verseTotal .Hebrew v3_40 = 1390 := ⟨rfl, rfl⟩

/-- Numbers 34:29 (Pym 35, 2269). -/
def v3_41 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Het, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v3_41_pair : verseCount .Hebrew v3_41 = 35 ∧ verseTotal .Hebrew v3_41 = 2269 := ⟨rfl, rfl⟩

/-- Numbers 35:1 (Pym 37, 2206). -/
def v3_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v3_42_pair : verseCount .Hebrew v3_42 = 37 ∧ verseTotal .Hebrew v3_42 = 2206 := ⟨rfl, rfl⟩

/-- Numbers 35:2 (Pym 67, 6164). -/
def v3_43 : VerseOf .Hebrew := [
    [.Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Nun, .Het, .Lamed, .Tav],
    [.Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Vav, .Mem, .Gimel, .Resh, .Shin],
    [.Lamed, .Ayin, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v3_43_pair : verseCount .Hebrew v3_43 = 67 ∧ verseTotal .Hebrew v3_43 = 6164 := ⟨rfl, rfl⟩

/-- Numbers 35:3 (Pym 48, 3451). -/
def v3_44 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Vav, .Mem, .Gimel, .Resh, .Shin, .Yod, .He, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Bet, .He, .Mem, .Tav, .MemFinal],
    [.Vav, .Lamed, .Resh, .Kaf, .Shin, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Het, .Yod, .Tav, .MemFinal]
  ]
theorem v3_44_pair : verseCount .Hebrew v3_44 = 48 ∧ verseTotal .Hebrew v3_44 = 3451 := ⟨rfl, rfl⟩

/-- Numbers 35:4 (Pym 46, 3338). -/
def v3_45 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Gimel, .Resh, .Shin, .Yod],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Qof, .Yod, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Het, .Vav, .Tsadi, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Mem, .He],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v3_45_pair : verseCount .Hebrew v3_45 = 46 ∧ verseTotal .Hebrew v3_45 = 3338 := ⟨rfl, rfl⟩

/-- Numbers 35:5 (Pym 113, 7520). -/
def v3_46 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Dalet, .Tav, .MemFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Yod, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Gimel, .Resh, .Shin, .Yod],
    [.He, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v3_46_pair : verseCount .Hebrew v3_46 = 113 ∧ verseTotal .Hebrew v3_46 = 7520 := ⟨rfl, rfl⟩

/-- Numbers 35:6 (Pym 73, 8191). -/
def v3_47 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Shin],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Qof, .Lamed, .Tet],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Nun, .Samekh],
    [.Shin, .Mem, .He],
    [.He, .Resh, .Tsadi, .Het],
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh]
  ]
theorem v3_47_pair : verseCount .Hebrew v3_47 = 73 ∧ verseTotal .Hebrew v3_47 = 8191 := ⟨rfl, rfl⟩

/-- Numbers 35:7 (Pym 47, 4323). -/
def v3_48 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Ayin, .Yod, .Resh],
    [.Alef, .Tav, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He, .NunFinal]
  ]
theorem v3_48_pair : verseCount .Hebrew v3_48 = 47 ∧ verseTotal .Hebrew v3_48 = 4323 := ⟨rfl, rfl⟩

/-- Numbers 35:8 (Pym 82, 7531). -/
def v3_49 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .Nun, .Vav],
    [.Mem, .Alef, .Het, .Zayin, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Tav],
    [.He, .Resh, .Bet],
    [.Tav, .Resh, .Bet, .Vav],
    [.Vav, .Mem, .Alef, .Tav],
    [.He, .Mem, .Ayin, .Tet],
    [.Tav, .Mem, .Ayin, .Yod, .Tet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Pe, .Yod],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Het, .Lamed, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Ayin, .Resh, .Yod, .Vav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v3_49_pair : verseCount .Hebrew v3_49 = 82 ∧ verseTotal .Hebrew v3_49 = 7531 := ⟨rfl, rfl⟩

/-- Numbers 35:9 (Pym 18, 895). -/
def v3_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v3_50_pair : verseCount .Hebrew v3_50 = 18 ∧ verseTotal .Hebrew v3_50 = 895 := ⟨rfl, rfl⟩

/-- Numbers 35:10 (Pym 47, 3512). -/
def v3_51 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v3_51_pair : verseCount .Hebrew v3_51 = 47 ∧ verseTotal .Hebrew v3_51 = 3512 := ⟨rfl, rfl⟩

/-- Numbers 35:11 (Pym 50, 3767). -/
def v3_52 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Qof, .Lamed, .Tet],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Nun, .Samekh],
    [.Shin, .Mem, .He],
    [.Resh, .Tsadi, .Het],
    [.Mem, .Kaf, .He],
    [.Nun, .Pe, .Shin],
    [.Bet, .Shin, .Gimel, .Gimel, .He]
  ]
theorem v3_52_pair : verseCount .Hebrew v3_52 = 50 ∧ verseTotal .Hebrew v3_52 = 3767 := ⟨rfl, rfl⟩

/-- Numbers 35:12 (Pym 51, 2428). -/
def v3_53 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Qof, .Lamed, .Tet],
    [.Mem, .Gimel, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav],
    [.He, .Resh, .Tsadi, .Het],
    [.Ayin, .Dalet],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v3_53_pair : verseCount .Hebrew v3_53 = 51 ∧ verseTotal .Hebrew v3_53 = 2428 := ⟨rfl, rfl⟩

/-- Numbers 35:13 (Pym 31, 3317). -/
def v3_54 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .Nun, .Vav],
    [.Shin, .Shin],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Qof, .Lamed, .Tet],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v3_54_pair : verseCount .Hebrew v3_54 = 31 ∧ verseTotal .Hebrew v3_54 = 3317 := ⟨rfl, rfl⟩

/-- Numbers 35:14 (Pym 59, 6458). -/
def v3_55 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Shin, .Lamed, .Shin],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Shin],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Qof, .Lamed, .Tet],
    [.Tav, .He, .Yod, .Yod, .Nun, .He]
  ]
theorem v3_55_pair : verseCount .Hebrew v3_55 = 59 ∧ verseTotal .Hebrew v3_55 = 6458 := ⟨rfl, rfl⟩

/-- Numbers 35:15 (Pym 66, 5088). -/
def v3_56 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.Vav, .Lamed, .Tav, .Vav, .Shin, .Bet],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Shin, .Shin],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Mem, .Qof, .Lamed, .Tet],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Shin, .Mem, .He],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .He],
    [.Nun, .Pe, .Shin],
    [.Bet, .Shin, .Gimel, .Gimel, .He]
  ]
theorem v3_56_pair : verseCount .Hebrew v3_56 = 66 ∧ verseTotal .Hebrew v3_56 = 5088 := ⟨rfl, rfl⟩

/-- Numbers 35:16 (Pym 36, 2355). -/
def v3_57 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.He, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Resh, .Tsadi, .Het],
    [.He, .Vav, .Alef],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.He, .Resh, .Tsadi, .Het]
  ]
theorem v3_57_pair : verseCount .Hebrew v3_57 = 36 ∧ verseTotal .Hebrew v3_57 = 2355 := ⟨rfl, rfl⟩

/-- Numbers 35:17 (Pym 43, 3087). -/
def v3_58 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Alef, .Bet, .NunFinal],
    [.Yod, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .He],
    [.He, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Resh, .Tsadi, .Het],
    [.He, .Vav, .Alef],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.He, .Resh, .Tsadi, .Het]
  ]
theorem v3_58_pair : verseCount .Hebrew v3_58 = 43 ∧ verseTotal .Hebrew v3_58 = 3087 := ⟨rfl, rfl⟩

/-- Numbers 35:18 (Pym 44, 3215). -/
def v3_59 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Ayin, .TsadiFinal],
    [.Yod, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Vav],
    [.He, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Resh, .Tsadi, .Het],
    [.He, .Vav, .Alef],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.He, .Resh, .Tsadi, .Het]
  ]
theorem v3_59_pair : verseCount .Hebrew v3_59 = 44 ∧ verseTotal .Hebrew v3_59 = 3215 := ⟨rfl, rfl⟩

/-- Numbers 35:19 (Pym 35, 1956). -/
def v3_60 : VerseOf .Hebrew := [
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Resh, .Tsadi, .Het],
    [.Bet, .Pe, .Gimel, .Ayin, .Vav],
    [.Bet, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Mem, .Yod, .Tav, .Nun, .Vav]
  ]
theorem v3_60_pair : verseCount .Hebrew v3_60 = 35 ∧ verseTotal .Hebrew v3_60 = 1956 := ⟨rfl, rfl⟩

/-- Numbers 35:20 (Pym 34, 1615). -/
def v3_61 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Shin, .Nun, .Alef, .He],
    [.Yod, .He, .Dalet, .Pe, .Nun, .Vav],
    [.Alef, .Vav],
    [.He, .Shin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Tsadi, .Dalet, .Yod, .He],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v3_61_pair : verseCount .Hebrew v3_61 = 34 ∧ verseTotal .Hebrew v3_61 = 1615 := ⟨rfl, rfl⟩

/-- Numbers 35:21 (Pym 59, 3239). -/
def v3_62 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Bet, .Alef, .Yod, .Bet, .He],
    [.He, .Kaf, .He, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.He, .Mem, .Kaf, .He],
    [.Resh, .Tsadi, .Het],
    [.He, .Vav, .Alef],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Yod, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Resh, .Tsadi, .Het],
    [.Bet, .Pe, .Gimel, .Ayin, .Vav],
    [.Bet, .Vav]
  ]
theorem v3_62_pair : verseCount .Hebrew v3_62 = 59 ∧ verseTotal .Hebrew v3_62 = 3239 := ⟨rfl, rfl⟩

/-- Numbers 35:22 (Pym 41, 1485). -/
def v3_63 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Pe, .Tav, .Ayin],
    [.Bet, .Lamed, .Alef],
    [.Alef, .Yod, .Bet, .He],
    [.He, .Dalet, .Pe, .Vav],
    [.Alef, .Vav],
    [.He, .Shin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Lamed, .Alef],
    [.Tsadi, .Dalet, .Yod, .He]
  ]
theorem v3_63_pair : verseCount .Hebrew v3_63 = 41 ∧ verseTotal .Hebrew v3_63 = 1485 := ⟨rfl, rfl⟩

/-- Numbers 35:23 (Pym 59, 3673). -/
def v3_64 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .He],
    [.Bet, .Lamed, .Alef],
    [.Resh, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Yod, .Bet],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Bet, .Qof, .Shin],
    [.Resh, .Ayin, .Tav, .Vav]
  ]
theorem v3_64_pair : verseCount .Hebrew v3_64 = 59 ∧ verseTotal .Hebrew v3_64 = 3673 := ⟨rfl, rfl⟩

/-- Numbers 35:24 (Pym 39, 1393). -/
def v3_65 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Tet, .Vav],
    [.He, .Ayin, .Dalet, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Mem, .Kaf, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v3_65_pair : verseCount .Hebrew v3_65 = 39 ∧ verseTotal .Hebrew v3_65 = 1393 := ⟨rfl, rfl⟩

/-- Numbers 35:25 (Pym 92, 6368). -/
def v3_66 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .Vav],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Tav],
    [.He, .Resh, .Tsadi, .Het],
    [.Mem, .Yod, .Dalet],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Samekh],
    [.Shin, .Mem, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .He],
    [.Ayin, .Dalet],
    [.Mem, .Vav, .Tav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v3_66_pair : verseCount .Hebrew v3_66 = 92 ∧ verseTotal .Hebrew v3_66 = 6368 := ⟨rfl, rfl⟩

/-- Numbers 35:26 (Pym 37, 2431). -/
def v3_67 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.He, .Resh, .Tsadi, .Het],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Vav, .Samekh],
    [.Shin, .Mem, .He]
  ]
theorem v3_67_pair : verseCount .Hebrew v3_67 = 37 ∧ verseTotal .Hebrew v3_67 = 2431 := ⟨rfl, rfl⟩

/-- Numbers 35:27 (Pym 53, 2539). -/
def v3_68 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav, .Vav],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet, .Vav],
    [.Vav, .Resh, .Tsadi, .Het],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Tsadi, .Het],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Dalet, .MemFinal]
  ]
theorem v3_68_pair : verseCount .Hebrew v3_68 = 53 ∧ verseTotal .Hebrew v3_68 = 2539 := ⟨rfl, rfl⟩

/-- Numbers 35:28 (Pym 61, 3609). -/
def v3_69 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet, .Vav],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Dalet],
    [.Mem, .Vav, .Tav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Yod, .Shin, .Vav, .Bet],
    [.He, .Resh, .Tsadi, .Het],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Zayin, .Tav, .Vav]
  ]
theorem v3_69_pair : verseCount .Hebrew v3_69 = 61 ∧ verseTotal .Hebrew v3_69 = 3609 := ⟨rfl, rfl⟩

/-- Numbers 35:29 (Pym 36, 2694). -/
def v3_70 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Alef, .Lamed, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Het, .Qof, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v3_70_pair : verseCount .Hebrew v3_70 = 36 ∧ verseTotal .Hebrew v3_70 = 2694 := ⟨rfl, rfl⟩

/-- Numbers 35:30 (Pym 45, 2968). -/
def v3_71 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .He],
    [.Nun, .Pe, .Shin],
    [.Lamed, .Pe, .Yod],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Yod, .Resh, .Tsadi, .Het],
    [.Alef, .Tav],
    [.He, .Resh, .Tsadi, .Het],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He],
    [.Bet, .Nun, .Pe, .Shin],
    [.Lamed, .Mem, .Vav, .Tav]
  ]
theorem v3_71_pair : verseCount .Hebrew v3_71 = 45 ∧ verseTotal .Hebrew v3_71 = 2968 := ⟨rfl, rfl⟩

/-- Numbers 35:31 (Pym 39, 4100). -/
def v3_72 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Het, .Vav],
    [.Kaf, .Pe, .Resh],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Resh, .Tsadi, .Het],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v3_72_pair : verseCount .Hebrew v3_72 = 39 ∧ verseTotal .Hebrew v3_72 = 4100 := ⟨rfl, rfl⟩

/-- Numbers 35:32 (Pym 45, 3456). -/
def v3_73 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Het, .Vav],
    [.Kaf, .Pe, .Resh],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet, .Vav],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Mem, .Vav, .Tav],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v3_73_pair : verseCount .Hebrew v3_73 = 45 ∧ verseTotal .Hebrew v3_73 = 3456 := ⟨rfl, rfl⟩

/-- Numbers 35:33 (Pym 75, 5356). -/
def v3_74 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Nun, .Yod, .Pe, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .He],
    [.Kaf, .Yod],
    [.He, .Dalet, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Het, .Nun, .Yod, .PeFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Lamed, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .KafFinal],
    [.Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Dalet, .MemFinal],
    [.Shin, .Pe, .Kaf, .Vav]
  ]
theorem v3_74_pair : verseCount .Hebrew v3_74 = 75 ∧ verseTotal .Hebrew v3_74 = 5356 := ⟨rfl, rfl⟩

/-- Numbers 35:34 (Pym 64, 5378). -/
def v3_75 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tet, .Mem, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Shin, .Kaf, .NunFinal],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Kaf, .NunFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_75_pair : verseCount .Hebrew v3_75 = 64 ∧ verseTotal .Hebrew v3_75 = 5378 := ⟨rfl, rfl⟩

/-- Numbers 36:1 (Pym 94, 7009). -/
def v3_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_76_pair : verseCount .Hebrew v3_76 = 94 ∧ verseTotal .Hebrew v3_76 = 7009 := ⟨rfl, rfl⟩

/-- Numbers 36:2 (Pym 85, 6056). -/
def v3_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.Tsadi, .Vav, .He],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Lamed, .Bet, .Nun, .Tav, .Yod, .Vav]
  ]
theorem v3_77_pair : verseCount .Hebrew v3_77 = 85 ∧ verseTotal .Hebrew v3_77 = 6056 := ⟨rfl, rfl⟩

/-- Numbers 36:3 (Pym 93, 6406). -/
def v3_78 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Mem, .Bet, .Nun, .Yod],
    [.Shin, .Bet, .Tet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Gimel, .Resh, .Ayin, .He],
    [.Nun, .Het, .Lamed, .Tav, .NunFinal],
    [.Mem, .Nun, .Het, .Lamed, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Nun, .Het, .Lamed, .Tav],
    [.He, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Mem, .Gimel, .Resh, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Nun, .Vav],
    [.Yod, .Gimel, .Resh, .Ayin]
  ]
theorem v3_78_pair : verseCount .Hebrew v3_78 = 93 ∧ verseTotal .Hebrew v3_78 = 6406 := ⟨rfl, rfl⟩

/-- Numbers 36:4 (Pym 77, 5083). -/
def v3_79 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.He, .Yod, .Bet, .Lamed],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Vav, .Samekh, .Pe, .He],
    [.Nun, .Het, .Lamed, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Nun, .Het, .Lamed, .Tav],
    [.He, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Mem, .Nun, .Het, .Lamed, .Tav],
    [.Mem, .Tet, .He],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Yod, .Gimel, .Resh, .Ayin],
    [.Nun, .Het, .Lamed, .Tav, .NunFinal]
  ]
theorem v3_79_pair : verseCount .Hebrew v3_79 = 77 ∧ verseTotal .Hebrew v3_79 = 5083 := ⟨rfl, rfl⟩

/-- Numbers 36:5 (Pym 46, 2546). -/
def v3_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .NunFinal],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v3_80_pair : verseCount .Hebrew v3_80 = 46 ∧ verseTotal .Hebrew v3_80 = 2546 := ⟨rfl, rfl⟩

/-- Numbers 36:6 (Pym 79, 4867). -/
def v3_81 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .KafFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Mem, .Tet, .He],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v3_81_pair : verseCount .Hebrew v3_81 = 79 ∧ verseTotal .Hebrew v3_81 = 4867 := ⟨rfl, rfl⟩

/-- Numbers 36:7 (Pym 59, 3433). -/
def v3_82 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Samekh, .Bet],
    [.Nun, .Het, .Lamed, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tet, .He],
    [.Alef, .Lamed],
    [.Mem, .Tet, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Bet, .Nun, .Het, .Lamed, .Tav],
    [.Mem, .Tet, .He],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Yod, .Dalet, .Bet, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_82_pair : verseCount .Hebrew v3_82 = 59 ∧ verseTotal .Hebrew v3_82 = 3433 := ⟨rfl, rfl⟩

/-- Numbers 36:8 (Pym 80, 6835). -/
def v3_83 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Tav],
    [.Yod, .Resh, .Shin, .Tav],
    [.Nun, .Het, .Lamed, .He],
    [.Mem, .Mem, .Tet, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Mem, .Tet, .He],
    [.Alef, .Bet, .Yod, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef, .Shin, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Resh, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Nun, .Het, .Lamed, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v3_83_pair : verseCount .Hebrew v3_83 = 80 ∧ verseTotal .Hebrew v3_83 = 6835 := ⟨rfl, rfl⟩

/-- Numbers 36:9 (Pym 49, 2996). -/
def v3_84 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Samekh, .Bet],
    [.Nun, .Het, .Lamed, .He],
    [.Mem, .Mem, .Tet, .He],
    [.Lamed, .Mem, .Tet, .He],
    [.Alef, .Het, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Bet, .Nun, .Het, .Lamed, .Tav, .Vav],
    [.Yod, .Dalet, .Bet, .Qof, .Vav],
    [.Mem, .Tet, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_84_pair : verseCount .Hebrew v3_84 = 49 ∧ verseTotal .Hebrew v3_84 = 2996 := ⟨rfl, rfl⟩

/-- Numbers 36:10 (Pym 30, 2510). -/
def v3_85 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Lamed, .Pe, .Het, .Dalet]
  ]
theorem v3_85_pair : verseCount .Hebrew v3_85 = 30 ∧ verseTotal .Hebrew v3_85 = 2510 := ⟨rfl, rfl⟩

/-- Numbers 36:11 (Pym 52, 2813). -/
def v3_86 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Mem, .Het, .Lamed, .He],
    [.Tav, .Resh, .Tsadi, .He],
    [.Vav, .Het, .Gimel, .Lamed, .He],
    [.Vav, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Nun, .Ayin, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Dalet, .Dalet, .Yod, .He, .NunFinal],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v3_86_pair : verseCount .Hebrew v3_86 = 52 ∧ verseTotal .Hebrew v3_86 = 2813 := ⟨rfl, rfl⟩

/-- Numbers 36:12 (Pym 51, 3993). -/
def v3_87 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Nun, .Het, .Lamed, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Alef, .Bet, .Yod, .He, .NunFinal]
  ]
theorem v3_87_pair : verseCount .Hebrew v3_87 = 51 ∧ verseTotal .Hebrew v3_87 = 3993 := ⟨rfl, rfl⟩

/-- Numbers 36:13 (Pym 61, 4001). -/
def v3_88 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Het, .Vav]
  ]
theorem v3_88_pair : verseCount .Hebrew v3_88 = 61 ∧ verseTotal .Hebrew v3_88 = 4001 := ⟨rfl, rfl⟩
