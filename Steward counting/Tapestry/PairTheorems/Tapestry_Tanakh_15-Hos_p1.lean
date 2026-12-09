/-!
# The Tapestry — Tanakh 15-Hos, part 1 of 1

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


/-- Hosea 1:1 (Pym 79, 3716). -/
def v0_0 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Alef, .Resh, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Ayin, .Zayin, .Yod, .He],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Alef, .Het, .Zayin],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 79 ∧ verseTotal .Hebrew v0_0 = 3716 := ⟨rfl, rfl⟩

/-- Hosea 1:2 (Pym 79, 4578). -/
def v0_1 : VerseOf .Hebrew := [
    [.Tav, .Het, .Lamed, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Vav, .Shin, .Ayin],
    [.Lamed, .KafFinal],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .Tav],
    [.Zayin, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Dalet, .Yod],
    [.Zayin, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Zayin, .Nun, .He],
    [.Tav, .Zayin, .Nun, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 79 ∧ verseTotal .Hebrew v0_1 = 4578 := ⟨rfl, rfl⟩

/-- Hosea 1:3 (Pym 32, 2461). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Gimel, .Mem, .Resh],
    [.Bet, .Tav],
    [.Dalet, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Bet, .NunFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 32 ∧ verseTotal .Hebrew v0_2 = 2461 := ⟨rfl, rfl⟩

/-- Hosea 1:4 (Pym 79, 5643). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Yod],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 79 ∧ verseTotal .Hebrew v0_3 = 5643 := ⟨rfl, rfl⟩

/-- Hosea 1:5 (Pym 38, 3291). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Shin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Qof, .Shin, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 38 ∧ verseTotal .Hebrew v0_4 = 3291 := ⟨rfl, rfl⟩

/-- Hosea 1:6 (Pym 69, 5415). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Alef],
    [.Resh, .Het, .Mem, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Resh, .Het, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Alef],
    [.Alef, .Shin, .Alef],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 69 ∧ verseTotal .Hebrew v0_5 = 5415 := ⟨rfl, rfl⟩

/-- Hosea 1:7 (Pym 72, 4485). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Resh, .Het, .MemFinal],
    [.Vav, .He, .Vav, .Shin, .Ayin, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Bet, .Qof, .Shin, .Tav],
    [.Vav, .Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Bet, .Pe, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 72 ∧ verseTotal .Hebrew v0_6 = 4485 := ⟨rfl, rfl⟩

/-- Hosea 1:8 (Pym 23, 2267). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Mem, .Lamed],
    [.Alef, .Tav],
    [.Lamed, .Alef],
    [.Resh, .Het, .Mem, .He],
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 23 ∧ verseTotal .Hebrew v0_7 = 2267 := ⟨rfl, rfl⟩

/-- Hosea 1:9 (Pym 40, 1906). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 40 ∧ verseTotal .Hebrew v0_8 = 1906 := ⟨rfl, rfl⟩

/-- Hosea 2:1 (Pym 79, 4171). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Het, .Vav, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Het, .Yod]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 79 ∧ verseTotal .Hebrew v0_9 = 4171 := ⟨rfl, rfl⟩

/-- Hosea 2:2 (Pym 65, 2869). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Bet, .Tsadi, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Shin, .Mem, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Resh, .Alef, .Shin],
    [.Alef, .Het, .Dalet],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 65 ∧ verseTotal .Hebrew v0_10 = 2869 := ⟨rfl, rfl⟩

/-- Hosea 2:3 (Pym 26, 1250). -/
def v0_11 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Lamed, .Alef, .Het, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Resh, .Het, .Mem, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 26 ∧ verseTotal .Hebrew v0_11 = 1250 := ⟨rfl, rfl⟩

/-- Hosea 2:4 (Pym 66, 3399). -/
def v0_12 : VerseOf .Hebrew := [
    [.Resh, .Yod, .Bet, .Vav],
    [.Bet, .Alef, .Mem, .Kaf, .MemFinal],
    [.Resh, .Yod, .Bet, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .Alef],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Tav, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Shin, .He],
    [.Vav, .Tav, .Samekh, .Resh],
    [.Zayin, .Nun, .Vav, .Nun, .Yod, .He],
    [.Mem, .Pe, .Nun, .Yod, .He],
    [.Vav, .Nun, .Alef, .Pe, .Vav, .Pe, .Yod, .He],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Shin, .Dalet, .Yod, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 66 ∧ verseTotal .Hebrew v0_12 = 3399 := ⟨rfl, rfl⟩

/-- Hosea 2:5 (Pym 61, 4298). -/
def v0_13 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Alef, .Pe, .Shin, .Yod, .Tet, .Nun, .He],
    [.Ayin, .Resh, .Mem, .He],
    [.Vav, .He, .Tsadi, .Gimel, .Tav, .Yod, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Vav, .Lamed, .Dalet, .He],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .He],
    [.Kaf, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Shin, .Tav, .He],
    [.Kaf, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Yod, .He],
    [.Vav, .He, .Mem, .Tav, .Yod, .He],
    [.Bet, .Tsadi, .Mem, .Alef]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 61 ∧ verseTotal .Hebrew v0_13 = 4298 := ⟨rfl, rfl⟩

/-- Hosea 2:6 (Pym 27, 1059). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .He],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Het, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Yod],
    [.Zayin, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .He]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 27 ∧ verseTotal .Hebrew v0_14 = 1059 := ⟨rfl, rfl⟩

/-- Hosea 2:7 (Pym 70, 4827). -/
def v0_15 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Zayin, .Nun, .Tav, .He],
    [.Alef, .Mem, .MemFinal],
    [.He, .Bet, .Yod, .Shin, .He],
    [.He, .Vav, .Resh, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed, .Kaf, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Alef, .He, .Bet, .Yod],
    [.Nun, .Tav, .Nun, .Yod],
    [.Lamed, .Het, .Mem, .Yod],
    [.Vav, .Mem, .Yod, .Mem, .Yod],
    [.Tsadi, .Mem, .Resh, .Yod],
    [.Vav, .Pe, .Shin, .Tav, .Yod],
    [.Shin, .Mem, .Nun, .Yod],
    [.Vav, .Shin, .Qof, .Vav, .Yod, .Yod]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 70 ∧ verseTotal .Hebrew v0_15 = 4827 := ⟨rfl, rfl⟩

/-- Hosea 2:8 (Pym 48, 4189). -/
def v0_16 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Bet, .Samekh, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Gimel, .Dalet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Resh, .He],
    [.Vav, .Nun, .Tav, .Yod, .Bet, .Vav, .Tav, .Yod, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 48 ∧ verseTotal .Hebrew v0_16 = 4189 := ⟨rfl, rfl⟩

/-- Hosea 2:9 (Pym 76, 5518). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Dalet, .Pe, .He],
    [.Alef, .Tav],
    [.Mem, .Alef, .He, .Bet, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Bet, .Qof, .Shin, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Shin, .Vav, .Bet, .He],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin, .Yod],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Yod],
    [.Alef, .Zayin],
    [.Mem, .Ayin, .Tav, .He]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 76 ∧ verseTotal .Hebrew v0_17 = 5518 := ⟨rfl, rfl⟩

/-- Hosea 2:10 (Pym 62, 3809). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He],
    [.He, .Dalet, .Gimel, .NunFinal],
    [.Vav, .He, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .He, .Yod, .Tsadi, .He, .Resh],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Lamed, .He],
    [.Vav, .Zayin, .He, .Bet],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Bet, .Ayin, .Lamed]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 62 ∧ verseTotal .Hebrew v0_18 = 3809 := ⟨rfl, rfl⟩

/-- Hosea 2:11 (Pym 61, 5843). -/
def v0_19 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Shin, .Vav, .Bet],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Dalet, .Gimel, .Nun, .Yod],
    [.Bet, .Ayin, .Tav, .Vav],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin, .Yod],
    [.Bet, .Mem, .Vav, .Ayin, .Dalet, .Vav],
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod],
    [.Tsadi, .Mem, .Resh, .Yod],
    [.Vav, .Pe, .Shin, .Tav, .Yod],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Vav, .Tav, .He]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 61 ∧ verseTotal .Hebrew v0_19 = 5843 := ⟨rfl, rfl⟩

/-- Hosea 2:12 (Pym 42, 2248). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Gimel, .Lamed, .He],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Alef, .He, .Bet, .Yod, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .He],
    [.Mem, .Yod, .Dalet, .Yod]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 42 ∧ verseTotal .Hebrew v0_20 = 2248 := ⟨rfl, rfl⟩

/-- Hosea 2:13 (Pym 33, 2651). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Vav, .Shin, .He],
    [.Het, .Gimel, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Vav, .Shin, .Bet, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet, .He]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 33 ∧ verseTotal .Hebrew v0_21 = 2651 := ⟨rfl, rfl⟩

/-- Hosea 2:14 (Pym 69, 6494). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Mem, .Tav, .Yod],
    [.Gimel, .Pe, .Nun, .He],
    [.Vav, .Tav, .Alef, .Nun, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .He],
    [.Alef, .Tav, .Nun, .He],
    [.He, .Mem, .He],
    [.Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Mem, .Alef, .He, .Bet, .Yod],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .MemFinal],
    [.Lamed, .Yod, .Ayin, .Resh],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 69 ∧ verseTotal .Hebrew v0_22 = 6494 := ⟨rfl, rfl⟩

/-- Hosea 2:15 (Pym 75, 5274). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Tet, .Yod, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Tav, .Ayin, .Dalet],
    [.Nun, .Zayin, .Mem, .He],
    [.Vav, .Het, .Lamed, .Yod, .Tav, .He],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Alef, .He, .Bet, .Yod, .He],
    [.Vav, .Alef, .Tav, .Yod],
    [.Shin, .Kaf, .Het, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 75 ∧ verseTotal .Hebrew v0_23 = 5274 := ⟨rfl, rfl⟩

/-- Hosea 2:16 (Pym 38, 2262). -/
def v0_24 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Pe, .Tav, .Yod, .He],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod, .He],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .He]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 38 ∧ verseTotal .Hebrew v0_24 = 2262 := ⟨rfl, rfl⟩

/-- Hosea 2:17 (Pym 71, 6494). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Kaf, .Resh, .Mem, .Yod, .He],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Qof],
    [.Ayin, .Kaf, .Vav, .Resh],
    [.Lamed, .Pe, .Tav, .Het],
    [.Tav, .Qof, .Vav, .He],
    [.Vav, .Ayin, .Nun, .Tav, .He],
    [.Shin, .Mem, .He],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .He],
    [.Vav, .Kaf, .Yod, .Vav, .MemFinal],
    [.Ayin, .Lamed, .Tav, .He],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 71 ∧ verseTotal .Hebrew v0_25 = 6494 := ⟨rfl, rfl⟩

/-- Hosea 2:18 (Pym 45, 2230). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Qof, .Resh, .Alef, .Yod],
    [.Alef, .Yod, .Shin, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Alef, .Yod],
    [.Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Ayin, .Lamed, .Yod]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 45 ∧ verseTotal .Hebrew v0_26 = 2230 := ⟨rfl, rfl⟩

/-- Hosea 2:19 (Pym 37, 2862). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Pe, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Kaf, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Shin, .Mem, .MemFinal]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 37 ∧ verseTotal .Hebrew v0_27 = 2862 := ⟨rfl, rfl⟩

/-- Hosea 2:20 (Pym 86, 6386). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .MemFinal],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Ayin, .MemFinal],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Mem, .Shin],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Qof, .Shin, .Tav],
    [.Vav, .Het, .Resh, .Bet],
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Shin, .Bet, .Vav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Shin, .Kaf, .Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 86 ∧ verseTotal .Hebrew v0_28 = 6386 := ⟨rfl, rfl⟩

/-- Hosea 2:21 (Pym 45, 3149). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Shin, .Tav, .Yod, .KafFinal],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Alef, .Resh, .Shin, .Tav, .Yod, .KafFinal],
    [.Lamed, .Yod],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Vav, .Bet, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Bet, .Het, .Samekh, .Dalet],
    [.Vav, .Bet, .Resh, .Het, .Mem, .Yod, .MemFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 45 ∧ verseTotal .Hebrew v0_29 = 3149 := ⟨rfl, rfl⟩

/-- Hosea 2:22 (Pym 26, 1998). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Shin, .Tav, .Yod, .KafFinal],
    [.Lamed, .Yod],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 26 ∧ verseTotal .Hebrew v0_30 = 1998 := ⟨rfl, rfl⟩

/-- Hosea 2:23 (Pym 47, 2150). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Ayin, .Nun, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Ayin, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 47 ∧ verseTotal .Hebrew v0_31 = 2150 := ⟨rfl, rfl⟩

/-- Hosea 2:24 (Pym 47, 4241). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Ayin, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Gimel, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Tsadi, .He, .Resh],
    [.Vav, .He, .MemFinal],
    [.Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 47 ∧ verseTotal .Hebrew v0_32 = 4241 := ⟨rfl, rfl⟩

/-- Hosea 2:25 (Pym 57, 4059). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Ayin, .Tav, .Yod, .He],
    [.Lamed, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Resh, .Het, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Alef],
    [.Resh, .Het, .Mem, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Lamed, .Alef],
    [.Ayin, .Mem, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 57 ∧ verseTotal .Hebrew v0_33 = 4059 := ⟨rfl, rfl⟩

/-- Hosea 3:1 (Pym 88, 4905). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .KafFinal],
    [.Alef, .He, .Bet],
    [.Alef, .Shin, .He],
    [.Alef, .He, .Bet, .Tav],
    [.Resh, .Ayin],
    [.Vav, .Mem, .Nun, .Alef, .Pe, .Tav],
    [.Kaf, .Alef, .He, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .MemFinal],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .He, .Bet, .Yod],
    [.Alef, .Shin, .Yod, .Shin, .Yod],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 88 ∧ verseTotal .Hebrew v0_34 = 4905 := ⟨rfl, rfl⟩

/-- Hosea 3:2 (Pym 36, 3307). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Resh, .He],
    [.Lamed, .Yod],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Het, .Mem, .Resh],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Tav, .KafFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 36 ∧ verseTotal .Hebrew v0_35 = 3307 := ⟨rfl, rfl⟩

/-- Hosea 3:3 (Pym 49, 2869). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Tav, .Shin, .Bet, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .Yod],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 49 ∧ verseTotal .Hebrew v0_36 = 2869 := ⟨rfl, rfl⟩

/-- Hosea 3:4 (Pym 63, 3203). -/
def v0_37 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Zayin, .Bet, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Bet, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Tav, .Resh, .Pe, .Yod, .MemFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 63 ∧ verseTotal .Hebrew v0_37 = 3203 := ⟨rfl, rfl⟩

/-- Hosea 3:5 (Pym 71, 3560). -/
def v0_38 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Pe, .Het, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Tet, .Vav, .Bet, .Vav],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 71 ∧ verseTotal .Hebrew v0_38 = 3560 := ⟨rfl, rfl⟩

/-- Hosea 4:1 (Pym 71, 3874). -/
def v0_39 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Resh, .Yod, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Mem, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Dalet, .Ayin, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 71 ∧ verseTotal .Hebrew v0_39 = 3874 := ⟨rfl, rfl⟩

/-- Hosea 4:2 (Pym 37, 1573). -/
def v0_40 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Vav, .Kaf, .Het, .Shin],
    [.Vav, .Resh, .Tsadi, .Het],
    [.Vav, .Gimel, .Nun, .Bet],
    [.Vav, .Nun, .Alef, .PeFinal],
    [.Pe, .Resh, .Tsadi, .Vav],
    [.Vav, .Dalet, .Mem, .Yod, .MemFinal],
    [.Bet, .Dalet, .Mem, .Yod, .MemFinal],
    [.Nun, .Gimel, .Ayin, .Vav]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 37 ∧ verseTotal .Hebrew v0_40 = 1573 := ⟨rfl, rfl⟩

/-- Hosea 4:3 (Pym 57, 2952). -/
def v0_41 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Tav, .Alef, .Bet, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Mem, .Lamed, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .He],
    [.Bet, .Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Bet, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Dalet, .Gimel, .Yod],
    [.He, .Yod, .MemFinal],
    [.Yod, .Alef, .Samekh, .Pe, .Vav]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 57 ∧ verseTotal .Hebrew v0_41 = 2952 := ⟨rfl, rfl⟩

/-- Hosea 4:4 (Pym 33, 1460). -/
def v0_42 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Vav, .Kaf, .Het],
    [.Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Kaf, .Mem, .Resh, .Yod, .Bet, .Yod],
    [.Kaf, .He, .NunFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 33 ∧ verseTotal .Hebrew v0_42 = 1460 := ⟨rfl, rfl⟩

/-- Hosea 4:5 (Pym 35, 2015). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Shin, .Lamed, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Kaf, .Shin, .Lamed],
    [.Gimel, .MemFinal],
    [.Nun, .Bet, .Yod, .Alef],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Dalet, .Mem, .Yod, .Tav, .Yod],
    [.Alef, .Mem, .KafFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 35 ∧ verseTotal .Hebrew v0_43 = 2015 := ⟨rfl, rfl⟩

/-- Hosea 4:6 (Pym 68, 4802). -/
def v0_44 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Mem, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Bet, .Lamed, .Yod],
    [.He, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Dalet, .Ayin, .Tav],
    [.Mem, .Alef, .Samekh, .Tav],
    [.Vav, .Alef, .Mem, .Alef, .Samekh, .Alef, .KafFinal],
    [.Mem, .Kaf, .He, .NunFinal],
    [.Lamed, .Yod],
    [.Vav, .Tav, .Shin, .Kaf, .Het],
    [.Tav, .Vav, .Resh, .Tav],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Kaf, .Het],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 68 ∧ verseTotal .Hebrew v0_44 = 4802 := ⟨rfl, rfl⟩

/-- Hosea 4:7 (Pym 26, 907). -/
def v0_45 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Bet, .MemFinal],
    [.Kaf, .NunFinal],
    [.Het, .Tet, .Alef, .Vav],
    [.Lamed, .Yod],
    [.Kaf, .Bet, .Vav, .Dalet, .MemFinal],
    [.Bet, .Qof, .Lamed, .Vav, .NunFinal],
    [.Alef, .Mem, .Yod, .Resh]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 26 ∧ verseTotal .Hebrew v0_45 = 907 := ⟨rfl, rfl⟩

/-- Hosea 4:8 (Pym 27, 1561). -/
def v0_46 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 27 ∧ verseTotal .Hebrew v0_46 = 1561 := ⟨rfl, rfl⟩

/-- Hosea 4:9 (Pym 39, 1748). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Ayin, .MemFinal],
    [.Kaf, .Kaf, .He, .NunFinal],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .Vav],
    [.Alef, .Shin, .Yod, .Bet],
    [.Lamed, .Vav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 39 ∧ verseTotal .Hebrew v0_47 = 1748 := ⟨rfl, rfl⟩

/-- Hosea 4:10 (Pym 41, 2091). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.He, .Zayin, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Pe, .Resh, .Tsadi, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Lamed, .Shin, .Mem, .Resh]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 41 ∧ verseTotal .Hebrew v0_48 = 2091 := ⟨rfl, rfl⟩

/-- Hosea 4:11 (Pym 19, 1611). -/
def v0_49 : VerseOf .Hebrew := [
    [.Zayin, .Nun, .Vav, .Tav],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Yod, .Qof, .Het],
    [.Lamed, .Bet]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 19 ∧ verseTotal .Hebrew v0_49 = 1611 := ⟨rfl, rfl⟩

/-- Hosea 4:12 (Pym 52, 2779). -/
def v0_50 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Yod],
    [.Bet, .Ayin, .Tsadi, .Vav],
    [.Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Mem, .Qof, .Lamed, .Vav],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.Zayin, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Tav, .Ayin, .He],
    [.Vav, .Yod, .Zayin, .Nun, .Vav],
    [.Mem, .Tav, .Het, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 52 ∧ verseTotal .Hebrew v0_50 = 2779 := ⟨rfl, rfl⟩

/-- Hosea 4:13 (Pym 85, 5361). -/
def v0_51 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Yod, .Zayin, .Bet, .Het, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Yod, .Qof, .Tet, .Resh, .Vav],
    [.Tav, .Het, .Tav],
    [.Alef, .Lamed, .Vav, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .He],
    [.Vav, .Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Tsadi, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Tav, .Zayin, .Nun, .Yod, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Nun, .Alef, .Pe, .Nun, .He]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 85 ∧ verseTotal .Hebrew v0_51 = 5361 := ⟨rfl, rfl⟩

/-- Hosea 4:14 (Pym 85, 4837). -/
def v0_52 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Pe, .Qof, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Zayin, .Nun, .Yod, .Nun, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Nun, .Alef, .Pe, .Nun, .He],
    [.Kaf, .Yod],
    [.He, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Zayin, .Nun, .Vav, .Tav],
    [.Yod, .Pe, .Resh, .Dalet, .Vav],
    [.Vav, .Ayin, .MemFinal],
    [.He, .Qof, .Dalet, .Shin, .Vav, .Tav],
    [.Yod, .Zayin, .Bet, .Het, .Vav],
    [.Vav, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Yod, .Lamed, .Bet, .Tet]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 85 ∧ verseTotal .Hebrew v0_52 = 4837 := ⟨rfl, rfl⟩

/-- Hosea 4:15 (Pym 63, 3850). -/
def v0_53 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Zayin, .Nun, .He],
    [.Alef, .Tav, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Alef, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Bet, .Alef, .Vav],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Bet, .Ayin, .Vav],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 63 ∧ verseTotal .Hebrew v0_53 = 3850 := ⟨rfl, rfl⟩

/-- Hosea 4:16 (Pym 38, 3216). -/
def v0_54 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Pe, .Resh, .He],
    [.Samekh, .Resh, .Resh, .He],
    [.Samekh, .Resh, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Tav, .He],
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Bet, .Shin],
    [.Bet, .Mem, .Resh, .Het, .Bet]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 38 ∧ verseTotal .Hebrew v0_54 = 3216 := ⟨rfl, rfl⟩

/-- Hosea 4:17 (Pym 19, 858). -/
def v0_55 : VerseOf .Hebrew := [
    [.Het, .Bet, .Vav, .Resh],
    [.Ayin, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Nun, .Het],
    [.Lamed, .Vav]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 19 ∧ verseTotal .Hebrew v0_55 = 858 := ⟨rfl, rfl⟩

/-- Hosea 4:18 (Pym 30, 819). -/
def v0_56 : VerseOf .Hebrew := [
    [.Samekh, .Resh],
    [.Samekh, .Bet, .Alef, .MemFinal],
    [.He, .Zayin, .Nun, .He],
    [.He, .Zayin, .Nun, .Vav],
    [.Alef, .He, .Bet, .Vav],
    [.He, .Bet, .Vav],
    [.Qof, .Lamed, .Vav, .NunFinal],
    [.Mem, .Gimel, .Nun, .Yod, .He]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 30 ∧ verseTotal .Hebrew v0_56 = 819 := ⟨rfl, rfl⟩

/-- Hosea 4:19 (Pym 28, 2110). -/
def v0_57 : VerseOf .Hebrew := [
    [.Tsadi, .Resh, .Resh],
    [.Resh, .Vav, .Het],
    [.Alef, .Vav, .Tav, .He],
    [.Bet, .Kaf, .Nun, .Pe, .Yod, .He],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 28 ∧ verseTotal .Hebrew v0_57 = 2110 := ⟨rfl, rfl⟩

/-- Hosea 5:1 (Pym 81, 6515). -/
def v0_58 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Zayin, .Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Kaf, .Yod],
    [.Pe, .Het],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Resh, .Shin, .Tav],
    [.Pe, .Resh, .Vav, .Shin, .He],
    [.Ayin, .Lamed],
    [.Tav, .Bet, .Vav, .Resh]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 81 ∧ verseTotal .Hebrew v0_58 = 6515 := ⟨rfl, rfl⟩

/-- Hosea 5:2 (Pym 27, 1411). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet, .He],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.He, .Ayin, .Mem, .Yod, .Qof, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Lamed, .Kaf, .Lamed, .MemFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 27 ∧ verseTotal .Hebrew v0_59 = 1411 := ⟨rfl, rfl⟩

/-- Hosea 5:3 (Pym 53, 3635). -/
def v0_60 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Het, .Dalet],
    [.Mem, .Mem, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.He, .Zayin, .Nun, .Yod, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Nun, .Tet, .Mem, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 53 ∧ verseTotal .Hebrew v0_60 = 3635 := ⟨rfl, rfl⟩

/-- Hosea 5:4 (Pym 54, 2487). -/
def v0_61 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Tav, .Nun, .Vav],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.Zayin, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 54 ∧ verseTotal .Hebrew v0_61 = 2487 := ⟨rfl, rfl⟩

/-- Hosea 5:5 (Pym 53, 2871). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .He],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Bet, .Ayin, .Vav, .Nun, .MemFinal],
    [.Kaf, .Shin, .Lamed],
    [.Gimel, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Mem, .MemFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 53 ∧ verseTotal .Hebrew v0_62 = 2871 := ⟨rfl, rfl⟩

/-- Hosea 5:6 (Pym 39, 1855). -/
def v0_63 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Alef, .Nun, .MemFinal],
    [.Vav, .Bet, .Bet, .Qof, .Resh, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Het, .Lamed, .TsadiFinal],
    [.Mem, .He, .MemFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 39 ∧ verseTotal .Hebrew v0_63 = 1855 := ⟨rfl, rfl⟩

/-- Hosea 5:7 (Pym 42, 1964). -/
def v0_64 : VerseOf .Hebrew := [
    [.Bet, .Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Ayin, .Tav, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Het, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Yod, .He, .MemFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 42 ∧ verseTotal .Hebrew v0_64 = 1964 := ⟨rfl, rfl⟩

/-- Hosea 5:8 (Pym 44, 3045). -/
def v0_65 : VerseOf .Hebrew := [
    [.Tav, .Qof, .Ayin, .Vav],
    [.Shin, .Vav, .Pe, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Het, .Tsadi, .Tsadi, .Resh, .He],
    [.Bet, .Resh, .Mem, .He],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 44 ∧ verseTotal .Hebrew v0_65 = 3045 := ⟨rfl, rfl⟩

/-- Hosea 5:9 (Pym 43, 3128). -/
def v0_66 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tav, .Vav, .Kaf, .Het, .He],
    [.Bet, .Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Dalet, .Ayin, .Tav, .Yod],
    [.Nun, .Alef, .Mem, .Nun, .He]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 43 ∧ verseTotal .Hebrew v0_66 = 3128 := ⟨rfl, rfl⟩

/-- Hosea 5:10 (Pym 40, 2099). -/
def v0_67 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Mem, .Samekh, .Yod, .Gimel, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Pe, .Vav, .KafFinal],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 40 ∧ verseTotal .Hebrew v0_67 = 2099 := ⟨rfl, rfl⟩

/-- Hosea 5:11 (Pym 33, 2074). -/
def v0_68 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Vav, .Qof],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Resh, .Tsadi, .Vav, .TsadiFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef, .Yod, .Lamed],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Tsadi, .Vav]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 33 ∧ verseTotal .Hebrew v0_68 = 2074 := ⟨rfl, rfl⟩

/-- Hosea 5:12 (Pym 27, 1618). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Kaf, .Ayin, .Shin],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Resh, .Qof, .Bet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 27 ∧ verseTotal .Hebrew v0_69 = 1618 := ⟨rfl, rfl⟩

/-- Hosea 5:13 (Pym 86, 4244). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Resh, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Bet],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Resh, .Pe, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .He, .He],
    [.Mem, .Kaf, .MemFinal],
    [.Mem, .Zayin, .Vav, .Resh]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 86 ∧ verseTotal .Hebrew v0_70 = 4244 := ⟨rfl, rfl⟩

/-- Hosea 5:14 (Pym 56, 2646). -/
def v0_71 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Shin, .Het, .Lamed],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Kaf, .Pe, .Yod, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tet, .Resh, .PeFinal],
    [.Vav, .Alef, .Lamed, .KafFinal],
    [.Alef, .Shin, .Alef],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 56 ∧ verseTotal .Hebrew v0_71 = 2646 := ⟨rfl, rfl⟩

/-- Hosea 5:15 (Pym 46, 3073). -/
def v0_72 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Bet, .He],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Shin, .Mem, .Vav],
    [.Vav, .Bet, .Qof, .Shin, .Vav],
    [.Pe, .Nun, .Yod],
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Shin, .Het, .Resh, .Nun, .Nun, .Yod]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 46 ∧ verseTotal .Hebrew v0_72 = 3073 := ⟨rfl, rfl⟩

/-- Hosea 6:1 (Pym 39, 1578). -/
def v0_73 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Shin, .Vav, .Bet, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Tet, .Resh, .PeFinal],
    [.Vav, .Yod, .Resh, .Pe, .Alef, .Nun, .Vav],
    [.Yod, .KafFinal],
    [.Vav, .Yod, .Het, .Bet, .Shin, .Nun, .Vav]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 39 ∧ verseTotal .Hebrew v0_73 = 1578 := ⟨rfl, rfl⟩

/-- Hosea 6:2 (Pym 35, 1398). -/
def v0_74 : VerseOf .Hebrew := [
    [.Yod, .Het, .Yod, .Nun, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Yod, .Qof, .Mem, .Nun, .Vav],
    [.Vav, .Nun, .Het, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 35 ∧ verseTotal .Hebrew v0_74 = 1398 := ⟨rfl, rfl⟩

/-- Hosea 6:3 (Pym 58, 3684). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Dalet, .Ayin, .He],
    [.Nun, .Resh, .Dalet, .Pe, .He],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Shin, .Het, .Resh],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Mem, .Vav, .Tsadi, .Alef, .Vav],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Kaf, .Gimel, .Shin, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Mem, .Lamed, .Qof, .Vav, .Shin],
    [.Yod, .Vav, .Resh, .He],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 58 ∧ verseTotal .Hebrew v0_75 = 3684 := ⟨rfl, rfl⟩

/-- Hosea 6:4 (Pym 51, 2463). -/
def v0_76 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Het, .Samekh, .Dalet, .Kaf, .MemFinal],
    [.Kaf, .Ayin, .Nun, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Vav, .Kaf, .Tet, .Lamed],
    [.Mem, .Shin, .Kaf, .Yod, .MemFinal],
    [.He, .Lamed, .KafFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 51 ∧ verseTotal .Hebrew v0_76 = 2463 := ⟨rfl, rfl⟩

/-- Hosea 6:5 (Pym 42, 2569). -/
def v0_77 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Het, .Tsadi, .Bet, .Tav, .Yod],
    [.Bet, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Resh, .Gimel, .Tav, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Alef, .Vav, .Resh],
    [.Yod, .Tsadi, .Alef]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 42 ∧ verseTotal .Hebrew v0_77 = 2569 := ⟨rfl, rfl⟩

/-- Hosea 6:6 (Pym 30, 1856). -/
def v0_78 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Bet, .Het],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 30 ∧ verseTotal .Hebrew v0_78 = 1856 := ⟨rfl, rfl⟩

/-- Hosea 6:7 (Pym 24, 1378). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Kaf, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Shin, .MemFinal],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .Yod]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 24 ∧ verseTotal .Hebrew v0_79 = 1378 := ⟨rfl, rfl⟩

/-- Hosea 6:8 (Pym 22, 1325). -/
def v0_80 : VerseOf .Hebrew := [
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Qof, .Resh, .Yod, .Tav],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Ayin, .Qof, .Bet, .He],
    [.Mem, .Dalet, .MemFinal]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 22 ∧ verseTotal .Hebrew v0_80 = 1325 := ⟨rfl, rfl⟩

/-- Hosea 6:9 (Pym 42, 2138). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Het, .Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod, .MemFinal],
    [.Het, .Bet, .Resh],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .Resh, .Tsadi, .Het, .Vav],
    [.Shin, .Kaf, .Mem, .He],
    [.Kaf, .Yod],
    [.Zayin, .Mem, .He],
    [.Ayin, .Shin, .Vav]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 42 ∧ verseTotal .Hebrew v0_81 = 2138 := ⟨rfl, rfl⟩

/-- Hosea 6:10 (Pym 42, 4176). -/
def v0_82 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Shin, .Ayin, .Resh, .Yod, .Resh, .Yod, .He],
    [.Shin, .MemFinal],
    [.Zayin, .Nun, .Vav, .Tav],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Nun, .Tet, .Mem, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 42 ∧ verseTotal .Hebrew v0_82 = 4176 := ⟨rfl, rfl⟩

/-- Hosea 6:11 (Pym 27, 2371). -/
def v0_83 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Lamed, .KafFinal],
    [.Bet, .Shin, .Vav, .Bet, .Yod],
    [.Shin, .Bet, .Vav, .Tav],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 27 ∧ verseTotal .Hebrew v0_83 = 2371 := ⟨rfl, rfl⟩

/-- Hosea 7:1 (Pym 62, 4119). -/
def v0_84 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Pe, .Alef, .Yod],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Gimel, .Lamed, .He],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Pe, .Ayin, .Lamed, .Vav],
    [.Shin, .Qof, .Resh],
    [.Vav, .Gimel, .Nun, .Bet],
    [.Yod, .Bet, .Vav, .Alef],
    [.Pe, .Shin, .Tet],
    [.Gimel, .Dalet, .Vav, .Dalet],
    [.Bet, .Het, .Vav, .TsadiFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 62 ∧ verseTotal .Hebrew v0_84 = 4119 := ⟨rfl, rfl⟩

/-- Hosea 7:2 (Pym 48, 2824). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Lamed],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Lamed, .Bet, .Bet, .MemFinal],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Ayin, .Tav, .He],
    [.Samekh, .Bet, .Bet, .Vav, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Gimel, .Dalet],
    [.Pe, .Nun, .Yod],
    [.He, .Yod, .Vav]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 48 ∧ verseTotal .Hebrew v0_85 = 2824 := ⟨rfl, rfl⟩

/-- Hosea 7:3 (Pym 25, 2107). -/
def v0_86 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Ayin, .Tav, .MemFinal],
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Kaf, .Het, .Shin, .Yod, .He, .MemFinal],
    [.Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 25 ∧ verseTotal .Hebrew v0_86 = 2107 := ⟨rfl, rfl⟩

/-- Hosea 7:4 (Pym 47, 3660). -/
def v0_87 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .MemFinal],
    [.Mem, .Nun, .Alef, .Pe, .Yod, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Tav, .Nun, .Vav, .Resh],
    [.Bet, .Ayin, .Resh, .He],
    [.Mem, .Alef, .Pe, .He],
    [.Yod, .Shin, .Bet, .Vav, .Tav],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Mem, .Lamed, .Vav, .Shin],
    [.Bet, .Tsadi, .Qof],
    [.Ayin, .Dalet],
    [.Het, .Mem, .Tsadi, .Tav, .Vav]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 47 ∧ verseTotal .Hebrew v0_87 = 3660 := ⟨rfl, rfl⟩

/-- Hosea 7:5 (Pym 36, 2400). -/
def v0_88 : VerseOf .Hebrew := [
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Nun, .Vav],
    [.He, .Het, .Lamed, .Vav],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Het, .Mem, .Tav],
    [.Mem, .Yod, .Yod, .NunFinal],
    [.Mem, .Shin, .KafFinal],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Tsadi, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 36 ∧ verseTotal .Hebrew v0_88 = 2400 := ⟨rfl, rfl⟩

/-- Hosea 7:6 (Pym 49, 2896). -/
def v0_89 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Resh, .Bet, .Vav],
    [.Kaf, .Tav, .Nun, .Vav, .Resh],
    [.Lamed, .Bet, .MemFinal],
    [.Bet, .Alef, .Resh, .Bet, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Yod, .Shin, .NunFinal],
    [.Alef, .Pe, .He, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.He, .Vav, .Alef],
    [.Bet, .Ayin, .Resh],
    [.Kaf, .Alef, .Shin],
    [.Lamed, .He, .Bet, .He]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 49 ∧ verseTotal .Hebrew v0_89 = 2896 := ⟨rfl, rfl⟩

/-- Hosea 7:7 (Pym 49, 2549). -/
def v0_90 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Het, .Mem, .Vav],
    [.Kaf, .Tav, .Nun, .Vav, .Resh],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .Pe, .Tet, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Bet, .He, .MemFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 49 ∧ verseTotal .Hebrew v0_90 = 2549 := ⟨rfl, rfl⟩

/-- Hosea 7:8 (Pym 38, 1570). -/
def v0_91 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Tav, .Bet, .Vav, .Lamed, .Lamed],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .He],
    [.Ayin, .Gimel, .He],
    [.Bet, .Lamed, .Yod],
    [.He, .Pe, .Vav, .Kaf, .He]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 38 ∧ verseTotal .Hebrew v0_91 = 1570 := ⟨rfl, rfl⟩

/-- Hosea 7:9 (Pym 41, 1294). -/
def v0_92 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Het, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Gimel, .MemFinal],
    [.Shin, .Yod, .Bet, .He],
    [.Zayin, .Resh, .Qof, .He],
    [.Bet, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 41 ∧ verseTotal .Hebrew v0_92 = 1294 := ⟨rfl, rfl⟩

/-- Hosea 7:10 (Pym 50, 2283). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .He],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Qof, .Shin, .He, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 50 ∧ verseTotal .Hebrew v0_93 = 2283 := ⟨rfl, rfl⟩

/-- Hosea 7:11 (Pym 40, 2292). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod, .Vav, .Nun, .He],
    [.Pe, .Vav, .Tav, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Alef, .Shin, .Vav, .Resh],
    [.He, .Lamed, .Kaf, .Vav]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 40 ∧ verseTotal .Hebrew v0_94 = 2292 := ⟨rfl, rfl⟩

/-- Hosea 7:12 (Pym 51, 4356). -/
def v0_95 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Pe, .Resh, .Vav, .Shin],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Shin, .Tav, .Yod],
    [.Kaf, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Vav, .Resh, .Yod, .Dalet, .MemFinal],
    [.Alef, .Yod, .Samekh, .Resh, .MemFinal],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Lamed, .Ayin, .Dalet, .Tav, .MemFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 51 ∧ verseTotal .Hebrew v0_95 = 4356 := ⟨rfl, rfl⟩

/-- Hosea 7:13 (Pym 54, 1872). -/
def v0_96 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Dalet, .Dalet, .Vav],
    [.Mem, .Mem, .Nun, .Yod],
    [.Shin, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Pe, .Shin, .Ayin, .Vav],
    [.Bet, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Pe, .Dalet, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Kaf, .Zayin, .Bet, .Yod, .MemFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 54 ∧ verseTotal .Hebrew v0_96 = 1872 := ⟨rfl, rfl⟩

/-- Hosea 7:14 (Pym 56, 3567). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Lamed, .Bet, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Yod, .Tav, .Gimel, .Vav, .Resh, .Resh, .Vav],
    [.Yod, .Samekh, .Vav, .Resh, .Vav],
    [.Bet, .Yod]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 56 ∧ verseTotal .Hebrew v0_97 = 3567 := ⟨rfl, rfl⟩

/-- Hosea 7:15 (Pym 31, 2638). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Yod, .Samekh, .Resh, .Tav, .Yod],
    [.Het, .Zayin, .Qof, .Tav, .Yod],
    [.Zayin, .Resh, .Vav, .Ayin, .Tav, .MemFinal],
    [.Vav, .Alef, .Lamed, .Yod],
    [.Yod, .Het, .Shin, .Bet, .Vav],
    [.Resh, .Ayin]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 31 ∧ verseTotal .Hebrew v0_98 = 2638 := ⟨rfl, rfl⟩

/-- Hosea 7:16 (Pym 57, 3856). -/
def v0_99 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Lamed],
    [.He, .Yod, .Vav],
    [.Kaf, .Qof, .Shin, .Tav],
    [.Resh, .Mem, .Yod, .He],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Shin, .Resh, .Yod, .He, .MemFinal],
    [.Mem, .Zayin, .Ayin, .MemFinal],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Zayin, .Vav],
    [.Lamed, .Ayin, .Gimel, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 57 ∧ verseTotal .Hebrew v0_99 = 3856 := ⟨rfl, rfl⟩

/-- Hosea 8:1 (Pym 45, 4375). -/
def v0_100 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Het, .Kaf, .KafFinal],
    [.Shin, .Pe, .Resh],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Pe, .Shin, .Ayin, .Vav]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 45 ∧ verseTotal .Hebrew v0_100 = 4375 := ⟨rfl, rfl⟩

/-- Hosea 8:2 (Pym 22, 980). -/
def v0_101 : VerseOf .Hebrew := [
    [.Lamed, .Yod],
    [.Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 22 ∧ verseTotal .Hebrew v0_101 = 980 := ⟨rfl, rfl⟩

/-- Hosea 8:3 (Pym 20, 942). -/
def v0_102 : VerseOf .Hebrew := [
    [.Zayin, .Nun, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Alef, .Vav, .Yod, .Bet],
    [.Yod, .Resh, .Dalet, .Pe, .Vav]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 20 ∧ verseTotal .Hebrew v0_102 = 942 := ⟨rfl, rfl⟩

/-- Hosea 8:4 (Pym 56, 3128). -/
def v0_103 : VerseOf .Hebrew := [
    [.He, .MemFinal],
    [.He, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Mem, .Nun, .Yod],
    [.He, .Shin, .Yod, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Samekh, .Pe, .MemFinal],
    [.Vav, .Zayin, .He, .Bet, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Kaf, .Resh, .Tav]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 56 ∧ verseTotal .Hebrew v0_103 = 3128 := ⟨rfl, rfl⟩

/-- Hosea 8:5 (Pym 36, 1967). -/
def v0_104 : VerseOf .Hebrew := [
    [.Zayin, .Nun, .Het],
    [.Ayin, .Gimel, .Lamed, .KafFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Het, .Resh, .He],
    [.Alef, .Pe, .Yod],
    [.Bet, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Nun, .Qof, .Yod, .NunFinal]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 36 ∧ verseTotal .Hebrew v0_104 = 1967 := ⟨rfl, rfl⟩

/-- Hosea 8:6 (Pym 49, 2766). -/
def v0_105 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Het, .Resh, .Shin],
    [.Ayin, .Shin, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Shin, .Bet, .Bet, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Gimel, .Lamed],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 49 ∧ verseTotal .Hebrew v0_105 = 2766 := ⟨rfl, rfl⟩

/-- Hosea 8:7 (Pym 60, 3267). -/
def v0_106 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.Yod, .Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Samekh, .Vav, .Pe, .Tav, .He],
    [.Yod, .Qof, .Tsadi, .Resh, .Vav],
    [.Qof, .Mem, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Tsadi, .Mem, .Het],
    [.Bet, .Lamed, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Qof, .Mem, .Het],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Yod, .Bet, .Lamed, .Ayin, .He, .Vav]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 60 ∧ verseTotal .Hebrew v0_106 = 3267 := ⟨rfl, rfl⟩

/-- Hosea 8:8 (Pym 32, 1577). -/
def v0_107 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Lamed, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Tav, .He],
    [.He, .Yod, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Lamed, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Vav]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 32 ∧ verseTotal .Hebrew v0_107 = 1577 := ⟨rfl, rfl⟩

/-- Hosea 8:9 (Pym 35, 1876). -/
def v0_108 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Mem, .He],
    [.Ayin, .Lamed, .Vav],
    [.Alef, .Shin, .Vav, .Resh],
    [.Pe, .Resh, .Alef],
    [.Bet, .Vav, .Dalet, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Tav, .Nun, .Vav],
    [.Alef, .He, .Bet, .Yod, .MemFinal]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 35 ∧ verseTotal .Hebrew v0_108 = 1876 := ⟨rfl, rfl⟩

/-- Hosea 8:10 (Pym 40, 2508). -/
def v0_109 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Tav, .Nun, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Tav, .He],
    [.Alef, .Qof, .Bet, .Tsadi, .MemFinal],
    [.Vav, .Yod, .Het, .Lamed, .Vav],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Mem, .Shin, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 40 ∧ verseTotal .Hebrew v0_109 = 2508 := ⟨rfl, rfl⟩

/-- Hosea 8:11 (Pym 35, 1646). -/
def v0_110 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Resh, .Bet, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Tav],
    [.Lamed, .Het, .Tet, .Alef],
    [.He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Lamed, .Het, .Tet, .Alef]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 35 ∧ verseTotal .Hebrew v0_110 = 1646 := ⟨rfl, rfl⟩

/-- Hosea 8:12 (Pym 25, 2328). -/
def v0_111 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Tav, .Vav, .Bet],
    [.Lamed, .Vav],
    [.Resh, .Bet, .Vav],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Kaf, .Mem, .Vav],
    [.Zayin, .Resh],
    [.Nun, .Het, .Shin, .Bet, .Vav]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 25 ∧ verseTotal .Hebrew v0_111 = 2328 := ⟨rfl, rfl⟩

/-- Hosea 8:13 (Pym 67, 3342). -/
def v0_112 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het, .Yod],
    [.He, .Bet, .He, .Bet, .Yod],
    [.Yod, .Zayin, .Bet, .Het, .Vav],
    [.Bet, .Shin, .Resh],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Resh, .Tsadi, .MemFinal],
    [.Ayin, .Tav, .He],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Het, .Tet, .Alef, .Vav, .Tav, .MemFinal],
    [.He, .Mem, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet, .Vav]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 67 ∧ verseTotal .Hebrew v0_112 = 3342 := ⟨rfl, rfl⟩

/-- Hosea 8:14 (Pym 70, 5583). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Shin, .He, .Vav],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.He, .Yod, .Kaf, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.He, .Resh, .Bet, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Ayin, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Tav, .Yod, .He]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 70 ∧ verseTotal .Hebrew v0_113 = 5583 := ⟨rfl, rfl⟩

/-- Hosea 9:1 (Pym 55, 4052). -/
def v0_114 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Gimel, .Yod, .Lamed],
    [.Kaf, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Zayin, .Nun, .Yod, .Tav],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .He, .Bet, .Tav],
    [.Alef, .Tav, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Resh, .Nun, .Vav, .Tav],
    [.Dalet, .Gimel, .NunFinal]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 55 ∧ verseTotal .Hebrew v0_114 = 4052 := ⟨rfl, rfl⟩

/-- Hosea 9:2 (Pym 25, 1989). -/
def v0_115 : VerseOf .Hebrew := [
    [.Gimel, .Resh, .NunFinal],
    [.Vav, .Yod, .Qof, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Yod, .Kaf, .Het, .Shin],
    [.Bet, .He]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 25 ∧ verseTotal .Hebrew v0_115 = 1989 := ⟨rfl, rfl⟩

/-- Hosea 9:3 (Pym 41, 2319). -/
def v0_116 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Bet],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Shin, .Vav, .Resh],
    [.Tet, .Mem, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 41 ∧ verseTotal .Hebrew v0_116 = 2319 := ⟨rfl, rfl⟩

/-- Hosea 9:4 (Pym 78, 2285). -/
def v0_117 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Kaf, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Resh, .Bet, .Vav],
    [.Lamed, .Vav],
    [.Zayin, .Bet, .Het, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed, .Het, .MemFinal],
    [.Alef, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed, .Yod, .Vav],
    [.Yod, .Tet, .Mem, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Het, .Mem, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 78 ∧ verseTotal .Hebrew v0_117 = 2285 := ⟨rfl, rfl⟩

/-- Hosea 9:5 (Pym 25, 1156). -/
def v0_118 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Lamed, .Yod, .Vav, .MemFinal],
    [.Het, .Gimel],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 25 ∧ verseTotal .Hebrew v0_118 = 1156 := ⟨rfl, rfl⟩

/-- Hosea 9:6 (Pym 57, 3812). -/
def v0_119 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.He, .Lamed, .Kaf, .Vav],
    [.Mem, .Shin, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Tav, .Qof, .Bet, .Tsadi, .MemFinal],
    [.Mem, .PeFinal],
    [.Tav, .Qof, .Bet, .Resh, .MemFinal],
    [.Mem, .Het, .Mem, .Dalet],
    [.Lamed, .Kaf, .Samekh, .Pe, .MemFinal],
    [.Qof, .Mem, .Vav, .Shin],
    [.Yod, .Yod, .Resh, .Shin, .MemFinal],
    [.Het, .Vav, .Het],
    [.Bet, .Alef, .He, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 57 ∧ verseTotal .Hebrew v0_119 = 3812 := ⟨rfl, rfl⟩

/-- Hosea 9:7 (Pym 67, 3451). -/
def v0_120 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Vav],
    [.Yod, .Mem, .Yod],
    [.He, .Pe, .Qof, .Dalet, .He],
    [.Bet, .Alef, .Vav],
    [.Yod, .Mem, .Yod],
    [.He, .Shin, .Lamed, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Vav, .Yod, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Mem, .Shin, .Gimel, .Ayin],
    [.Alef, .Yod, .Shin],
    [.He, .Resh, .Vav, .Het],
    [.Ayin, .Lamed],
    [.Resh, .Bet],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Vav, .Resh, .Bet, .He],
    [.Mem, .Shin, .Tet, .Mem, .He]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 67 ∧ verseTotal .Hebrew v0_120 = 3451 := ⟨rfl, rfl⟩

/-- Hosea 9:8 (Pym 47, 2479). -/
def v0_121 : VerseOf .Hebrew := [
    [.Tsadi, .Pe, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Nun, .Bet, .Yod, .Alef],
    [.Pe, .Het],
    [.Yod, .Qof, .Vav, .Shin],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Mem, .Shin, .Tet, .Mem, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 47 ∧ verseTotal .Hebrew v0_121 = 2479 := ⟨rfl, rfl⟩

/-- Hosea 9:9 (Pym 39, 2183). -/
def v0_122 : VerseOf .Hebrew := [
    [.He, .Ayin, .Mem, .Yod, .Qof, .Vav],
    [.Shin, .Het, .Tav, .Vav],
    [.Kaf, .Yod, .Mem, .Yod],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Yod, .Zayin, .Kaf, .Vav, .Resh],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Yod, .Pe, .Qof, .Vav, .Dalet],
    [.Het, .Tet, .Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 39 ∧ verseTotal .Hebrew v0_122 = 2183 := ⟨rfl, rfl⟩

/-- Hosea 9:10 (Pym 90, 6430). -/
def v0_123 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Bet, .Kaf, .Vav, .Resh, .He],
    [.Bet, .Tav, .Alef, .Nun, .He],
    [.Bet, .Resh, .Alef, .Shin, .Yod, .Tav, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Mem, .He],
    [.Bet, .Alef, .Vav],
    [.Bet, .Ayin, .Lamed],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Vav, .Yod, .Nun, .Zayin, .Resh, .Vav],
    [.Lamed, .Bet, .Shin, .Tav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Kaf, .Alef, .He, .Bet, .MemFinal]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 90 ∧ verseTotal .Hebrew v0_123 = 6430 := ⟨rfl, rfl⟩

/-- Hosea 9:11 (Pym 36, 1728). -/
def v0_124 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Kaf, .Ayin, .Vav, .PeFinal],
    [.Yod, .Tav, .Ayin, .Vav, .Pe, .PeFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Dalet, .He],
    [.Vav, .Mem, .Bet, .Tet, .NunFinal],
    [.Vav, .Mem, .He, .Resh, .Yod, .Vav, .NunFinal]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 36 ∧ verseTotal .Hebrew v0_124 = 1728 := ⟨rfl, rfl⟩

/-- Hosea 9:12 (Pym 45, 2291). -/
def v0_125 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Gimel, .Dalet, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Shin, .Kaf, .Lamed, .Tav, .Yod, .MemFinal],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Vav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Shin, .Vav, .Resh, .Yod],
    [.Mem, .He, .MemFinal]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 45 ∧ verseTotal .Hebrew v0_125 = 2291 := ⟨rfl, rfl⟩

/-- Hosea 9:13 (Pym 48, 3389). -/
def v0_126 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Lamed, .Tsadi, .Vav, .Resh],
    [.Shin, .Tav, .Vav, .Lamed, .He],
    [.Bet, .Nun, .Vav, .He],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Lamed],
    [.He, .Resh, .Gimel],
    [.Bet, .Nun, .Yod, .Vav]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 48 ∧ verseTotal .Hebrew v0_126 = 3389 := ⟨rfl, rfl⟩

/-- Hosea 9:14 (Pym 37, 3259). -/
def v0_127 : VerseOf .Hebrew := [
    [.Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .He],
    [.Tav, .Tav, .NunFinal],
    [.Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Resh, .Het, .MemFinal],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Vav, .Shin, .Dalet, .Yod, .MemFinal],
    [.Tsadi, .Mem, .Qof, .Yod, .MemFinal]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 37 ∧ verseTotal .Hebrew v0_127 = 3259 := ⟨rfl, rfl⟩

/-- Hosea 9:15 (Pym 65, 5341). -/
def v0_128 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Shin, .Nun, .Alef, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Gimel, .Resh, .Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Samekh, .PeFinal],
    [.Alef, .He, .Bet, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod, .He, .MemFinal],
    [.Samekh, .Resh, .Resh, .Yod, .MemFinal]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 65 ∧ verseTotal .Hebrew v0_128 = 5341 := ⟨rfl, rfl⟩

/-- Hosea 9:16 (Pym 49, 3118). -/
def v0_129 : VerseOf .Hebrew := [
    [.He, .Kaf, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Resh, .Shin, .MemFinal],
    [.Yod, .Bet, .Shin],
    [.Pe, .Resh, .Yod],
    [.Bet, .Lamed, .Yod],
    [.Yod, .Ayin, .Shin, .Vav, .NunFinal],
    [.Gimel, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Lamed, .Dalet, .Vav, .NunFinal],
    [.Vav, .He, .Mem, .Tav, .Yod],
    [.Mem, .Het, .Mem, .Dalet, .Yod],
    [.Bet, .Tet, .Nun, .MemFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 49 ∧ verseTotal .Hebrew v0_129 = 3118 := ⟨rfl, rfl⟩

/-- Hosea 9:17 (Pym 34, 916). -/
def v0_130 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Alef, .Samekh, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Nun, .Dalet, .Dalet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 34 ∧ verseTotal .Hebrew v0_130 = 916 := ⟨rfl, rfl⟩

/-- Hosea 10:1 (Pym 60, 3726). -/
def v0_131 : VerseOf .Hebrew := [
    [.Gimel, .Pe, .NunFinal],
    [.Bet, .Vav, .Qof, .Qof],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Pe, .Resh, .Yod],
    [.Yod, .Shin, .Vav, .He],
    [.Lamed, .Vav],
    [.Kaf, .Resh, .Bet],
    [.Lamed, .Pe, .Resh, .Yod, .Vav],
    [.He, .Resh, .Bet, .He],
    [.Lamed, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Kaf, .Tet, .Vav, .Bet],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav],
    [.He, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Mem, .Tsadi, .Bet, .Vav, .Tav]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 60 ∧ verseTotal .Hebrew v0_131 = 3726 := ⟨rfl, rfl⟩

/-- Hosea 10:2 (Pym 38, 2813). -/
def v0_132 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Qof],
    [.Lamed, .Bet, .MemFinal],
    [.Ayin, .Tav, .He],
    [.Yod, .Alef, .Shin, .Mem, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Ayin, .Resh, .PeFinal],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .MemFinal],
    [.Yod, .Shin, .Dalet, .Dalet],
    [.Mem, .Tsadi, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 38 ∧ verseTotal .Hebrew v0_132 = 2813 := ⟨rfl, rfl⟩

/-- Hosea 10:3 (Pym 48, 2371). -/
def v0_133 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 48 ∧ verseTotal .Hebrew v0_133 = 2371 := ⟨rfl, rfl⟩

/-- Hosea 10:4 (Pym 44, 4582). -/
def v0_134 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Vav, .Tav],
    [.Shin, .Vav, .Alef],
    [.Kaf, .Resh, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Pe, .Resh, .Het],
    [.Kaf, .Resh, .Alef, .Shin],
    [.Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Lamed],
    [.Tav, .Lamed, .Mem, .Yod],
    [.Shin, .Dalet, .Yod]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 44 ∧ verseTotal .Hebrew v0_134 = 4582 := ⟨rfl, rfl⟩

/-- Hosea 10:5 (Pym 68, 3293). -/
def v0_135 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Gimel, .Lamed, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Yod, .Gimel, .Vav, .Resh, .Vav],
    [.Shin, .Kaf, .NunFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Kaf, .Mem, .Resh, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Gimel, .Yod, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .Lamed, .He],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 68 ∧ verseTotal .Hebrew v0_135 = 3293 := ⟨rfl, rfl⟩

/-- Hosea 10:6 (Pym 53, 3753). -/
def v0_136 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.Lamed, .Alef, .Shin, .Vav, .Resh],
    [.Yod, .Vav, .Bet, .Lamed],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Bet],
    [.Bet, .Shin, .Nun, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Yod, .Qof, .Het],
    [.Vav, .Yod, .Bet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Tsadi, .Tav, .Vav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 53 ∧ verseTotal .Hebrew v0_136 = 3753 := ⟨rfl, rfl⟩

/-- Hosea 10:7 (Pym 25, 1410). -/
def v0_137 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Mem, .He],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Mem, .Lamed, .Kaf, .He],
    [.Kaf, .Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 25 ∧ verseTotal .Hebrew v0_137 = 1410 := ⟨rfl, rfl⟩

/-- Hosea 10:8 (Pym 74, 4727). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Dalet, .Vav],
    [.Bet, .Mem, .Vav, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Het, .Tet, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Vav, .TsadiFinal],
    [.Vav, .Dalet, .Resh, .Dalet, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .He, .Resh, .Yod, .MemFinal],
    [.Kaf, .Samekh, .Vav, .Nun, .Vav],
    [.Vav, .Lamed, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 74 ∧ verseTotal .Hebrew v0_138 = 4727 := ⟨rfl, rfl⟩

/-- Hosea 10:9 (Pym 50, 2866). -/
def v0_139 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Mem, .Yod],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Het, .Tet, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Gimel, .MemFinal],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Lamed, .Vav, .He]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 50 ∧ verseTotal .Hebrew v0_139 = 2866 := ⟨rfl, rfl⟩

/-- Hosea 10:10 (Pym 38, 2807). -/
def v0_140 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Vav, .Tav, .Yod],
    [.Vav, .Alef, .Samekh, .Resh, .MemFinal],
    [.Vav, .Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Samekh, .Resh, .MemFinal],
    [.Lamed, .Shin, .Tav, .Yod],
    [.Ayin, .Yod, .Nun, .Tav, .MemFinal]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 38 ∧ verseTotal .Hebrew v0_140 = 2807 := ⟨rfl, rfl⟩

/-- Hosea 10:11 (Pym 73, 4144). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Gimel, .Lamed, .He],
    [.Mem, .Lamed, .Mem, .Dalet, .He],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Lamed, .Dalet, .Vav, .Shin],
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Tsadi, .Vav, .Alef, .Resh, .He],
    [.Alef, .Resh, .Kaf, .Yod, .Bet],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Yod, .Het, .Resh, .Vav, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Shin, .Dalet, .Dalet],
    [.Lamed, .Vav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 73 ∧ verseTotal .Hebrew v0_141 = 4144 := ⟨rfl, rfl⟩

/-- Hosea 10:12 (Pym 62, 3847). -/
def v0_142 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Tsadi, .Dalet, .Qof, .He],
    [.Qof, .Tsadi, .Resh, .Vav],
    [.Lamed, .Pe, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Nun, .Yod, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Nun, .Yod, .Resh],
    [.Vav, .Ayin, .Tav],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Yod, .Resh, .He],
    [.Tsadi, .Dalet, .Qof],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 62 ∧ verseTotal .Hebrew v0_142 = 3847 := ⟨rfl, rfl⟩

/-- Hosea 10:13 (Pym 49, 5108). -/
def v0_143 : VerseOf .Hebrew := [
    [.Het, .Resh, .Shin, .Tav, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Ayin, .Vav, .Lamed, .Tav, .He],
    [.Qof, .Tsadi, .Resh, .Tav, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Pe, .Resh, .Yod],
    [.Kaf, .Het, .Shin],
    [.Kaf, .Yod],
    [.Bet, .Tet, .Het, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .KafFinal],
    [.Bet, .Resh, .Bet],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .KafFinal]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 49 ∧ verseTotal .Hebrew v0_143 = 5108 := ⟨rfl, rfl⟩

/-- Hosea 10:14 (Pym 61, 3702). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Alef, .MemFinal],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Bet, .Ayin, .Mem, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .KafFinal],
    [.Yod, .Vav, .Shin, .Dalet],
    [.Kaf, .Shin, .Dalet],
    [.Shin, .Lamed, .Mem, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Resh, .Bet, .Alef, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Resh, .Tet, .Shin, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 61 ∧ verseTotal .Hebrew v0_144 = 3702 := ⟨rfl, rfl⟩

/-- Hosea 10:15 (Pym 46, 3872). -/
def v0_145 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Ayin, .Tav],
    [.Resh, .Ayin, .Tav, .Kaf, .MemFinal],
    [.Bet, .Shin, .Het, .Resh],
    [.Nun, .Dalet, .Mem, .He],
    [.Nun, .Dalet, .Mem, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 46 ∧ verseTotal .Hebrew v0_145 = 3872 := ⟨rfl, rfl⟩

/-- Hosea 11:1 (Pym 32, 2145). -/
def v0_146 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .He, .Bet, .He, .Vav],
    [.Vav, .Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Lamed, .Bet, .Nun, .Yod]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 32 ∧ verseTotal .Hebrew v0_146 = 2145 := ⟨rfl, rfl⟩

/-- Hosea 11:2 (Pym 43, 1584). -/
def v0_147 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .NunFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Yod, .Zayin, .Bet, .Het, .Vav],
    [.Vav, .Lamed, .Pe, .Samekh, .Lamed, .Yod, .MemFinal],
    [.Yod, .Qof, .Tet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 43 ∧ verseTotal .Hebrew v0_147 = 1584 := ⟨rfl, rfl⟩

/-- Hosea 11:3 (Pym 44, 3326). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Tav, .Resh, .Gimel, .Lamed, .Tav, .Yod],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Qof, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Zayin, .Resh, .Vav, .Ayin, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Pe, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 44 ∧ verseTotal .Hebrew v0_148 = 3326 := ⟨rfl, rfl⟩

/-- Hosea 11:4 (Pym 58, 2236). -/
def v0_149 : VerseOf .Hebrew := [
    [.Bet, .Het, .Bet, .Lamed, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Mem, .Shin, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Bet, .Tav, .Vav, .Tav],
    [.Alef, .He, .Bet, .He],
    [.Vav, .Alef, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Mem, .Resh, .Yod, .Mem, .Yod],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.Lamed, .Het, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Vav, .Kaf, .Yod, .Lamed]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 58 ∧ verseTotal .Hebrew v0_149 = 2236 := ⟨rfl, rfl⟩

/-- Hosea 11:5 (Pym 38, 2137). -/
def v0_150 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Vav, .Resh],
    [.He, .Vav, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Nun, .Vav],
    [.Lamed, .Shin, .Vav, .Bet]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 38 ∧ verseTotal .Hebrew v0_150 = 2137 := ⟨rfl, rfl⟩

/-- Hosea 11:6 (Pym 35, 1793). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .He],
    [.Het, .Resh, .Bet],
    [.Bet, .Ayin, .Resh, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed, .Tav, .He],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Mem, .Mem, .Ayin, .Tsadi, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 35 ∧ verseTotal .Hebrew v0_151 = 1793 := ⟨rfl, rfl⟩

/-- Hosea 11:7 (Pym 38, 2209). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Yod],
    [.Tav, .Lamed, .Vav, .Alef, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Vav, .Bet, .Tav, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .Qof, .Resh, .Alef, .He, .Vav],
    [.Yod, .Het, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Vav, .Mem, .MemFinal]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 38 ∧ verseTotal .Hebrew v0_152 = 2209 := ⟨rfl, rfl⟩

/-- Hosea 11:8 (Pym 68, 3353). -/
def v0_153 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Alef, .Tav, .Nun, .KafFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .Gimel, .Nun, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .KafFinal],
    [.Alef, .Tav, .Nun, .KafFinal],
    [.Kaf, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Yod, .Mem, .KafFinal],
    [.Kaf, .Tsadi, .Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .He, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Bet, .Yod],
    [.Yod, .Het, .Dalet],
    [.Nun, .Kaf, .Mem, .Resh, .Vav],
    [.Nun, .Het, .Vav, .Mem, .Yod]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 68 ∧ verseTotal .Hebrew v0_153 = 3353 := ⟨rfl, rfl⟩

/-- Hosea 11:9 (Pym 62, 3724). -/
def v0_154 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Shin, .He],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Vav, .Bet],
    [.Lamed, .Shin, .Het, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Yod, .Shin],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Vav, .Alef],
    [.Bet, .Ayin, .Yod, .Resh]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 62 ∧ verseTotal .Hebrew v0_154 = 3724 := ⟨rfl, rfl⟩

/-- Hosea 11:10 (Pym 43, 1643). -/
def v0_155 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Yod, .Shin, .Alef, .Gimel],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Alef, .Gimel],
    [.Vav, .Yod, .Het, .Resh, .Dalet, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 43 ∧ verseTotal .Hebrew v0_155 = 1643 := ⟨rfl, rfl⟩

/-- Hosea 11:11 (Pym 52, 3422). -/
def v0_156 : VerseOf .Hebrew := [
    [.Yod, .Het, .Resh, .Dalet, .Vav],
    [.Kaf, .Tsadi, .Pe, .Vav, .Resh],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Yod, .Vav, .Nun, .He],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .He, .Vav, .Shin, .Bet, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 52 ∧ verseTotal .Hebrew v0_156 = 3422 := ⟨rfl, rfl⟩

/-- Hosea 12:1 (Pym 55, 3203). -/
def v0_157 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Bet, .Nun, .Yod],
    [.Bet, .Kaf, .Het, .Shin],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Resh, .Mem, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.Resh, .Dalet],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Vav, .Ayin, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin, .Yod, .MemFinal],
    [.Nun, .Alef, .Mem, .NunFinal]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 55 ∧ verseTotal .Hebrew v0_157 = 3203 := ⟨rfl, rfl⟩

/-- Hosea 12:2 (Pym 65, 4656). -/
def v0_158 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Resh, .Vav, .Het],
    [.Vav, .Resh, .Dalet, .PeFinal],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Zayin, .Bet],
    [.Vav, .Shin, .Dalet],
    [.Yod, .Resh, .Bet, .He],
    [.Vav, .Bet, .Resh, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Vav, .Bet, .Lamed]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 65 ∧ verseTotal .Hebrew v0_158 = 4656 := ⟨rfl, rfl⟩

/-- Hosea 12:3 (Pym 46, 1740). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Yod, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Kaf, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .Vav],
    [.Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Vav]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 46 ∧ verseTotal .Hebrew v0_159 = 1740 := ⟨rfl, rfl⟩

/-- Hosea 12:4 (Pym 29, 1724). -/
def v0_160 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Tet, .NunFinal],
    [.Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Bet, .Alef, .Vav, .Nun, .Vav],
    [.Shin, .Resh, .He],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 29 ∧ verseTotal .Hebrew v0_160 = 1724 := ⟨rfl, rfl⟩

/-- Hosea 12:5 (Pym 47, 2659). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Bet, .Kaf, .He],
    [.Vav, .Yod, .Tav, .Het, .Nun, .NunFinal],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Yod, .Mem, .Tsadi, .Alef, .Nun, .Vav],
    [.Vav, .Shin, .MemFinal],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .Nun, .Vav]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 47 ∧ verseTotal .Hebrew v0_161 = 2659 := ⟨rfl, rfl⟩

/-- Hosea 12:6 (Pym 23, 841). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh, .Vav]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 23 ∧ verseTotal .Hebrew v0_162 = 841 := ⟨rfl, rfl⟩

/-- Hosea 12:7 (Pym 40, 2903). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tav, .Shin, .Vav, .Bet],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Shin, .Mem, .Resh],
    [.Vav, .Qof, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 40 ∧ verseTotal .Hebrew v0_163 = 2903 := ⟨rfl, rfl⟩

/-- Hosea 12:8 (Pym 24, 1113). -/
def v0_164 : VerseOf .Hebrew := [
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Mem, .Resh, .Mem, .He],
    [.Lamed, .Ayin, .Shin, .Qof],
    [.Alef, .He, .Bet]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 24 ∧ verseTotal .Hebrew v0_164 = 1113 := ⟨rfl, rfl⟩

/-- Hosea 12:9 (Pym 52, 3243). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .KafFinal],
    [.Ayin, .Shin, .Resh, .Tav, .Yod],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Gimel, .Yod, .Ayin, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Lamed, .Yod],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 52 ∧ verseTotal .Hebrew v0_165 = 3243 := ⟨rfl, rfl⟩

/-- Hosea 12:10 (Pym 45, 1591). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Vav, .Shin, .Yod, .Bet, .KafFinal],
    [.Bet, .Alef, .He, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 45 ∧ verseTotal .Hebrew v0_166 = 1591 := ⟨rfl, rfl⟩

/-- Hosea 12:11 (Pym 45, 1815). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Vav, .Bet, .Yod, .Dalet],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Dalet, .Mem, .He]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 45 ∧ verseTotal .Hebrew v0_167 = 1815 := ⟨rfl, rfl⟩

/-- Hosea 12:12 (Pym 54, 2744). -/
def v0_168 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Vav, .NunFinal],
    [.Alef, .KafFinal],
    [.Shin, .Vav, .Alef],
    [.He, .Yod, .Vav],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Shin, .Vav, .Resh, .Yod, .MemFinal],
    [.Zayin, .Bet, .Het, .Vav],
    [.Gimel, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .MemFinal],
    [.Kaf, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Tav, .Lamed, .Mem, .Yod],
    [.Shin, .Dalet, .Yod]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 54 ∧ verseTotal .Hebrew v0_168 = 2744 := ⟨rfl, rfl⟩

/-- Hosea 12:13 (Pym 37, 2753). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Dalet, .He],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Shin, .He],
    [.Vav, .Bet, .Alef, .Shin, .He],
    [.Shin, .Mem, .Resh]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 37 ∧ verseTotal .Hebrew v0_169 = 2753 := ⟨rfl, rfl⟩

/-- Hosea 12:14 (Pym 37, 2230). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Bet, .Yod, .Alef],
    [.He, .Ayin, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Bet, .Yod, .Alef],
    [.Nun, .Shin, .Mem, .Resh]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 37 ∧ verseTotal .Hebrew v0_170 = 2230 := ⟨rfl, rfl⟩

/-- Hosea 12:15 (Pym 47, 3028). -/
def v0_171 : VerseOf .Hebrew := [
    [.He, .Kaf, .Ayin, .Yod, .Samekh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Tav, .Mem, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Dalet, .Mem, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Tet, .Vav, .Shin],
    [.Vav, .Het, .Resh, .Pe, .Tav, .Vav],
    [.Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Vav],
    [.Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 47 ∧ verseTotal .Hebrew v0_171 = 3028 := ⟨rfl, rfl⟩

/-- Hosea 13:1 (Pym 37, 3380). -/
def v0_172 : VerseOf .Hebrew := [
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Resh, .Tav, .Tav],
    [.Nun, .Shin, .Alef],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Shin, .MemFinal],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 37 ∧ verseTotal .Hebrew v0_172 = 3380 := ⟨rfl, rfl⟩

/-- Hosea 13:2 (Pym 80, 4383). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Vav, .Samekh, .Pe, .Vav],
    [.Lamed, .Het, .Tet, .Alef],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Samekh, .Kaf, .He],
    [.Mem, .Kaf, .Samekh, .Pe, .MemFinal],
    [.Kaf, .Tav, .Bet, .Vav, .Nun, .MemFinal],
    [.Ayin, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.Lamed, .He, .MemFinal],
    [.He, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Zayin, .Bet, .Het, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Yod, .Shin, .Qof, .Vav, .NunFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 80 ∧ verseTotal .Hebrew v0_173 = 4383 := ⟨rfl, rfl⟩

/-- Hosea 13:3 (Pym 47, 2630). -/
def v0_174 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Ayin, .Nun, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Vav, .Kaf, .Tet, .Lamed],
    [.Mem, .Shin, .Kaf, .Yod, .MemFinal],
    [.He, .Lamed, .KafFinal],
    [.Kaf, .Mem, .TsadiFinal],
    [.Yod, .Samekh, .Ayin, .Resh],
    [.Mem, .Gimel, .Resh, .NunFinal],
    [.Vav, .Kaf, .Ayin, .Shin, .NunFinal],
    [.Mem, .Alef, .Resh, .Bet, .He]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 47 ∧ verseTotal .Hebrew v0_174 = 2630 := ⟨rfl, rfl⟩

/-- Hosea 13:4 (Pym 52, 2875). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Vav, .Lamed, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin],
    [.Vav, .Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Lamed, .Tav, .Yod]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 52 ∧ verseTotal .Hebrew v0_175 = 2875 := ⟨rfl, rfl⟩

/-- Hosea 13:5 (Pym 24, 1955). -/
def v0_176 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod, .KafFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Lamed, .Alef, .Bet, .Vav, .Tav]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 24 ∧ verseTotal .Hebrew v0_176 = 1955 := ⟨rfl, rfl⟩

/-- Hosea 13:6 (Pym 34, 2444). -/
def v0_177 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Resh, .Ayin, .Yod, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Shin, .Bet, .Ayin, .Vav],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Lamed, .Bet, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Shin, .Kaf, .Het, .Vav, .Nun, .Yod]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 34 ∧ verseTotal .Hebrew v0_177 = 2444 := ⟨rfl, rfl⟩

/-- Hosea 13:7 (Pym 26, 1642). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Shin, .Het, .Lamed],
    [.Kaf, .Nun, .Mem, .Resh],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 26 ∧ verseTotal .Hebrew v0_178 = 1642 := ⟨rfl, rfl⟩

/-- Hosea 13:8 (Pym 48, 3368). -/
def v0_179 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Gimel, .Shin, .MemFinal],
    [.Kaf, .Dalet, .Bet],
    [.Shin, .Kaf, .Vav, .Lamed],
    [.Vav, .Alef, .Qof, .Resh, .Ayin],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Shin, .MemFinal],
    [.Kaf, .Lamed, .Bet, .Yod, .Alef],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Tav, .Bet, .Qof, .Ayin, .MemFinal]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 48 ∧ verseTotal .Hebrew v0_179 = 3368 := ⟨rfl, rfl⟩

/-- Hosea 13:9 (Pym 18, 1610). -/
def v0_180 : VerseOf .Hebrew := [
    [.Shin, .Het, .Tav, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Yod],
    [.Bet, .Ayin, .Zayin, .Resh, .KafFinal]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 18 ∧ verseTotal .Hebrew v0_180 = 1610 := ⟨rfl, rfl⟩

/-- Hosea 13:10 (Pym 51, 3696). -/
def v0_181 : VerseOf .Hebrew := [
    [.Alef, .He, .Yod],
    [.Mem, .Lamed, .Kaf, .KafFinal],
    [.Alef, .Pe, .Vav, .Alef],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .KafFinal],
    [.Vav, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav],
    [.Tav, .Nun, .He],
    [.Lamed, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 51 ∧ verseTotal .Hebrew v0_181 = 3696 := ⟨rfl, rfl⟩

/-- Hosea 13:11 (Pym 22, 1483). -/
def v0_182 : VerseOf .Hebrew := [
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Alef, .Pe, .Yod],
    [.Vav, .Alef, .Qof, .Het],
    [.Bet, .Ayin, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 22 ∧ verseTotal .Hebrew v0_182 = 1483 := ⟨rfl, rfl⟩

/-- Hosea 13:12 (Pym 22, 1608). -/
def v0_183 : VerseOf .Hebrew := [
    [.Tsadi, .Resh, .Vav, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Het, .Tet, .Alef, .Tav, .Vav]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 22 ∧ verseTotal .Hebrew v0_183 = 1608 := ⟨rfl, rfl⟩

/-- Hosea 13:13 (Pym 44, 1624). -/
def v0_184 : VerseOf .Hebrew := [
    [.Het, .Bet, .Lamed, .Yod],
    [.Yod, .Vav, .Lamed, .Dalet, .He],
    [.Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Vav],
    [.He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Lamed, .Alef],
    [.Het, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Bet, .Mem, .Shin, .Bet, .Resh],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 44 ∧ verseTotal .Hebrew v0_184 = 1624 := ⟨rfl, rfl⟩

/-- Hosea 13:14 (Pym 54, 3207). -/
def v0_185 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Pe, .Dalet, .MemFinal],
    [.Mem, .Mem, .Vav, .Tav],
    [.Alef, .Gimel, .Alef, .Lamed, .MemFinal],
    [.Alef, .He, .Yod],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Mem, .Vav, .Tav],
    [.Alef, .He, .Yod],
    [.Qof, .Tet, .Bet, .KafFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Het, .MemFinal],
    [.Yod, .Samekh, .Tav, .Resh],
    [.Mem, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 54 ∧ verseTotal .Hebrew v0_185 = 3207 := ⟨rfl, rfl⟩

/-- Hosea 13:15 (Pym 79, 3187). -/
def v0_186 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Yod, .Pe, .Resh, .Yod, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .He],
    [.Vav, .Yod, .Bet, .Vav, .Shin],
    [.Mem, .Qof, .Vav, .Resh, .Vav],
    [.Vav, .Yod, .Het, .Resh, .Bet],
    [.Mem, .Ayin, .Yod, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Samekh, .He],
    [.Alef, .Vav, .Tsadi, .Resh],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Het, .Mem, .Dalet, .He]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 79 ∧ verseTotal .Hebrew v0_186 = 3187 := ⟨rfl, rfl⟩

/-- Hosea 14:1 (Pym 53, 3944). -/
def v0_187 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Shin, .MemFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Tav, .He],
    [.Bet, .Alef, .Lamed, .He, .Yod, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Tet, .Shin, .Vav],
    [.Vav, .He, .Resh, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.Yod, .Bet, .Qof, .Ayin, .Vav]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 53 ∧ verseTotal .Hebrew v0_187 = 3944 := ⟨rfl, rfl⟩

/-- Hosea 14:2 (Pym 31, 1948). -/
def v0_188 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Shin, .Lamed, .Tav],
    [.Bet, .Ayin, .Vav, .Nun, .KafFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 31 ∧ verseTotal .Hebrew v0_188 = 1948 := ⟨rfl, rfl⟩

/-- Hosea 14:3 (Pym 61, 3826). -/
def v0_189 : VerseOf .Hebrew := [
    [.Qof, .Het, .Vav],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Tav, .Shin, .Alef],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Qof, .Het],
    [.Tet, .Vav, .Bet],
    [.Vav, .Nun, .Shin, .Lamed, .Mem, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Pe, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 61 ∧ verseTotal .Hebrew v0_189 = 3826 := ⟨rfl, rfl⟩

/-- Hosea 14:4 (Pym 63, 3791). -/
def v0_190 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Samekh, .Vav, .Samekh],
    [.Lamed, .Alef],
    [.Nun, .Resh, .Kaf, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .KafFinal],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Yod, .Tav, .Vav, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 63 ∧ verseTotal .Hebrew v0_190 = 3791 := ⟨rfl, rfl⟩

/-- Hosea 14:5 (Pym 29, 1738). -/
def v0_191 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Pe, .Alef],
    [.Mem, .Shin, .Vav, .Bet, .Tav, .MemFinal],
    [.Alef, .He, .Bet, .MemFinal],
    [.Nun, .Dalet, .Bet, .He],
    [.Kaf, .Yod],
    [.Shin, .Bet],
    [.Alef, .Pe, .Yod],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 29 ∧ verseTotal .Hebrew v0_191 = 1738 := ⟨rfl, rfl⟩

/-- Hosea 14:6 (Pym 37, 2640). -/
def v0_192 : VerseOf .Hebrew := [
    [.Alef, .He, .Yod, .He],
    [.Kaf, .Tet, .Lamed],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Pe, .Resh, .Het],
    [.Kaf, .Shin, .Vav, .Shin, .Nun, .He],
    [.Vav, .Yod, .KafFinal],
    [.Shin, .Resh, .Shin, .Yod, .Vav],
    [.Kaf, .Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 37 ∧ verseTotal .Hebrew v0_192 = 2640 := ⟨rfl, rfl⟩

/-- Hosea 14:7 (Pym 35, 1555). -/
def v0_193 : VerseOf .Hebrew := [
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Yod, .Nun, .Qof, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Zayin, .Yod, .Tav],
    [.He, .Vav, .Dalet, .Vav],
    [.Vav, .Resh, .Yod, .Het],
    [.Lamed, .Vav],
    [.Kaf, .Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 35 ∧ verseTotal .Hebrew v0_193 = 1555 := ⟨rfl, rfl⟩

/-- Hosea 14:8 (Pym 42, 1783). -/
def v0_194 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .Tsadi, .Lamed, .Vav],
    [.Yod, .Het, .Yod, .Vav],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Yod, .Pe, .Resh, .Het, .Vav],
    [.Kaf, .Gimel, .Pe, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Kaf, .Yod, .Yod, .NunFinal],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 42 ∧ verseTotal .Hebrew v0_194 = 1783 := ⟨rfl, rfl⟩

/-- Hosea 14:9 (Pym 57, 3498). -/
def v0_195 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .He],
    [.Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Ayin, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Nun, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Vav, .Resh, .Nun, .Vav],
    [.Alef, .Nun, .Yod],
    [.Kaf, .Bet, .Resh, .Vav, .Shin],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Pe, .Resh, .Yod, .KafFinal],
    [.Nun, .Mem, .Tsadi, .Alef]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 57 ∧ verseTotal .Hebrew v0_195 = 3498 := ⟨rfl, rfl⟩

/-- Hosea 14:10 (Pym 61, 2582). -/
def v0_196 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Nun, .Bet, .Vav, .NunFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tsadi, .Dalet, .Qof, .Yod, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .MemFinal],
    [.Vav, .Pe, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Bet, .MemFinal]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 61 ∧ verseTotal .Hebrew v0_196 = 2582 := ⟨rfl, rfl⟩
