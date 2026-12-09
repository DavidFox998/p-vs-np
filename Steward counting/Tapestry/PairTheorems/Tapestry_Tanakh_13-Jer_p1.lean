/-!
# The Tapestry — Tanakh 13-Jer, part 1 of 4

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


/-- Jeremiah 1:1 (Pym 44, 2792). -/
def v0_0 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.Mem, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 44 ∧ verseTotal .Hebrew v0_0 = 2792 := ⟨rfl, rfl⟩

/-- Jeremiah 1:2 (Pym 57, 3151). -/
def v0_1 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 57 ∧ verseTotal .Hebrew v0_1 = 3151 := ⟨rfl, rfl⟩

/-- Jeremiah 1:3 (Pym 91, 5537). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 91 ∧ verseTotal .Hebrew v0_2 = 5537 := ⟨rfl, rfl⟩

/-- Jeremiah 1:4 (Pym 18, 575). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 18 ∧ verseTotal .Hebrew v0_3 = 575 := ⟨rfl, rfl⟩

/-- Jeremiah 1:5 (Pym 52, 4052). -/
def v0_4 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Alef, .Tsadi, .Vav, .Resh, .KafFinal],
    [.Bet, .Bet, .Tet, .NunFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod, .KafFinal],
    [.Vav, .Bet, .Tet, .Resh, .MemFinal],
    [.Tav, .Tsadi, .Alef],
    [.Mem, .Resh, .Het, .MemFinal],
    [.He, .Qof, .Dalet, .Shin, .Tav, .Yod, .KafFinal],
    [.Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 52 ∧ verseTotal .Hebrew v0_4 = 4052 := ⟨rfl, rfl⟩

/-- Jeremiah 1:6 (Pym 37, 1571). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 37 ∧ verseTotal .Hebrew v0_5 = 1571 := ⟨rfl, rfl⟩

/-- Jeremiah 1:7 (Pym 58, 4568). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Shin, .Lamed, .Het, .KafFinal],
    [.Tav, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Vav, .KafFinal],
    [.Tav, .Dalet, .Bet, .Resh]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 58 ∧ verseTotal .Hebrew v0_6 = 4568 := ⟨rfl, rfl⟩

/-- Jeremiah 1:8 (Pym 32, 1671). -/
def v0_7 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .He, .Tsadi, .Lamed, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 32 ∧ verseTotal .Hebrew v0_7 = 1671 := ⟨rfl, rfl⟩

/-- Jeremiah 1:9 (Pym 49, 2652). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Pe, .Yod, .KafFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 49 ∧ verseTotal .Hebrew v0_8 = 2652 := ⟨rfl, rfl⟩

/-- Jeremiah 1:10 (Pym 69, 4106). -/
def v0_9 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.He, .Pe, .Qof, .Dalet, .Tav, .Yod, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Lamed, .Nun, .Tav, .Vav, .Shin],
    [.Vav, .Lamed, .Nun, .Tav, .Vav, .TsadiFinal],
    [.Vav, .Lamed, .He, .Alef, .Bet, .Yod, .Dalet],
    [.Vav, .Lamed, .He, .Resh, .Vav, .Samekh],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Vav, .Lamed, .Nun, .Tet, .Vav, .Ayin]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 69 ∧ verseTotal .Hebrew v0_9 = 4106 := ⟨rfl, rfl⟩

/-- Jeremiah 1:11 (Pym 48, 2591). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .Qof, .Lamed],
    [.Shin, .Qof, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .He]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 48 ∧ verseTotal .Hebrew v0_10 = 2591 := ⟨rfl, rfl⟩

/-- Jeremiah 1:12 (Pym 41, 3004). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .Yod, .Tet, .Bet, .Tav],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Lamed, .Ayin, .Shin, .Tav, .Vav]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 41 ∧ verseTotal .Hebrew v0_11 = 3004 := ⟨rfl, rfl⟩

/-- Jeremiah 1:13 (Pym 61, 3483). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Samekh, .Yod, .Resh],
    [.Nun, .Pe, .Vav, .Het],
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .He],
    [.Vav, .Pe, .Nun, .Yod, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Tsadi, .Pe, .Vav, .Nun, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 61 ∧ verseTotal .Hebrew v0_12 = 3483 := ⟨rfl, rfl⟩

/-- Jeremiah 1:14 (Pym 37, 2526). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Tav, .Pe, .Tav, .Het],
    [.He, .Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 37 ∧ verseTotal .Hebrew v0_13 = 2526 := ⟨rfl, rfl⟩

/-- Jeremiah 1:15 (Pym 93, 5988). -/
def v0_14 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Alef, .Vav],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Mem, .Tav, .Yod, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 93 ∧ verseTotal .Hebrew v0_14 = 5988 := ⟨rfl, rfl⟩

/-- Jeremiah 1:16 (Pym 66, 4975). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Qof, .Tet, .Resh, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Mem, .Ayin, .Shin, .Yod],
    [.Yod, .Dalet, .Yod, .He, .MemFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 66 ∧ verseTotal .Hebrew v0_15 = 4975 := ⟨rfl, rfl⟩

/-- Jeremiah 1:17 (Pym 65, 5772). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Alef, .Zayin, .Resh],
    [.Mem, .Tav, .Nun, .Yod, .KafFinal],
    [.Vav, .Qof, .Mem, .Tav],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Tsadi, .Vav, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Pe, .NunFinal],
    [.Alef, .Het, .Tav, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 65 ∧ verseTotal .Hebrew v0_16 = 5772 := ⟨rfl, rfl⟩

/-- Jeremiah 1:18 (Pym 81, 5066). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Vav, .Lamed, .Ayin, .Mem, .Vav, .Dalet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Nun, .Het, .Shin, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Shin, .Resh, .Yod, .He],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .He],
    [.Vav, .Lamed, .Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 81 ∧ verseTotal .Hebrew v0_17 = 5066 := ⟨rfl, rfl⟩

/-- Jeremiah 1:19 (Pym 41, 1174). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed, .KafFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 41 ∧ verseTotal .Hebrew v0_18 = 1174 := ⟨rfl, rfl⟩

/-- Jeremiah 2:1 (Pym 18, 575). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 18 ∧ verseTotal .Hebrew v0_19 = 575 := ⟨rfl, rfl⟩

/-- Jeremiah 2:2 (Pym 83, 5569). -/
def v0_20 : VerseOf .Hebrew := [
    [.He, .Lamed, .KafFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Het, .Samekh, .Dalet],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Alef, .He, .Bet, .Tav],
    [.Kaf, .Lamed, .Vav, .Lamed, .Tav, .Yod, .KafFinal],
    [.Lamed, .Kaf, .Tav, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Zayin, .Resh, .Vav, .Ayin, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 83 ∧ verseTotal .Hebrew v0_20 = 5569 := ⟨rfl, rfl⟩

/-- Jeremiah 2:3 (Pym 54, 4081). -/
def v0_21 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed, .Yod, .Vav],
    [.Yod, .Alef, .Shin, .Mem, .Vav],
    [.Resh, .Ayin, .He],
    [.Tav, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 54 ∧ verseTotal .Hebrew v0_21 = 4081 := ⟨rfl, rfl⟩

/-- Jeremiah 2:4 (Pym 35, 3085). -/
def v0_22 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 35 ∧ verseTotal .Hebrew v0_22 = 3085 := ⟨rfl, rfl⟩

/-- Jeremiah 2:5 (Pym 56, 1957). -/
def v0_23 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .He],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod],
    [.Ayin, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Resh, .Het, .Qof, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .He, .Bet, .Lamed],
    [.Vav, .Yod, .He, .Bet, .Lamed, .Vav]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 56 ∧ verseTotal .Hebrew v0_23 = 1957 := ⟨rfl, rfl⟩

/-- Jeremiah 2:6 (Pym 98, 5973). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Vav, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Resh, .Bet, .He],
    [.Vav, .Shin, .Vav, .Het, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Yod, .He],
    [.Vav, .Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Resh],
    [.Bet, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Bet],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 98 ∧ verseTotal .Hebrew v0_24 = 5973 := ⟨rfl, rfl⟩

/-- Jeremiah 2:7 (Pym 65, 4878). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Pe, .Resh, .Yod, .He],
    [.Vav, .Tet, .Vav, .Bet, .He],
    [.Vav, .Tav, .Bet, .Alef, .Vav],
    [.Vav, .Tav, .Tet, .Mem, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Tav, .MemFinal],
    [.Lamed, .Tav, .Vav, .Ayin, .Bet, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 65 ∧ verseTotal .Hebrew v0_25 = 4878 := ⟨rfl, rfl⟩

/-- Jeremiah 2:8 (Pym 81, 3568). -/
def v0_26 : VerseOf .Hebrew := [
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Pe, .Shin, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .Nun, .Yod],
    [.Vav, .He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Pe, .Shin, .Ayin, .Vav],
    [.Bet, .Yod],
    [.Vav, .He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Nun, .Bet, .Alef, .Vav],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Lamed, .Vav],
    [.He, .Lamed, .Kaf, .Vav]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 81 ∧ verseTotal .Hebrew v0_26 = 3568 := ⟨rfl, rfl⟩

/-- Jeremiah 2:9 (Pym 35, 1769). -/
def v0_27 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Ayin, .Dalet],
    [.Alef, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Resh, .Yod, .Bet]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 35 ∧ verseTotal .Hebrew v0_27 = 1769 := ⟨rfl, rfl⟩

/-- Jeremiah 2:10 (Pym 51, 3362). -/
def v0_28 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Yod, .Yod],
    [.Kaf, .Tav, .Yod, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .Vav],
    [.Vav, .Qof, .Dalet, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Vav, .He, .Tav, .Bet, .Vav, .Nun, .Nun, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Resh, .Alef, .Vav],
    [.He, .NunFinal],
    [.He, .Yod, .Tav, .He],
    [.Kaf, .Zayin, .Alef, .Tav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 51 ∧ verseTotal .Hebrew v0_28 = 3362 := ⟨rfl, rfl⟩

/-- Jeremiah 2:11 (Pym 47, 1132). -/
def v0_29 : VerseOf .Hebrew := [
    [.He, .He, .Yod, .Mem, .Yod, .Resh],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .Yod],
    [.He, .Mem, .Yod, .Resh],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Bet, .Lamed, .Vav, .Alef],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 47 ∧ verseTotal .Hebrew v0_29 = 1132 := ⟨rfl, rfl⟩

/-- Jeremiah 2:12 (Pym 31, 2204). -/
def v0_30 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Shin, .Ayin, .Resh, .Vav],
    [.Het, .Resh, .Bet, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 31 ∧ verseTotal .Hebrew v0_30 = 2204 := ⟨rfl, rfl⟩

/-- Jeremiah 2:13 (Pym 69, 5663). -/
def v0_31 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav, .Yod],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Mem, .Qof, .Vav, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Het, .Tsadi, .Bet],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Alef, .Resh, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .Tav],
    [.Nun, .Shin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 69 ∧ verseTotal .Hebrew v0_31 = 5663 := ⟨rfl, rfl⟩

/-- Jeremiah 2:14 (Pym 31, 1320). -/
def v0_32 : VerseOf .Hebrew := [
    [.He, .Ayin, .Bet, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Yod, .Lamed, .Yod, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Vav, .Alef],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.He, .Yod, .He],
    [.Lamed, .Bet, .Zayin]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 31 ∧ verseTotal .Hebrew v0_32 = 1320 := ⟨rfl, rfl⟩

/-- Jeremiah 2:15 (Pym 51, 4097). -/
def v0_33 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Shin, .Alef, .Gimel, .Vav],
    [.Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Tav, .Vav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Lamed, .Shin, .Mem, .He],
    [.Ayin, .Resh, .Yod, .Vav],
    [.Nun, .Tsadi, .Tav, .He],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Yod, .Shin, .Bet]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 51 ∧ verseTotal .Hebrew v0_33 = 4097 := ⟨rfl, rfl⟩

/-- Jeremiah 2:16 (Pym 22, 1353). -/
def v0_34 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Nun, .PeFinal],
    [.Vav, .Tav, .Het, .Pe, .Nun, .Samekh],
    [.Yod, .Resh, .Ayin, .Vav, .KafFinal],
    [.Qof, .Dalet, .Qof, .Dalet]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 22 ∧ verseTotal .Hebrew v0_34 = 1353 := ⟨rfl, rfl⟩

/-- Jeremiah 2:17 (Pym 41, 2691). -/
def v0_35 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Zayin, .Alef, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Zayin, .Bet, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Ayin, .Tav],
    [.Mem, .Vav, .Lamed, .Yod, .Kaf, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 41 ∧ verseTotal .Hebrew v0_35 = 2691 := ⟨rfl, rfl⟩

/-- Jeremiah 2:18 (Pym 51, 5213). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Dalet, .Resh, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Mem, .Yod],
    [.Shin, .Het, .Vav, .Resh],
    [.Vav, .Mem, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Mem, .Yod],
    [.Nun, .He, .Resh]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 51 ∧ verseTotal .Hebrew v0_36 = 5213 := ⟨rfl, rfl⟩

/-- Jeremiah 2:19 (Pym 80, 5344). -/
def v0_37 : VerseOf .Hebrew := [
    [.Tav, .Yod, .Samekh, .Resh, .KafFinal],
    [.Resh, .Ayin, .Tav, .KafFinal],
    [.Vav, .Mem, .Shin, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.Tav, .Vav, .Kaf, .Het, .KafFinal],
    [.Vav, .Dalet, .Ayin, .Yod],
    [.Vav, .Resh, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Resh, .Ayin],
    [.Vav, .Mem, .Resh],
    [.Ayin, .Zayin, .Bet, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Het, .Dalet, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 80 ∧ verseTotal .Hebrew v0_37 = 5344 := ⟨rfl, rfl⟩

/-- Jeremiah 2:20 (Pym 73, 6006). -/
def v0_38 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Shin, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed, .KafFinal],
    [.Nun, .Tav, .Qof, .Tav, .Yod],
    [.Mem, .Vav, .Samekh, .Resh, .Tav, .Yod, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Bet, .Dalet],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Ayin, .He],
    [.Gimel, .Bet, .He, .He],
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Alef, .Tav],
    [.Tsadi, .Ayin, .He],
    [.Zayin, .Nun, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 73 ∧ verseTotal .Hebrew v0_38 = 6006 := ⟨rfl, rfl⟩

/-- Jeremiah 2:21 (Pym 47, 3350). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tet, .Ayin, .Tav, .Yod, .KafFinal],
    [.Shin, .Resh, .Qof],
    [.Kaf, .Lamed, .He],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Mem, .Tav],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Nun, .He, .Pe, .Kaf, .Tav],
    [.Lamed, .Yod],
    [.Samekh, .Vav, .Resh, .Yod],
    [.He, .Gimel, .Pe, .NunFinal],
    [.Nun, .Kaf, .Resh, .Yod, .He]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 47 ∧ verseTotal .Hebrew v0_39 = 3350 := ⟨rfl, rfl⟩

/-- Jeremiah 2:22 (Pym 47, 3503). -/
def v0_40 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .Kaf, .Bet, .Samekh, .Yod],
    [.Bet, .Nun, .Tav, .Resh],
    [.Vav, .Tav, .Resh, .Bet, .Yod],
    [.Lamed, .KafFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Nun, .Kaf, .Tav, .MemFinal],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 47 ∧ verseTotal .Hebrew v0_40 = 3503 := ⟨rfl, rfl⟩

/-- Jeremiah 2:23 (Pym 70, 5036). -/
def v0_41 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Tav, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tet, .Mem, .Alef, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Tav, .Yod],
    [.Resh, .Alef, .Yod],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Dalet, .Ayin, .Yod],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Bet, .Kaf, .Resh, .He],
    [.Qof, .Lamed, .He],
    [.Mem, .Shin, .Resh, .Kaf, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .He]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 70 ∧ verseTotal .Hebrew v0_41 = 5036 := ⟨rfl, rfl⟩

/-- Jeremiah 2:24 (Pym 65, 4568). -/
def v0_42 : VerseOf .Hebrew := [
    [.Pe, .Resh, .He],
    [.Lamed, .Mem, .Dalet],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Shin, .Alef, .Pe, .He],
    [.Resh, .Vav, .Het],
    [.Tav, .Alef, .Nun, .Tav, .He],
    [.Mem, .Yod],
    [.Yod, .Shin, .Yod, .Bet, .Nun, .He],
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .He],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Ayin, .Pe, .Vav],
    [.Bet, .Het, .Dalet, .Shin, .He],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav, .Nun, .He]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 65 ∧ verseTotal .Hebrew v0_42 = 4568 := ⟨rfl, rfl⟩

/-- Jeremiah 2:25 (Pym 57, 3099). -/
def v0_43 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Ayin, .Yod],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Mem, .Yod, .Het, .PeFinal],
    [.Vav, .Gimel, .Vav, .Resh, .Nun, .KafFinal],
    [.Mem, .Tsadi, .Mem, .Alef, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Yod],
    [.Nun, .Vav, .Alef, .Shin],
    [.Lamed, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Lamed, .KafFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 57 ∧ verseTotal .Hebrew v0_43 = 3099 := ⟨rfl, rfl⟩

/-- Jeremiah 2:26 (Pym 57, 3304). -/
def v0_44 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Shin, .Tav],
    [.Gimel, .Nun, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Kaf, .NunFinal],
    [.He, .Bet, .Yod, .Shin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Shin, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .He, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Bet, .Yod, .Alef, .Yod, .He, .MemFinal]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 57 ∧ verseTotal .Hebrew v0_44 = 3304 := ⟨rfl, rfl⟩

/-- Jeremiah 2:27 (Pym 70, 4717). -/
def v0_45 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .TsadiFinal],
    [.Alef, .Bet, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Lamed, .Alef, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Lamed, .Dalet, .Tav, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Pe, .Nun, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Resh, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tav],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Qof, .Vav, .Mem, .He],
    [.Vav, .He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 70 ∧ verseTotal .Hebrew v0_45 = 4717 := ⟨rfl, rfl⟩

/-- Jeremiah 2:28 (Pym 62, 4033). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .KafFinal],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Shin, .Yod, .Ayin, .Vav, .KafFinal],
    [.Bet, .Ayin, .Tav],
    [.Resh, .Ayin, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Ayin, .Resh, .Yod, .KafFinal],
    [.He, .Yod, .Vav],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 62 ∧ verseTotal .Hebrew v0_46 = 4033 := ⟨rfl, rfl⟩

/-- Jeremiah 2:29 (Pym 29, 1863). -/
def v0_47 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Pe, .Shin, .Ayin, .Tav, .MemFinal],
    [.Bet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 29 ∧ verseTotal .Hebrew v0_47 = 1863 := ⟨rfl, rfl⟩

/-- Jeremiah 2:30 (Pym 52, 3239). -/
def v0_48 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Vav, .Alef],
    [.He, .Kaf, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het, .Vav],
    [.Alef, .Kaf, .Lamed, .He],
    [.Het, .Resh, .Bet, .Kaf, .MemFinal],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Mem, .Shin, .Het, .Yod, .Tav]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 52 ∧ verseTotal .Hebrew v0_48 = 3239 := ⟨rfl, rfl⟩

/-- Jeremiah 2:31 (Pym 73, 3834). -/
def v0_49 : VerseOf .Hebrew := [
    [.He, .Dalet, .Vav, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Alef, .Pe, .Lamed, .Yod, .He],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Resh, .Dalet, .Nun, .Vav],
    [.Lamed, .Vav, .Alef],
    [.Nun, .Bet, .Vav, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 73 ∧ verseTotal .Hebrew v0_49 = 3834 := ⟨rfl, rfl⟩

/-- Jeremiah 2:32 (Pym 43, 2996). -/
def v0_50 : VerseOf .Hebrew := [
    [.He, .Tav, .Shin, .Kaf, .Het],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Ayin, .Dalet, .Yod, .He],
    [.Kaf, .Lamed, .He],
    [.Qof, .Shin, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Mem, .Yod],
    [.Shin, .Kaf, .Het, .Vav, .Nun, .Yod],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 43 ∧ verseTotal .Hebrew v0_50 = 2996 := ⟨rfl, rfl⟩

/-- Jeremiah 2:33 (Pym 43, 3529). -/
def v0_51 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Yod, .Tet, .Bet, .Yod],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .He, .Bet, .He],
    [.Lamed, .Kaf, .NunFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin, .Vav, .Tav],
    [.Lamed, .Mem, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 43 ∧ verseTotal .Hebrew v0_51 = 3529 := ⟨rfl, rfl⟩

/-- Jeremiah 2:34 (Pym 55, 3499). -/
def v0_52 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Kaf, .Nun, .Pe, .Yod, .KafFinal],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Dalet, .MemFinal],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Nun, .Qof, .Yod, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Mem, .Het, .Tav, .Resh, .Tav],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 55 ∧ verseTotal .Hebrew v0_52 = 3499 := ⟨rfl, rfl⟩

/-- Jeremiah 2:35 (Pym 49, 3608). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Qof, .Yod, .Tav, .Yod],
    [.Alef, .KafFinal],
    [.Shin, .Bet],
    [.Alef, .Pe, .Vav],
    [.Mem, .Mem, .Nun, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Shin, .Pe, .Tet],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Mem, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Het, .Tet, .Alef, .Tav, .Yod]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 49 ∧ verseTotal .Hebrew v0_53 = 3608 := ⟨rfl, rfl⟩

/-- Jeremiah 2:36 (Pym 45, 4919). -/
def v0_54 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Zayin, .Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Shin, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Gimel, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Tav, .Bet, .Vav, .Shin, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Shin, .Tav],
    [.Mem, .Alef, .Shin, .Vav, .Resh]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 45 ∧ verseTotal .Hebrew v0_54 = 4919 := ⟨rfl, rfl⟩

/-- Jeremiah 2:37 (Pym 50, 2576). -/
def v0_55 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Zayin, .He],
    [.Tav, .Tsadi, .Alef, .Yod],
    [.Vav, .Yod, .Dalet, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Bet, .Tet, .Het, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Lamed, .Yod, .Het, .Yod],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 50 ∧ verseTotal .Hebrew v0_55 = 2576 := ⟨rfl, rfl⟩

/-- Jeremiah 3:1 (Pym 101, 6990). -/
def v0_56 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .NunFinal],
    [.Yod, .Shin, .Lamed, .Het],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .He, .Lamed, .Kaf, .He],
    [.Mem, .Alef, .Tav, .Vav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh],
    [.He, .Yod, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.He, .Lamed, .Vav, .Alef],
    [.Het, .Nun, .Vav, .PeFinal],
    [.Tav, .Het, .Nun, .PeFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Nun, .Yod, .Tav],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 101 ∧ verseTotal .Hebrew v0_56 = 6990 := ⟨rfl, rfl⟩

/-- Jeremiah 3:2 (Pym 75, 5837). -/
def v0_57 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .Yod],
    [.Alef, .Yod, .Pe, .He],
    [.Lamed, .Alef],
    [.Shin, .Gimel, .Lamed, .Tav],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Ayin, .Resh, .Bet, .Yod],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Tav, .Het, .Nun, .Yod, .Pe, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Zayin, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Bet, .Resh, .Ayin, .Tav, .KafFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 75 ∧ verseTotal .Hebrew v0_57 = 5837 := ⟨rfl, rfl⟩

/-- Jeremiah 3:3 (Pym 47, 2149). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Nun, .Ayin, .Vav],
    [.Resh, .Bet, .Bet, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Qof, .Vav, .Shin],
    [.Lamed, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Vav, .Mem, .Tsadi, .Het],
    [.Alef, .Shin, .He],
    [.Zayin, .Vav, .Nun, .He],
    [.He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Nun, .Tav],
    [.He, .Kaf, .Lamed, .MemFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 47 ∧ verseTotal .Hebrew v0_58 = 2149 := ⟨rfl, rfl⟩

/-- Jeremiah 3:4 (Pym 29, 2174). -/
def v0_59 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Mem, .Ayin, .Tav, .He],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Alef, .Bet, .Yod],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Alef, .Tav, .He]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 29 ∧ verseTotal .Hebrew v0_59 = 2174 := ⟨rfl, rfl⟩

/-- Jeremiah 3:5 (Pym 43, 3824). -/
def v0_60 : VerseOf .Hebrew := [
    [.He, .Yod, .Nun, .Tet, .Resh],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Resh],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.He, .Nun, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Tav, .Ayin, .Shin, .Yod],
    [.He, .Resh, .Ayin, .Vav, .Tav],
    [.Vav, .Tav, .Vav, .Kaf, .Lamed]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 43 ∧ verseTotal .Hebrew v0_60 = 3824 := ⟨rfl, rfl⟩

/-- Jeremiah 3:6 (Pym 84, 6272). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Resh, .Alef, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Mem, .Shin, .Bet, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Kaf, .He],
    [.He, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Resh],
    [.Gimel, .Bet, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Vav, .Tav, .Zayin, .Nun, .Yod],
    [.Shin, .MemFinal]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 84 ∧ verseTotal .Hebrew v0_61 = 6272 := ⟨rfl, rfl⟩

/-- Jeremiah 3:7 (Pym 53, 3909). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Ayin, .Shin, .Vav, .Tav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Yod],
    [.Tav, .Shin, .Vav, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .He],
    [.Vav, .Tav, .Resh, .Alef, .He],
    [.Bet, .Gimel, .Vav, .Dalet, .He],
    [.Alef, .Het, .Vav, .Tav, .He],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 53 ∧ verseTotal .Hebrew v0_62 = 3909 := ⟨rfl, rfl⟩

/-- Jeremiah 3:8 (Pym 90, 7061). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Alef, .Pe, .He],
    [.Mem, .Shin, .Bet, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.Kaf, .Resh, .Yod, .Tav, .Tav, .Yod, .He],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Bet, .Gimel, .Dalet, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Het, .Vav, .Tav, .He],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Zayin, .NunFinal],
    [.Gimel, .MemFinal],
    [.He, .Yod, .Alef]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 90 ∧ verseTotal .Hebrew v0_63 = 7061 := ⟨rfl, rfl⟩

/-- Jeremiah 3:9 (Pym 40, 3473). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Mem, .Qof, .Lamed],
    [.Zayin, .Nun, .Vav, .Tav, .He],
    [.Vav, .Tav, .Het, .Nun, .PeFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Nun, .Alef, .PeFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .TsadiFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 40 ∧ verseTotal .Hebrew v0_64 = 3473 := ⟨rfl, rfl⟩

/-- Jeremiah 3:10 (Pym 53, 2237). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Shin, .Bet, .He],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Gimel, .Vav, .Dalet, .He],
    [.Alef, .Het, .Vav, .Tav, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Shin, .Qof, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 53 ∧ verseTotal .Hebrew v0_65 = 2237 := ⟨rfl, rfl⟩

/-- Jeremiah 3:11 (Pym 39, 1930). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Nun, .Pe, .Shin, .He],
    [.Mem, .Shin, .Bet, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Bet, .Gimel, .Dalet, .He],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 39 ∧ verseTotal .Hebrew v0_66 = 1930 := ⟨rfl, rfl⟩

/-- Jeremiah 3:12 (Pym 90, 4734). -/
def v0_67 : VerseOf .Hebrew := [
    [.He, .Lamed, .KafFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Shin, .Vav, .Bet, .He],
    [.Mem, .Shin, .Bet, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Vav, .Alef],
    [.Alef, .Pe, .Yod, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Samekh, .Yod, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Alef, .Tet, .Vav, .Resh],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 90 ∧ verseTotal .Hebrew v0_67 = 4734 := ⟨rfl, rfl⟩

/-- Jeremiah 3:13 (Pym 74, 5410). -/
def v0_68 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Dalet, .Ayin, .Yod],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Pe, .Shin, .Ayin, .Tav],
    [.Vav, .Tav, .Pe, .Zayin, .Resh, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Lamed, .Zayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Vav, .Bet, .Qof, .Vav, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 74 ∧ verseTotal .Hebrew v0_68 = 5410 := ⟨rfl, rfl⟩

/-- Jeremiah 3:14 (Pym 77, 4846). -/
def v0_69 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Vav, .Bet, .Bet, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Ayin, .Lamed, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .He],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 77 ∧ verseTotal .Hebrew v0_69 = 4846 := ⟨rfl, rfl⟩

/-- Jeremiah 3:15 (Pym 33, 2531). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Bet, .Yod],
    [.Vav, .Resh, .Ayin, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Dalet, .Ayin, .He],
    [.Vav, .He, .Shin, .Kaf, .Yod, .Lamed]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 33 ∧ verseTotal .Hebrew v0_70 = 2531 := ⟨rfl, rfl⟩

/-- Jeremiah 3:16 (Pym 97, 4541). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Resh, .Bet, .Vav],
    [.Vav, .Pe, .Resh, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Kaf, .Resh, .Vav],
    [.Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Pe, .Qof, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 97 ∧ verseTotal .Hebrew v0_71 = 4541 := ⟨rfl, rfl⟩

/-- Jeremiah 3:17 (Pym 81, 4728). -/
def v0_72 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Qof, .Vav, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Resh, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Resh, .Ayin]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 81 ∧ verseTotal .Hebrew v0_72 = 4728 := ⟨rfl, rfl⟩

/-- Jeremiah 3:18 (Pym 72, 4608). -/
def v0_73 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Het, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 72 ∧ verseTotal .Hebrew v0_73 = 4608 := ⟨rfl, rfl⟩

/-- Jeremiah 3:19 (Pym 79, 5624). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Yod, .KafFinal],
    [.Alef, .Shin, .Yod, .Tav, .KafFinal],
    [.Bet, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Dalet, .He],
    [.Nun, .Het, .Lamed, .Tav],
    [.Tsadi, .Bet, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.Tav, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Mem, .Alef, .Het, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Bet, .Vav]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 79 ∧ verseTotal .Hebrew v0_74 = 5624 := ⟨rfl, rfl⟩

/-- Jeremiah 3:20 (Pym 38, 2307). -/
def v0_75 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .NunFinal],
    [.Bet, .Gimel, .Dalet, .He],
    [.Alef, .Shin, .He],
    [.Mem, .Resh, .Ayin, .He],
    [.Kaf, .NunFinal],
    [.Bet, .Gimel, .Dalet, .Tav, .MemFinal],
    [.Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 38 ∧ verseTotal .Hebrew v0_75 = 2307 := ⟨rfl, rfl⟩

/-- Jeremiah 3:21 (Pym 59, 3929). -/
def v0_76 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Yod, .Yod, .MemFinal],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Bet, .Kaf, .Yod],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.He, .Ayin, .Vav, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Shin, .Kaf, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 59 ∧ verseTotal .Hebrew v0_76 = 3929 := ⟨rfl, rfl⟩

/-- Jeremiah 3:22 (Pym 51, 3062). -/
def v0_77 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Vav, .Bet, .Bet, .Yod, .MemFinal],
    [.Alef, .Resh, .Pe, .He],
    [.Mem, .Shin, .Vav, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Nun, .Nun, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 51 ∧ verseTotal .Hebrew v0_77 = 3062 := ⟨rfl, rfl⟩

/-- Jeremiah 3:23 (Pym 45, 3496). -/
def v0_78 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .NunFinal],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Mem, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.He, .Mem, .Vav, .NunFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Alef, .Kaf, .NunFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Tav, .Shin, .Vav, .Ayin, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 45 ∧ verseTotal .Hebrew v0_78 = 3496 := ⟨rfl, rfl⟩

/-- Jeremiah 3:24 (Pym 60, 4929). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Shin, .Tav],
    [.Alef, .Kaf, .Lamed, .He],
    [.Alef, .Tav],
    [.Yod, .Gimel, .Yod, .Ayin],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Qof, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 60 ∧ verseTotal .Hebrew v0_79 = 4929 := ⟨rfl, rfl⟩

/-- Jeremiah 3:25 (Pym 94, 4442). -/
def v0_80 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Kaf, .Bet, .He],
    [.Bet, .Bet, .Shin, .Tav, .Nun, .Vav],
    [.Vav, .Tav, .Kaf, .Samekh, .Nun, .Vav],
    [.Kaf, .Lamed, .Mem, .Tav, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 94 ∧ verseTotal .Hebrew v0_80 = 4442 := ⟨rfl, rfl⟩

/-- Jeremiah 4:1 (Pym 49, 4076). -/
def v0_81 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Vav, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Tav, .Shin, .Vav, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Samekh, .Yod, .Resh],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Nun, .Vav, .Dalet]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 49 ∧ verseTotal .Hebrew v0_81 = 4076 := ⟨rfl, rfl⟩

/-- Jeremiah 4:2 (Pym 49, 3154). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Bet, .Ayin, .Tav],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Mem, .Tav],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Bet, .Tsadi, .Dalet, .Qof, .He],
    [.Vav, .He, .Tav, .Bet, .Resh, .Kaf, .Vav],
    [.Bet, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Bet, .Vav],
    [.Yod, .Tav, .He, .Lamed, .Lamed, .Vav]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 49 ∧ verseTotal .Hebrew v0_82 = 3154 := ⟨rfl, rfl⟩

/-- Jeremiah 4:3 (Pym 53, 2928). -/
def v0_83 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Nun, .Yod, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Nun, .Yod, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Zayin, .Resh, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Qof, .Vav, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 53 ∧ verseTotal .Hebrew v0_83 = 2928 := ⟨rfl, rfl⟩

/-- Jeremiah 4:4 (Pym 81, 4976). -/
def v0_84 : VerseOf .Hebrew := [
    [.He, .Mem, .Lamed, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Samekh, .Resh, .Vav],
    [.Ayin, .Resh, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Tsadi, .Alef],
    [.Kaf, .Alef, .Shin],
    [.Het, .Mem, .Tav, .Yod],
    [.Vav, .Bet, .Ayin, .Resh, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Kaf, .Bet, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 81 ∧ verseTotal .Hebrew v0_84 = 4976 := ⟨rfl, rfl⟩

/-- Jeremiah 4:5 (Pym 77, 4306). -/
def v0_85 : VerseOf .Hebrew := [
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Vav, .Tav, .Qof, .Ayin, .Vav],
    [.Shin, .Vav, .Pe, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.He, .Alef, .Samekh, .Pe, .Vav],
    [.Vav, .Nun, .Bet, .Vav, .Alef, .He],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Bet, .Tsadi, .Resh]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 77 ∧ verseTotal .Hebrew v0_85 = 4306 := ⟨rfl, rfl⟩

/-- Jeremiah 4:6 (Pym 48, 2483). -/
def v0_86 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Nun, .Samekh],
    [.Tsadi, .Yod, .Vav, .Nun, .He],
    [.He, .Ayin, .Yod, .Zayin, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Mem, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Shin, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 48 ∧ verseTotal .Hebrew v0_86 = 2483 := ⟨rfl, rfl⟩

/-- Jeremiah 4:7 (Pym 62, 4115). -/
def v0_87 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.Alef, .Resh, .Yod, .He],
    [.Mem, .Samekh, .Bet, .Kaf, .Vav],
    [.Vav, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Samekh, .Ayin],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Qof, .Mem, .Vav],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Ayin, .Resh, .Yod, .KafFinal],
    [.Tav, .Tsadi, .Yod, .Nun, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 62 ∧ verseTotal .Hebrew v0_87 = 4115 := ⟨rfl, rfl⟩

/-- Jeremiah 4:8 (Pym 44, 2292). -/
def v0_88 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Het, .Gimel, .Resh, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Samekh, .Pe, .Dalet, .Vav],
    [.Vav, .He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Bet],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 44 ∧ verseTotal .Hebrew v0_88 = 2292 := ⟨rfl, rfl⟩

/-- Jeremiah 4:9 (Pym 61, 2072). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Alef, .Bet, .Dalet],
    [.Lamed, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Mem, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Yod, .Tav, .Mem, .He, .Vav]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 61 ∧ verseTotal .Hebrew v0_89 = 2072 := ⟨rfl, rfl⟩

/-- Jeremiah 4:10 (Pym 68, 3831). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Kaf, .NunFinal],
    [.He, .Shin, .Alef],
    [.He, .Shin, .Alef, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Nun, .Gimel, .Ayin, .He],
    [.Het, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.He, .Nun, .Pe, .Shin]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 68 ∧ verseTotal .Hebrew v0_90 = 3831 := ⟨rfl, rfl⟩

/-- Jeremiah 4:11 (Pym 64, 4229). -/
def v0_91 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Tsadi, .Het],
    [.Shin, .Pe, .Yod, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Vav, .Alef],
    [.Lamed, .Zayin, .Resh, .Vav, .Tav],
    [.Vav, .Lamed, .Vav, .Alef],
    [.Lamed, .He, .Bet, .Resh]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 64 ∧ verseTotal .Hebrew v0_91 = 4229 := ⟨rfl, rfl⟩

/-- Jeremiah 4:12 (Pym 38, 2132). -/
def v0_92 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Het],
    [.Mem, .Lamed, .Alef],
    [.Mem, .Alef, .Lamed, .He],
    [.Yod, .Bet, .Vav, .Alef],
    [.Lamed, .Yod],
    [.Ayin, .Tav, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 38 ∧ verseTotal .Hebrew v0_92 = 2132 := ⟨rfl, rfl⟩

/-- Jeremiah 4:13 (Pym 54, 2691). -/
def v0_93 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Kaf, .Ayin, .Nun, .Nun, .Yod, .MemFinal],
    [.Yod, .Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Samekh, .Vav, .Pe, .He],
    [.Mem, .Resh, .Kaf, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Qof, .Lamed, .Vav],
    [.Mem, .Nun, .Shin, .Resh, .Yod, .MemFinal],
    [.Samekh, .Vav, .Samekh, .Yod, .Vav],
    [.Alef, .Vav, .Yod],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet, .Nun, .Vav]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 54 ∧ verseTotal .Hebrew v0_93 = 2691 := ⟨rfl, rfl⟩

/-- Jeremiah 4:14 (Pym 50, 4192). -/
def v0_94 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Samekh, .Yod],
    [.Mem, .Resh, .Ayin, .He],
    [.Lamed, .Bet, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Vav, .Shin, .Ayin, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Tav, .Lamed, .Yod, .NunFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Alef, .Vav, .Nun, .KafFinal]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 50 ∧ verseTotal .Hebrew v0_94 = 4192 := ⟨rfl, rfl⟩

/-- Jeremiah 4:15 (Pym 29, 1416). -/
def v0_95 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Mem, .Gimel, .Yod, .Dalet],
    [.Mem, .Dalet, .NunFinal],
    [.Vav, .Mem, .Shin, .Mem, .Yod, .Ayin],
    [.Alef, .Vav, .NunFinal],
    [.Mem, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 29 ∧ verseTotal .Hebrew v0_95 = 1416 := ⟨rfl, rfl⟩

/-- Jeremiah 4:16 (Pym 65, 3699). -/
def v0_96 : VerseOf .Hebrew := [
    [.He, .Zayin, .Kaf, .Yod, .Resh, .Vav],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Nun, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.He, .Mem, .Resh, .Het, .Qof],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Qof, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 65 ∧ verseTotal .Hebrew v0_96 = 3699 := ⟨rfl, rfl⟩

/-- Jeremiah 4:17 (Pym 36, 2337). -/
def v0_97 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Mem, .Resh, .Yod],
    [.Shin, .Dalet, .Yod],
    [.He, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Yod],
    [.Mem, .Resh, .Tav, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 36 ∧ verseTotal .Hebrew v0_97 = 2337 := ⟨rfl, rfl⟩

/-- Jeremiah 4:18 (Pym 40, 2559). -/
def v0_98 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Zayin, .Alef, .Tav],
    [.Resh, .Ayin, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Resh],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Ayin],
    [.Ayin, .Dalet],
    [.Lamed, .Bet, .KafFinal]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 40 ∧ verseTotal .Hebrew v0_98 = 2559 := ⟨rfl, rfl⟩

/-- Jeremiah 4:19 (Pym 62, 4941). -/
def v0_99 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Yod],
    [.Mem, .Ayin, .Yod],
    [.Alef, .Het, .Vav, .Lamed, .He],
    [.Qof, .Yod, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .Yod],
    [.He, .Mem, .He],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Het, .Resh, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Tav, .Resh, .Vav, .Ayin, .Tav],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 62 ∧ verseTotal .Hebrew v0_99 = 4941 := ⟨rfl, rfl⟩

/-- Jeremiah 4:20 (Pym 45, 3998). -/
def v0_100 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Shin, .Dalet, .Dalet, .Vav],
    [.Alef, .He, .Lamed, .Yod],
    [.Resh, .Gimel, .Ayin],
    [.Yod, .Resh, .Yod, .Ayin, .Tav, .Yod]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 45 ∧ verseTotal .Hebrew v0_100 = 3998 := ⟨rfl, rfl⟩

/-- Jeremiah 4:21 (Pym 23, 1979). -/
def v0_101 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Alef, .Resh, .Alef, .He],
    [.Nun, .Samekh],
    [.Alef, .Shin, .Mem, .Ayin, .He],
    [.Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 23 ∧ verseTotal .Hebrew v0_101 = 1979 := ⟨rfl, rfl⟩

/-- Jeremiah 4:22 (Pym 68, 1958). -/
def v0_102 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Samekh, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Bet, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Lamed, .He, .Resh, .Ayin],
    [.Vav, .Lamed, .He, .Yod, .Tet, .Yod, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 68 ∧ verseTotal .Hebrew v0_102 = 1958 := ⟨rfl, rfl⟩

/-- Jeremiah 4:23 (Pym 38, 2560). -/
def v0_103 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Nun, .He],
    [.Tav, .He, .Vav],
    [.Vav, .Bet, .He, .Vav],
    [.Vav, .Alef, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Vav, .Resh, .MemFinal]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 38 ∧ verseTotal .Hebrew v0_103 = 2560 := ⟨rfl, rfl⟩

/-- Jeremiah 4:24 (Pym 35, 2780). -/
def v0_104 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Ayin, .Shin, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.He, .Tav, .Qof, .Lamed, .Qof, .Lamed, .Vav]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 35 ∧ verseTotal .Hebrew v0_104 = 2780 := ⟨rfl, rfl⟩

/-- Jeremiah 4:25 (Pym 31, 1469). -/
def v0_105 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Dalet, .Dalet, .Vav]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 31 ∧ verseTotal .Hebrew v0_105 = 1469 := ⟨rfl, rfl⟩

/-- Jeremiah 4:26 (Pym 49, 2858). -/
def v0_106 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Vav, .He, .Nun, .He],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .Vav],
    [.Nun, .Tav, .Tsadi, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 49 ∧ verseTotal .Hebrew v0_106 = 2858 := ⟨rfl, rfl⟩

/-- Jeremiah 4:27 (Pym 35, 1941). -/
def v0_107 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed, .He],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Shin, .He]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 35 ∧ verseTotal .Hebrew v0_107 = 1941 := ⟨rfl, rfl⟩

/-- Jeremiah 4:28 (Pym 59, 4357). -/
def v0_108 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Tav, .Alef, .Bet, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Qof, .Dalet, .Resh, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Zayin, .Mem, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Vav, .Bet],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 59 ∧ verseTotal .Hebrew v0_108 = 4357 := ⟨rfl, rfl⟩

/-- Jeremiah 4:29 (Pym 66, 4327). -/
def v0_109 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.Pe, .Resh, .Shin],
    [.Vav, .Resh, .Mem, .He],
    [.Qof, .Shin, .Tav],
    [.Bet, .Resh, .Het, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Alef, .Vav],
    [.Bet, .Ayin, .Bet, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Pe, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Vav, .Bet, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .He, .NunFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 66 ∧ verseTotal .Hebrew v0_109 = 4327 := ⟨rfl, rfl⟩

/-- Jeremiah 4:30 (Pym 81, 6737). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Yod],
    [.Shin, .Dalet, .Vav, .Dalet],
    [.Mem, .He],
    [.Tav, .Ayin, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .Bet, .Shin, .Yod],
    [.Shin, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Dalet, .Yod],
    [.Ayin, .Dalet, .Yod],
    [.Zayin, .He, .Bet],
    [.Kaf, .Yod],
    [.Tav, .Qof, .Resh, .Ayin, .Yod],
    [.Bet, .Pe, .Vav, .KafFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .Shin, .Vav, .Alef],
    [.Tav, .Tav, .Yod, .Pe, .Yod],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Bet, .KafFinal],
    [.Ayin, .Gimel, .Bet, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Yod, .Bet, .Qof, .Shin, .Vav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 81 ∧ verseTotal .Hebrew v0_110 = 6737 := ⟨rfl, rfl⟩

/-- Jeremiah 4:31 (Pym 70, 5365). -/
def v0_111 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Kaf, .Het, .Vav, .Lamed, .He],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Tsadi, .Resh, .He],
    [.Kaf, .Mem, .Bet, .Kaf, .Yod, .Resh, .He],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Tav, .Tav, .Yod, .Pe, .Het],
    [.Tav, .Pe, .Resh, .Shin],
    [.Kaf, .Pe, .Yod, .He],
    [.Alef, .Vav, .Yod],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Pe, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .He, .Resh, .Gimel, .Yod, .MemFinal]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 70 ∧ verseTotal .Hebrew v0_111 = 5365 := ⟨rfl, rfl⟩

/-- Jeremiah 5:1 (Pym 78, 5559). -/
def v0_112 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Tet, .Tet, .Vav],
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Resh, .Alef, .Vav],
    [.Nun, .Alef],
    [.Vav, .Dalet, .Ayin, .Vav],
    [.Vav, .Bet, .Qof, .Shin, .Vav],
    [.Bet, .Resh, .Het, .Vav, .Bet, .Vav, .Tav, .Yod, .He],
    [.Alef, .MemFinal],
    [.Tav, .Mem, .Tsadi, .Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Mem, .Bet, .Qof, .Shin],
    [.Alef, .Mem, .Vav, .Nun, .He],
    [.Vav, .Alef, .Samekh, .Lamed, .Het],
    [.Lamed, .He]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 78 ∧ verseTotal .Hebrew v0_112 = 5559 := ⟨rfl, rfl⟩

/-- Jeremiah 5:2 (Pym 26, 1466). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .NunFinal],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Yod, .Shin, .Bet, .Ayin, .Vav]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 26 ∧ verseTotal .Hebrew v0_113 = 1466 := ⟨rfl, rfl⟩

/-- Jeremiah 5:3 (Pym 70, 3674). -/
def v0_114 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Vav, .Nun, .He],
    [.He, .Kaf, .Yod, .Tav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Het, .Lamed, .Vav],
    [.Kaf, .Lamed, .Yod, .Tav, .MemFinal],
    [.Mem, .Alef, .Nun, .Vav],
    [.Qof, .Het, .Tav],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Het, .Zayin, .Qof, .Vav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Samekh, .Lamed, .Ayin],
    [.Mem, .Alef, .Nun, .Vav],
    [.Lamed, .Shin, .Vav, .Bet]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 70 ∧ verseTotal .Hebrew v0_114 = 3674 := ⟨rfl, rfl⟩

/-- Jeremiah 5:4 (Pym 47, 1882). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .KafFinal],
    [.Dalet, .Lamed, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Nun, .Vav, .Alef, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 47 ∧ verseTotal .Hebrew v0_115 = 1882 := ⟨rfl, rfl⟩

/-- Jeremiah 5:5 (Pym 75, 3799). -/
def v0_116 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Kaf, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed],
    [.He, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Mem, .He],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Alef, .KafFinal],
    [.He, .Mem, .He],
    [.Yod, .Het, .Dalet, .Vav],
    [.Shin, .Bet, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Nun, .Tav, .Qof, .Vav],
    [.Mem, .Vav, .Samekh, .Resh, .Vav, .Tav]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 75 ∧ verseTotal .Hebrew v0_116 = 3799 := ⟨rfl, rfl⟩

/-- Jeremiah 5:6 (Pym 79, 5249). -/
def v0_117 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Kaf, .MemFinal],
    [.Alef, .Resh, .Yod, .He],
    [.Mem, .Yod, .Ayin, .Resh],
    [.Zayin, .Alef, .Bet],
    [.Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Shin, .Dalet, .Dalet, .MemFinal],
    [.Nun, .Mem, .Resh],
    [.Shin, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .Tsadi, .Alef],
    [.Mem, .He, .Nun, .He],
    [.Yod, .Tet, .Resh, .PeFinal],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Vav],
    [.Pe, .Shin, .Ayin, .Yod, .He, .MemFinal],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Mem, .Shin, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 79 ∧ verseTotal .Hebrew v0_117 = 5249 := ⟨rfl, rfl⟩

/-- Jeremiah 5:7 (Pym 66, 3236). -/
def v0_118 : VerseOf .Hebrew := [
    [.Alef, .Yod],
    [.Lamed, .Zayin, .Alef, .Tav],
    [.Alef, .Samekh, .Lamed, .Vav, .Het],
    [.Lamed, .KafFinal],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Bet, .Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Bet, .Ayin],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Nun, .Alef, .Pe, .Vav],
    [.Vav, .Bet, .Yod, .Tav],
    [.Zayin, .Vav, .Nun, .He],
    [.Yod, .Tav, .Gimel, .Dalet, .Dalet, .Vav]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 66 ∧ verseTotal .Hebrew v0_118 = 3236 := ⟨rfl, rfl⟩

/-- Jeremiah 5:8 (Pym 36, 2229). -/
def v0_119 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Mem, .Yod, .Zayin, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Kaf, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Yod, .Tsadi, .He, .Lamed, .Vav]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 36 ∧ verseTotal .Hebrew v0_119 = 2229 := ⟨rfl, rfl⟩

/-- Jeremiah 5:9 (Pym 44, 2542). -/
def v0_120 : VerseOf .Hebrew := [
    [.He, .Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Lamed, .Vav, .Alef],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Zayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Qof, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 44 ∧ verseTotal .Hebrew v0_120 = 2542 := ⟨rfl, rfl⟩

/-- Jeremiah 5:10 (Pym 51, 3861). -/
def v0_121 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Vav],
    [.Bet, .Shin, .Resh, .Vav, .Tav, .Yod, .He],
    [.Vav, .Shin, .Het, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed, .He],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Shin, .Vav],
    [.He, .Samekh, .Yod, .Resh, .Vav],
    [.Nun, .Tet, .Yod, .Shin, .Vav, .Tav, .Yod, .He],
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Mem, .He]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 51 ∧ verseTotal .Hebrew v0_121 = 3861 := ⟨rfl, rfl⟩

/-- Jeremiah 5:11 (Pym 36, 1590). -/
def v0_122 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Gimel, .Vav, .Dalet],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 36 ∧ verseTotal .Hebrew v0_122 = 1590 := ⟨rfl, rfl⟩

/-- Jeremiah 5:12 (Pym 50, 2342). -/
def v0_123 : VerseOf .Hebrew := [
    [.Kaf, .Het, .Shin, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.He, .Vav, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Resh, .Ayin, .He],
    [.Vav, .Het, .Resh, .Bet],
    [.Vav, .Resh, .Ayin, .Bet],
    [.Lamed, .Vav, .Alef],
    [.Nun, .Resh, .Alef, .He]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 50 ∧ verseTotal .Hebrew v0_123 = 2342 := ⟨rfl, rfl⟩

/-- Jeremiah 5:13 (Pym 36, 1209). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Resh, .Vav, .Het],
    [.Vav, .He, .Dalet, .Bet, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He, .MemFinal],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 36 ∧ verseTotal .Hebrew v0_124 = 1209 := ⟨rfl, rfl⟩

/-- Jeremiah 5:14 (Pym 73, 4081). -/
def v0_125 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Ayin, .NunFinal],
    [.Dalet, .Bet, .Resh, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Pe, .Yod, .KafFinal],
    [.Lamed, .Alef, .Shin],
    [.Vav, .He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 73 ∧ verseTotal .Hebrew v0_125 = 4081 := ⟨rfl, rfl⟩

/-- Jeremiah 5:15 (Pym 82, 4542). -/
def v0_126 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Gimel, .Vav, .Yod],
    [.Mem, .Mem, .Resh, .Het, .Qof],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Yod, .Tav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Gimel, .Vav, .Yod],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Vav, .Alef],
    [.Gimel, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin],
    [.Lamed, .Shin, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Mem, .He],
    [.Yod, .Dalet, .Bet, .Resh]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 82 ∧ verseTotal .Hebrew v0_126 = 4542 := ⟨rfl, rfl⟩

/-- Jeremiah 5:16 (Pym 22, 1954). -/
def v0_127 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Pe, .Tav, .Vav],
    [.Kaf, .Qof, .Bet, .Resh],
    [.Pe, .Tav, .Vav, .Het],
    [.Kaf, .Lamed, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 22 ∧ verseTotal .Hebrew v0_127 = 1954 := ⟨rfl, rfl⟩

/-- Jeremiah 5:17 (Pym 88, 5523). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Qof, .Tsadi, .Yod, .Resh, .KafFinal],
    [.Vav, .Lamed, .Het, .Mem, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.Vav, .Bet, .Qof, .Resh, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Gimel, .Pe, .Nun, .KafFinal],
    [.Vav, .Tav, .Alef, .Nun, .Tav, .KafFinal],
    [.Yod, .Resh, .Shin, .Shin],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Vav, .Tet, .Het],
    [.Bet, .He, .Nun, .He],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 88 ∧ verseTotal .Hebrew v0_128 = 5523 := ⟨rfl, rfl⟩

/-- Jeremiah 5:18 (Pym 32, 1246). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Lamed, .He]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 32 ∧ verseTotal .Hebrew v0_129 = 1246 := ⟨rfl, rfl⟩

/-- Jeremiah 5:19 (Pym 101, 7202). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Tav, .Het, .Tav],
    [.Mem, .He],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Vav, .Tav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Bet, .Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Kaf, .NunFinal],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 101 ∧ verseTotal .Hebrew v0_130 = 7202 := ⟨rfl, rfl⟩

/-- Jeremiah 5:20 (Pym 34, 1777). -/
def v0_131 : VerseOf .Hebrew := [
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .He, .Shin, .Mem, .Yod, .Ayin, .Vav, .He],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 34 ∧ verseTotal .Hebrew v0_131 = 1777 := ⟨rfl, rfl⟩

/-- Jeremiah 5:21 (Pym 51, 2349). -/
def v0_132 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .MemFinal],
    [.Samekh, .Kaf, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Bet],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 51 ∧ verseTotal .Hebrew v0_132 = 2349 := ⟨rfl, rfl⟩

/-- Jeremiah 5:22 (Pym 98, 5333). -/
def v0_133 : VerseOf .Hebrew := [
    [.He, .Alef, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Het, .Yod, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .Yod],
    [.Het, .Vav, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Lamed, .Yod, .MemFinal],
    [.Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh, .Nun, .He, .Vav],
    [.Vav, .Yod, .Tav, .Gimel, .Ayin, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Vav, .He, .Mem, .Vav],
    [.Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh, .Nun, .He, .Vav]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 98 ∧ verseTotal .Hebrew v0_133 = 5333 := ⟨rfl, rfl⟩

/-- Jeremiah 5:23 (Pym 29, 1276). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Yod, .He],
    [.Lamed, .Bet],
    [.Samekh, .Vav, .Resh, .Resh],
    [.Vav, .Mem, .Vav, .Resh, .He],
    [.Samekh, .Resh, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 29 ∧ verseTotal .Hebrew v0_134 = 1276 := ⟨rfl, rfl⟩

/-- Jeremiah 5:24 (Pym 71, 5558). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Vav],
    [.Bet, .Lamed, .Bet, .Bet, .MemFinal],
    [.Nun, .Yod, .Resh, .Alef],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Nun, .Tav, .NunFinal],
    [.Gimel, .Shin, .MemFinal],
    [.Vav, .Yod, .Resh, .He],
    [.Vav, .Mem, .Lamed, .Qof, .Vav, .Shin],
    [.Bet, .Ayin, .Tav, .Vav],
    [.Shin, .Bet, .Ayin, .Vav, .Tav],
    [.Het, .Qof, .Vav, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Yod, .Shin, .Mem, .Resh],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 71 ∧ verseTotal .Hebrew v0_135 = 5558 := ⟨rfl, rfl⟩

/-- Jeremiah 5:25 (Pym 34, 1446). -/
def v0_136 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Tet, .Vav],
    [.Alef, .Lamed, .He],
    [.Vav, .Het, .Tet, .Alef, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Nun, .Ayin, .Vav],
    [.He, .Tet, .Vav, .Bet],
    [.Mem, .Kaf, .MemFinal]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 34 ∧ verseTotal .Hebrew v0_136 = 1446 := ⟨rfl, rfl⟩

/-- Jeremiah 5:26 (Pym 49, 3623). -/
def v0_137 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .Ayin, .Mem, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Shin, .Vav, .Resh],
    [.Kaf, .Shin, .KafFinal],
    [.Yod, .Qof, .Vav, .Shin, .Yod, .MemFinal],
    [.He, .Tsadi, .Yod, .Bet, .Vav],
    [.Mem, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Dalet, .Vav]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 49 ∧ verseTotal .Hebrew v0_137 = 3623 := ⟨rfl, rfl⟩

/-- Jeremiah 5:27 (Pym 42, 2053). -/
def v0_138 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Lamed, .Vav, .Bet],
    [.Mem, .Lamed, .Alef],
    [.Ayin, .Vav, .PeFinal],
    [.Kaf, .NunFinal],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Mem, .Resh, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .Yod, .Resh, .Vav]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 42 ∧ verseTotal .Hebrew v0_138 = 2053 := ⟨rfl, rfl⟩

/-- Jeremiah 5:28 (Pym 60, 3794). -/
def v0_139 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Nun, .Vav],
    [.Ayin, .Shin, .Tav, .Vav],
    [.Gimel, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Ayin],
    [.Dalet, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Dalet, .Nun, .Vav],
    [.Dalet, .Yod, .NunFinal],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Lamed, .Yod, .Het, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Pe, .Tet, .Vav]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 60 ∧ verseTotal .Hebrew v0_139 = 3794 := ⟨rfl, rfl⟩

/-- Jeremiah 5:29 (Pym 42, 2530). -/
def v0_140 : VerseOf .Hebrew := [
    [.He, .Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Zayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Qof, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 42 ∧ verseTotal .Hebrew v0_140 = 2530 := ⟨rfl, rfl⟩

/-- Jeremiah 5:30 (Pym 19, 1895). -/
def v0_141 : VerseOf .Hebrew := [
    [.Shin, .Mem, .He],
    [.Vav, .Shin, .Ayin, .Resh, .Vav, .Resh, .He],
    [.Nun, .He, .Yod, .Tav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 19 ∧ verseTotal .Hebrew v0_141 = 1895 := ⟨rfl, rfl⟩

/-- Jeremiah 5:31 (Pym 57, 2995). -/
def v0_142 : VerseOf .Hebrew := [
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Nun, .Bet, .Alef, .Vav],
    [.Bet, .Shin, .Qof, .Resh],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Mem, .Yod],
    [.Alef, .He, .Bet, .Vav],
    [.Kaf, .NunFinal],
    [.Vav, .Mem, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .Tav, .He]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 57 ∧ verseTotal .Hebrew v0_142 = 2995 := ⟨rfl, rfl⟩

/-- Jeremiah 6:1 (Pym 76, 6464). -/
def v0_143 : VerseOf .Hebrew := [
    [.He, .Ayin, .Zayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .Qof, .Resh, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Tav, .Qof, .Vav, .Ayin],
    [.Tav, .Qof, .Ayin, .Vav],
    [.Shin, .Vav, .Pe, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Kaf, .Resh, .MemFinal],
    [.Shin, .Alef, .Vav],
    [.Mem, .Shin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .He],
    [.Nun, .Shin, .Qof, .Pe, .He],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Shin, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 76 ∧ verseTotal .Hebrew v0_143 = 6464 := ⟨rfl, rfl⟩

/-- Jeremiah 6:2 (Pym 22, 1267). -/
def v0_144 : VerseOf .Hebrew := [
    [.He, .Nun, .Vav, .He],
    [.Vav, .He, .Mem, .Ayin, .Nun, .Gimel, .He],
    [.Dalet, .Mem, .Yod, .Tav, .Yod],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 22 ∧ verseTotal .Hebrew v0_144 = 1267 := ⟨rfl, rfl⟩

/-- Jeremiah 6:3 (Pym 47, 2579). -/
def v0_145 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .He],
    [.Yod, .Bet, .Alef, .Vav],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet, .Resh, .Yod, .He, .MemFinal],
    [.Tav, .Qof, .Ayin, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .He, .Lamed, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Resh, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 47 ∧ verseTotal .Hebrew v0_145 = 2579 := ⟨rfl, rfl⟩

/-- Jeremiah 6:4 (Pym 56, 2174). -/
def v0_146 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Shin, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Qof, .Vav, .Mem, .Vav],
    [.Vav, .Nun, .Ayin, .Lamed, .He],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav, .Yod],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Pe, .Nun, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Nun, .Tet, .Vav],
    [.Tsadi, .Lamed, .Lamed, .Yod],
    [.Ayin, .Resh, .Bet]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 56 ∧ verseTotal .Hebrew v0_146 = 2174 := ⟨rfl, rfl⟩

/-- Jeremiah 6:5 (Pym 29, 1881). -/
def v0_147 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .Vav],
    [.Vav, .Nun, .Ayin, .Lamed, .He],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Nun, .Shin, .Het, .Yod, .Tav, .He],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .He]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 29 ∧ verseTotal .Hebrew v0_147 = 1881 := ⟨rfl, rfl⟩

/-- Jeremiah 6:6 (Pym 62, 4159). -/
def v0_148 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Kaf, .Resh, .Tav, .Vav],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Shin, .Pe, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Samekh, .Lamed, .Lamed, .He],
    [.He, .Yod, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Pe, .Qof, .Dalet],
    [.Kaf, .Lamed, .He],
    [.Ayin, .Shin, .Qof],
    [.Bet, .Qof, .Resh, .Bet, .He]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 62 ∧ verseTotal .Hebrew v0_148 = 4159 := ⟨rfl, rfl⟩

/-- Jeremiah 6:7 (Pym 51, 3361). -/
def v0_149 : VerseOf .Hebrew := [
    [.Kaf, .He, .Qof, .Yod, .Resh],
    [.Bet, .Vav, .Resh],
    [.Mem, .Yod, .Mem, .Yod, .He],
    [.Kaf, .NunFinal],
    [.He, .Qof, .Resh, .He],
    [.Resh, .Ayin, .Tav, .He],
    [.Het, .Mem, .Samekh],
    [.Vav, .Shin, .Dalet],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Bet, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Het, .Lamed, .Yod],
    [.Vav, .Mem, .Kaf, .He]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 51 ∧ verseTotal .Hebrew v0_149 = 3361 := ⟨rfl, rfl⟩

/-- Jeremiah 6:8 (Pym 45, 3684). -/
def v0_150 : VerseOf .Hebrew := [
    [.He, .Vav, .Samekh, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Qof, .Ayin],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Pe, .NunFinal],
    [.Alef, .Shin, .Yod, .Mem, .KafFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Vav, .Alef],
    [.Nun, .Vav, .Shin, .Bet, .He]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 45 ∧ verseTotal .Hebrew v0_150 = 3684 := ⟨rfl, rfl⟩

/-- Jeremiah 6:9 (Pym 57, 4029). -/
def v0_151 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .Lamed],
    [.Yod, .Ayin, .Vav, .Lamed, .Lamed, .Vav],
    [.Kaf, .Gimel, .Pe, .NunFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Shin, .Bet],
    [.Yod, .Dalet, .KafFinal],
    [.Kaf, .Bet, .Vav, .Tsadi, .Resh],
    [.Ayin, .Lamed],
    [.Samekh, .Lamed, .Samekh, .Lamed, .Vav, .Tav]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 57 ∧ verseTotal .Hebrew v0_151 = 4029 := ⟨rfl, rfl⟩

/-- Jeremiah 6:10 (Pym 76, 2852). -/
def v0_152 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Alef, .Dalet, .Bet, .Resh, .He],
    [.Vav, .Alef, .Ayin, .Yod, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.He, .Nun, .He],
    [.Ayin, .Resh, .Lamed, .He],
    [.Alef, .Zayin, .Nun, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Qof, .Shin, .Yod, .Bet],
    [.He, .Nun, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Het, .Resh, .Pe, .He],
    [.Lamed, .Alef],
    [.Yod, .Het, .Pe, .Tsadi, .Vav],
    [.Bet, .Vav]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 76 ∧ verseTotal .Hebrew v0_152 = 2852 := ⟨rfl, rfl⟩

/-- Jeremiah 6:11 (Pym 83, 4448). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef, .Tav, .Yod],
    [.Nun, .Lamed, .Alef, .Yod, .Tav, .Yod],
    [.He, .Kaf, .Yod, .Lamed],
    [.Shin, .Pe, .KafFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Lamed, .Lamed],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Vav, .Ayin, .Lamed],
    [.Samekh, .Vav, .Dalet],
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Zayin, .Qof, .NunFinal],
    [.Ayin, .MemFinal],
    [.Mem, .Lamed, .Alef],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 83 ∧ verseTotal .Hebrew v0_153 = 4448 := ⟨rfl, rfl⟩

/-- Jeremiah 6:12 (Pym 56, 3319). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Bet, .Vav],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Shin, .Dalet, .Vav, .Tav],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tet, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 56 ∧ verseTotal .Hebrew v0_154 = 3319 := ⟨rfl, rfl⟩

/-- Jeremiah 6:13 (Pym 46, 2113). -/
def v0_155 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Qof, .Tet, .Nun, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Lamed, .Vav],
    [.Bet, .Vav, .Tsadi, .Ayin],
    [.Bet, .Tsadi, .Ayin],
    [.Vav, .Mem, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .He, .NunFinal],
    [.Kaf, .Lamed, .Vav],
    [.Ayin, .Shin, .He],
    [.Shin, .Qof, .Resh]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 46 ∧ verseTotal .Hebrew v0_155 = 2113 := ⟨rfl, rfl⟩

/-- Jeremiah 6:14 (Pym 40, 3077). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Pe, .Alef, .Vav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Ayin, .Lamed],
    [.Nun, .Qof, .Lamed, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 40 ∧ verseTotal .Hebrew v0_156 = 3077 := ⟨rfl, rfl⟩

/-- Jeremiah 6:15 (Pym 74, 4364). -/
def v0_157 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Ayin, .Shin, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Vav, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Shin, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .Yod, .MemFinal],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 74 ∧ verseTotal .Hebrew v0_157 = 4364 := ⟨rfl, rfl⟩

/-- Jeremiah 6:16 (Pym 83, 4090). -/
def v0_158 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .Vav],
    [.Vav, .Shin, .Alef, .Lamed, .Vav],
    [.Lamed, .Nun, .Tav, .Bet, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Bet, .He],
    [.Vav, .Mem, .Tsadi, .Alef, .Vav],
    [.Mem, .Resh, .Gimel, .Vav, .Ayin],
    [.Lamed, .Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Lamed, .KafFinal]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 83 ∧ verseTotal .Hebrew v0_158 = 4090 := ⟨rfl, rfl⟩

/-- Jeremiah 6:17 (Pym 42, 2882). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Tsadi, .Pe, .Yod, .MemFinal],
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Qof, .Shin, .Yod, .Bet]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 42 ∧ verseTotal .Hebrew v0_159 = 2882 := ⟨rfl, rfl⟩

/-- Jeremiah 6:18 (Pym 26, 1693). -/
def v0_160 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Dalet, .Ayin, .Yod],
    [.Ayin, .Dalet, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .MemFinal]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 26 ∧ verseTotal .Hebrew v0_160 = 1693 := ⟨rfl, rfl⟩

/-- Jeremiah 6:19 (Pym 70, 4386). -/
def v0_161 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Pe, .Resh, .Yod],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Lamed, .Alef],
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .Yod],
    [.Vav, .Yod, .Mem, .Alef, .Samekh, .Vav],
    [.Bet, .He]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 70 ∧ verseTotal .Hebrew v0_161 = 4386 := ⟨rfl, rfl⟩

/-- Jeremiah 6:20 (Pym 65, 3259). -/
def v0_162 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .Vav, .Nun, .He],
    [.Mem, .Shin, .Bet, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Vav, .Qof, .Nun, .He],
    [.He, .Tet, .Vav, .Bet],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Het, .Qof],
    [.Ayin, .Lamed, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Lamed, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Vav, .Zayin, .Bet, .Het, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Resh, .Bet, .Vav],
    [.Lamed, .Yod]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 65 ∧ verseTotal .Hebrew v0_162 = 3259 := ⟨rfl, rfl⟩

/-- Jeremiah 6:21 (Pym 65, 3234). -/
def v0_163 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Mem, .Kaf, .Shin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .Shin, .Lamed, .Vav],
    [.Bet, .MemFinal],
    [.Alef, .Bet, .Vav, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Shin, .Kaf, .NunFinal],
    [.Vav, .Resh, .Ayin, .Vav],
    [.Yod, .Alef, .Bet, .Dalet, .Vav]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 65 ∧ verseTotal .Hebrew v0_163 = 3234 := ⟨rfl, rfl⟩

/-- Jeremiah 6:22 (Pym 45, 2347). -/
def v0_164 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Alef],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .Ayin, .Vav, .Resh],
    [.Mem, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 45 ∧ verseTotal .Hebrew v0_164 = 2347 := ⟨rfl, rfl⟩

/-- Jeremiah 6:23 (Pym 79, 3882). -/
def v0_165 : VerseOf .Hebrew := [
    [.Qof, .Shin, .Tav],
    [.Vav, .Kaf, .Yod, .Dalet, .Vav, .NunFinal],
    [.Yod, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Alef, .Kaf, .Zayin, .Resh, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Het, .Mem, .Vav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Yod, .MemFinal],
    [.Yod, .He, .Mem, .He],
    [.Vav, .Ayin, .Lamed],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Yod, .Resh, .Kaf, .Bet, .Vav],
    [.Ayin, .Resh, .Vav, .KafFinal],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 79 ∧ verseTotal .Hebrew v0_165 = 3882 := ⟨rfl, rfl⟩

/-- Jeremiah 6:24 (Pym 39, 2653). -/
def v0_166 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Resh, .Pe, .Vav],
    [.Yod, .Dalet, .Yod, .Nun, .Vav],
    [.Tsadi, .Resh, .He],
    [.He, .Het, .Zayin, .Yod, .Qof, .Tav, .Nun, .Vav],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Yod, .Vav, .Lamed, .Dalet, .He]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 39 ∧ verseTotal .Hebrew v0_166 = 2653 := ⟨rfl, rfl⟩

/-- Jeremiah 6:25 (Pym 39, 2215). -/
def v0_167 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tsadi, .Alef, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .Kaf, .Yod],
    [.Kaf, .Yod],
    [.Het, .Resh, .Bet],
    [.Lamed, .Alef, .Yod, .Bet],
    [.Mem, .Gimel, .Vav, .Resh],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 39 ∧ verseTotal .Hebrew v0_167 = 2215 := ⟨rfl, rfl⟩

/-- Jeremiah 6:26 (Pym 63, 4875). -/
def v0_168 : VerseOf .Hebrew := [
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Het, .Gimel, .Resh, .Yod],
    [.Shin, .Qof],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Shin, .Yod],
    [.Bet, .Alef, .Pe, .Resh],
    [.Alef, .Bet, .Lamed],
    [.Yod, .Het, .Yod, .Dalet],
    [.Ayin, .Shin, .Yod],
    [.Lamed, .KafFinal],
    [.Mem, .Samekh, .Pe, .Dalet],
    [.Tav, .Mem, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Yod, .Bet, .Alef],
    [.He, .Shin, .Dalet, .Dalet],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 63 ∧ verseTotal .Hebrew v0_168 = 4875 := ⟨rfl, rfl⟩

/-- Jeremiah 6:27 (Pym 32, 3011). -/
def v0_169 : VerseOf .Hebrew := [
    [.Bet, .Het, .Vav, .NunFinal],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Bet, .Ayin, .Mem, .Yod],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Vav, .Tav, .Dalet, .Ayin],
    [.Vav, .Bet, .Het, .Nun, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .MemFinal]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 32 ∧ verseTotal .Hebrew v0_169 = 3011 := ⟨rfl, rfl⟩

/-- Jeremiah 6:28 (Pym 42, 3152). -/
def v0_170 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .MemFinal],
    [.Samekh, .Resh, .Yod],
    [.Samekh, .Vav, .Resh, .Resh, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Yod],
    [.Resh, .Kaf, .Yod, .Lamed],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Bet, .Resh, .Zayin, .Lamed],
    [.Kaf, .Lamed, .MemFinal],
    [.Mem, .Shin, .Het, .Yod, .Tav, .Yod, .MemFinal],
    [.He, .Mem, .He]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 42 ∧ verseTotal .Hebrew v0_170 = 3152 := ⟨rfl, rfl⟩

/-- Jeremiah 6:29 (Pym 37, 3913). -/
def v0_171 : VerseOf .Hebrew := [
    [.Nun, .Het, .Resh],
    [.Mem, .Pe, .Het],
    [.Mem, .Alef, .Shin, .Tav, .MemFinal],
    [.Ayin, .Pe, .Resh, .Tav],
    [.Lamed, .Shin, .Vav, .Alef],
    [.Tsadi, .Resh, .PeFinal],
    [.Tsadi, .Resh, .Vav, .PeFinal],
    [.Vav, .Resh, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Qof, .Vav]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 37 ∧ verseTotal .Hebrew v0_171 = 3913 := ⟨rfl, rfl⟩

/-- Jeremiah 6:30 (Pym 26, 897). -/
def v0_172 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .PeFinal],
    [.Nun, .Mem, .Alef, .Samekh],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 26 ∧ verseTotal .Hebrew v0_172 = 897 := ⟨rfl, rfl⟩

/-- Jeremiah 7:1 (Pym 29, 1772). -/
def v0_173 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 29 ∧ verseTotal .Hebrew v0_173 = 1772 := ⟨rfl, rfl⟩

/-- Jeremiah 7:2 (Pym 80, 6101). -/
def v0_174 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 80 ∧ verseTotal .Hebrew v0_174 = 6101 := ⟨rfl, rfl⟩

/-- Jeremiah 7:3 (Pym 61, 3008). -/
def v0_175 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Shin, .Kaf, .Nun, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 61 ∧ verseTotal .Hebrew v0_175 = 3008 := ⟨rfl, rfl⟩

/-- Jeremiah 7:4 (Pym 51, 1992). -/
def v0_176 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Bet, .Tet, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Shin, .Qof, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .He]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 51 ∧ verseTotal .Hebrew v0_176 = 1992 := ⟨rfl, rfl⟩

/-- Jeremiah 7:5 (Pym 60, 4230). -/
def v0_177 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Yod, .Tet, .Yod, .Bet],
    [.Tav, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Resh, .Ayin, .He, .Vav]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 60 ∧ verseTotal .Hebrew v0_177 = 4230 := ⟨rfl, rfl⟩

/-- Jeremiah 7:6 (Pym 67, 4397). -/
def v0_178 : VerseOf .Hebrew := [
    [.Gimel, .Resh],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Qof, .Vav],
    [.Vav, .Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Pe, .Kaf, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Lamed, .Resh, .Ayin],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 67 ∧ verseTotal .Hebrew v0_178 = 4397 := ⟨rfl, rfl⟩

/-- Jeremiah 7:7 (Pym 51, 4107). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Mem, .NunFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 51 ∧ verseTotal .Hebrew v0_179 = 4107 := ⟨rfl, rfl⟩

/-- Jeremiah 7:8 (Pym 34, 2174). -/
def v0_180 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Shin, .Qof, .Resh],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Vav, .Ayin, .Yod, .Lamed]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 34 ∧ verseTotal .Hebrew v0_180 = 2174 := ⟨rfl, rfl⟩

/-- Jeremiah 7:9 (Pym 56, 3636). -/
def v0_181 : VerseOf .Hebrew := [
    [.He, .Gimel, .Nun, .Bet],
    [.Resh, .Tsadi, .Het],
    [.Vav, .Nun, .Alef, .PeFinal],
    [.Vav, .He, .Shin, .Bet, .Ayin],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Vav, .Qof, .Tet, .Resh],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Vav, .He, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 56 ∧ verseTotal .Hebrew v0_181 = 3636 := ⟨rfl, rfl⟩

/-- Jeremiah 7:10 (Pym 70, 6188). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Ayin, .Mem, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Nun, .Tsadi, .Lamed, .Nun, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 70 ∧ verseTotal .Hebrew v0_182 = 6188 := ⟨rfl, rfl⟩

/-- Jeremiah 7:11 (Pym 62, 4031). -/
def v0_183 : VerseOf .Hebrew := [
    [.He, .Mem, .Ayin, .Resh, .Tav],
    [.Pe, .Resh, .Tsadi, .Yod, .MemFinal],
    [.He, .Yod, .He],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Nun, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 62 ∧ verseTotal .Hebrew v0_183 = 4031 := ⟨rfl, rfl⟩

/-- Jeremiah 7:12 (Pym 73, 7200). -/
def v0_184 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .Vav],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Yod, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Ayin, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 73 ∧ verseTotal .Hebrew v0_184 = 7200 := ⟨rfl, rfl⟩

/-- Jeremiah 7:13 (Pym 77, 5675). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Ayin, .Shin, .Vav, .Tav, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Ayin, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Vav, .Alef, .Qof, .Resh, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .Yod, .Tav, .MemFinal]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 77 ∧ verseTotal .Hebrew v0_185 = 5675 := ⟨rfl, rfl⟩

/-- Jeremiah 7:14 (Pym 75, 7440). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Bet, .Vav],
    [.Vav, .Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Shin, .Lamed, .Vav]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 75 ∧ verseTotal .Hebrew v0_186 = 7440 := ⟨rfl, rfl⟩

/-- Jeremiah 7:15 (Pym 48, 4387). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Lamed, .Kaf, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Shin, .Lamed, .Kaf, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 48 ∧ verseTotal .Hebrew v0_187 = 4387 := ⟨rfl, rfl⟩

/-- Jeremiah 7:16 (Pym 60, 4805). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Alef],
    [.Bet, .Ayin, .Dalet, .MemFinal],
    [.Resh, .Nun, .He],
    [.Vav, .Tav, .Pe, .Lamed, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Pe, .Gimel, .Ayin],
    [.Bet, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .Nun, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 60 ∧ verseTotal .Hebrew v0_188 = 4805 := ⟨rfl, rfl⟩

/-- Jeremiah 7:17 (Pym 38, 2217). -/
def v0_189 : VerseOf .Hebrew := [
    [.He, .Alef, .Yod, .Nun, .KafFinal],
    [.Resh, .Alef, .He],
    [.Mem, .He],
    [.He, .Mem, .He],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 38 ∧ verseTotal .Hebrew v0_189 = 2217 := ⟨rfl, rfl⟩

/-- Jeremiah 7:18 (Pym 95, 6272). -/
def v0_190 : VerseOf .Hebrew := [
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .Qof, .Tet, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Bet, .Vav, .Tav],
    [.Mem, .Bet, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Shin],
    [.Vav, .He, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Vav, .Tav],
    [.Bet, .Tsadi, .Qof],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .KafFinal],
    [.Nun, .Samekh, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Kaf, .Ayin, .Samekh, .Nun, .Yod]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 95 ∧ verseTotal .Hebrew v0_190 = 6272 := ⟨rfl, rfl⟩

/-- Jeremiah 7:19 (Pym 38, 2378). -/
def v0_191 : VerseOf .Hebrew := [
    [.He, .Alef, .Tav, .Yod],
    [.He, .MemFinal],
    [.Mem, .Kaf, .Ayin, .Samekh, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Bet, .Shin, .Tav],
    [.Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 38 ∧ verseTotal .Hebrew v0_191 = 2378 := ⟨rfl, rfl⟩

/-- Jeremiah 7:20 (Pym 87, 4272). -/
def v0_192 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Pe, .Yod],
    [.Vav, .Het, .Mem, .Tav, .Yod],
    [.Nun, .Tav, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .TsadiFinal],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Resh, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Bet, .Ayin, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 87 ∧ verseTotal .Hebrew v0_192 = 4272 := ⟨rfl, rfl⟩

/-- Jeremiah 7:21 (Pym 49, 2852). -/
def v0_193 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Samekh, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.Zayin, .Bet, .Het, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Shin, .Resh]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 49 ∧ verseTotal .Hebrew v0_193 = 2852 := ⟨rfl, rfl⟩

/-- Jeremiah 7:22 (Pym 63, 3928). -/
def v0_194 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Zayin, .Bet, .Het]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 63 ∧ verseTotal .Hebrew v0_194 = 3928 := ⟨rfl, rfl⟩

/-- Jeremiah 7:23 (Pym 98, 6350). -/
def v0_195 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed, .Yod],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 98 ∧ verseTotal .Hebrew v0_195 = 6350 := ⟨rfl, rfl⟩

/-- Jeremiah 7:24 (Pym 60, 3673). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Tet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Mem, .Ayin, .Tsadi, .Vav, .Tav],
    [.Bet, .Shin, .Resh, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Resh, .Ayin],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Het, .Vav, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 60 ∧ verseTotal .Hebrew v0_196 = 3673 := ⟨rfl, rfl⟩

/-- Jeremiah 7:25 (Pym 75, 3997). -/
def v0_197 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 75 ∧ verseTotal .Hebrew v0_197 = 3997 := ⟨rfl, rfl⟩

/-- Jeremiah 7:26 (Pym 44, 3039). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Vav, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Tet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .MemFinal],
    [.Vav, .Yod, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Pe, .MemFinal],
    [.He, .Resh, .Ayin, .Vav],
    [.Mem, .Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 44 ∧ verseTotal .Hebrew v0_198 = 3039 := ⟨rfl, rfl⟩

/-- Jeremiah 7:27 (Pym 55, 2966). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .Vav, .Kaf, .He]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 55 ∧ verseTotal .Hebrew v0_199 = 2966 := ⟨rfl, rfl⟩

/-- Jeremiah 7:28 (Pym 71, 3401). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Zayin, .He],
    [.He, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Qof, .Het, .Vav],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Bet, .Dalet, .He],
    [.He, .Alef, .Mem, .Vav, .Nun, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.Mem, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 71 ∧ verseTotal .Hebrew v0_200 = 3401 := ⟨rfl, rfl⟩

/-- Jeremiah 7:29 (Pym 51, 3461). -/
def v0_201 : VerseOf .Hebrew := [
    [.Gimel, .Zayin, .Yod],
    [.Nun, .Zayin, .Resh, .KafFinal],
    [.Vav, .He, .Shin, .Lamed, .Yod, .Kaf, .Yod],
    [.Vav, .Shin, .Alef, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Yod, .MemFinal],
    [.Qof, .Yod, .Nun, .He],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Samekh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tet, .Shin],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Resh],
    [.Ayin, .Bet, .Resh, .Tav, .Vav]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 51 ∧ verseTotal .Hebrew v0_201 = 3461 := ⟨rfl, rfl⟩

/-- Jeremiah 7:30 (Pym 62, 3753). -/
def v0_202 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Nun, .Alef, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Vav],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .He, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Tet, .Mem, .Alef, .Vav]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 62 ∧ verseTotal .Hebrew v0_202 = 3753 := ⟨rfl, rfl⟩

/-- Jeremiah 7:31 (Pym 69, 6128). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Tav, .Pe, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Bet, .NunFinal],
    [.He, .Nun, .MemFinal],
    [.Lamed, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Lamed, .Tav, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Yod]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 69 ∧ verseTotal .Hebrew v0_203 = 6128 := ⟨rfl, rfl⟩

/-- Jeremiah 7:32 (Pym 73, 3636). -/
def v0_204 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.He, .Tav, .Pe, .Tav],
    [.Vav, .Gimel, .Yod, .Alef],
    [.Bet, .NunFinal],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Gimel, .Yod, .Alef],
    [.He, .He, .Resh, .Gimel, .He],
    [.Vav, .Qof, .Bet, .Resh, .Vav],
    [.Bet, .Tav, .Pe, .Tav],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Vav, .MemFinal]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 73 ∧ verseTotal .Hebrew v0_204 = 3636 := ⟨rfl, rfl⟩

/-- Jeremiah 7:33 (Pym 48, 2850). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Nun, .Bet, .Lamed, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .He, .Mem, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 48 ∧ verseTotal .Hebrew v0_205 = 2850 := ⟨rfl, rfl⟩

/-- Jeremiah 7:34 (Pym 70, 5278). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Mem, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Shin, .Mem, .Het, .He],
    [.Qof, .Vav, .Lamed],
    [.Het, .Tav, .NunFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Kaf, .Lamed, .He],
    [.Kaf, .Yod],
    [.Lamed, .Het, .Resh, .Bet, .He],
    [.Tav, .He, .Yod, .He],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 70 ∧ verseTotal .Hebrew v0_206 = 5278 := ⟨rfl, rfl⟩

/-- Jeremiah 8:1 (Pym 103, 7997). -/
def v0_207 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Shin, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Qof, .Bet, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 103 ∧ verseTotal .Hebrew v0_207 = 7997 := ⟨rfl, rfl⟩

/-- Jeremiah 8:2 (Pym 113, 7240). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tet, .Het, .Vav, .MemFinal],
    [.Lamed, .Shin, .Mem, .Shin],
    [.Vav, .Lamed, .Yod, .Resh, .Het],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet, .Vav, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Dalet, .Resh, .Shin, .Vav, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Bet, .Resh, .Vav],
    [.Lamed, .Dalet, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 113 ∧ verseTotal .Hebrew v0_208 = 7240 := ⟨rfl, rfl⟩

/-- Jeremiah 8:3 (Pym 84, 6816). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Het, .Resh],
    [.Mem, .Vav, .Tav],
    [.Mem, .Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Shin, .Pe, .Het, .He],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Het, .Tav, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 84 ∧ verseTotal .Hebrew v0_209 = 6816 := ⟨rfl, rfl⟩

/-- Jeremiah 8:4 (Pym 45, 2069). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Pe, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 45 ∧ verseTotal .Hebrew v0_210 = 2069 := ⟨rfl, rfl⟩

/-- Jeremiah 8:5 (Pym 49, 3671). -/
def v0_211 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Shin, .Vav, .Bet, .Bet, .He],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Shin, .Bet, .He],
    [.Nun, .Tsadi, .Het, .Tav],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Bet, .Tav, .Resh, .Mem, .Yod, .Tav],
    [.Mem, .Alef, .Nun, .Vav],
    [.Lamed, .Shin, .Vav, .Bet]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 49 ∧ verseTotal .Hebrew v0_211 = 3671 := ⟨rfl, rfl⟩

/-- Jeremiah 8:6 (Pym 73, 5716). -/
def v0_212 : VerseOf .Hebrew := [
    [.He, .Qof, .Shin, .Bet, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Lamed, .Vav, .Alef],
    [.Kaf, .NunFinal],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Ayin, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .Lamed, .He],
    [.Shin, .Bet],
    [.Bet, .Mem, .Resh, .Tsadi, .Vav, .Tav, .MemFinal],
    [.Kaf, .Samekh, .Vav, .Samekh],
    [.Shin, .Vav, .Tet, .PeFinal],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 73 ∧ verseTotal .Hebrew v0_212 = 5716 := ⟨rfl, rfl⟩

/-- Jeremiah 8:7 (Pym 66, 4347). -/
def v0_213 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Het, .Samekh, .Yod, .Dalet, .He],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .He],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod, .He],
    [.Vav, .Tav, .Resh],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Vav, .Ayin, .Gimel, .Vav, .Resh],
    [.Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tav],
    [.Bet, .Alef, .Nun, .He],
    [.Vav, .Ayin, .Mem, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 66 ∧ verseTotal .Hebrew v0_213 = 4347 := ⟨rfl, rfl⟩

/-- Jeremiah 8:8 (Pym 55, 4616). -/
def v0_214 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Alef, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Ayin, .Shin, .He],
    [.Ayin, .Tet],
    [.Shin, .Qof, .Resh],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 55 ∧ verseTotal .Hebrew v0_214 = 4616 := ⟨rfl, rfl⟩

/-- Jeremiah 8:9 (Pym 44, 1926). -/
def v0_215 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Shin, .Vav],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Het, .Tav, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.He, .Nun, .He],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Vav, .Het, .Kaf, .Mem, .Tav],
    [.Mem, .He],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 44 ∧ verseTotal .Hebrew v0_215 = 1926 := ⟨rfl, rfl⟩

/-- Jeremiah 8:10 (Pym 75, 5026). -/
def v0_216 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Shin, .Dalet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Yod, .Vav, .Resh, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Lamed, .He],
    [.Bet, .Tsadi, .Ayin],
    [.Bet, .Tsadi, .Ayin],
    [.Mem, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .He, .NunFinal],
    [.Kaf, .Lamed, .He],
    [.Ayin, .Shin, .He],
    [.Shin, .Qof, .Resh]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 75 ∧ verseTotal .Hebrew v0_216 = 5026 := ⟨rfl, rfl⟩

/-- Jeremiah 8:11 (Pym 41, 3478). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Pe, .Vav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Resh],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Ayin, .Lamed],
    [.Nun, .Qof, .Lamed, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 41 ∧ verseTotal .Hebrew v0_217 = 3478 := ⟨rfl, rfl⟩

/-- Jeremiah 8:12 (Pym 69, 4291). -/
def v0_218 : VerseOf .Hebrew := [
    [.He, .Bet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Ayin, .Shin, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Vav, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .He, .Kaf, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 69 ∧ verseTotal .Hebrew v0_218 = 4291 := ⟨rfl, rfl⟩

/-- Jeremiah 8:13 (Pym 62, 2901). -/
def v0_219 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .PeFinal],
    [.Alef, .Samekh, .Yod, .Pe, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Pe, .NunFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.Bet, .Tav, .Alef, .Nun, .He],
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.Nun, .Bet, .Lamed],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Ayin, .Bet, .Resh, .Vav, .MemFinal]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 62 ∧ verseTotal .Hebrew v0_219 = 2901 := ⟨rfl, rfl⟩

/-- Jeremiah 8:14 (Pym 81, 3378). -/
def v0_220 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.He, .Alef, .Samekh, .Pe, .Vav],
    [.Vav, .Nun, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Bet, .Tsadi, .Resh],
    [.Vav, .Nun, .Dalet, .Mem, .He],
    [.Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Dalet, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Qof, .Nun, .Vav],
    [.Mem, .Yod],
    [.Resh, .Alef, .Shin],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 81 ∧ verseTotal .Hebrew v0_220 = 3378 := ⟨rfl, rfl⟩

/-- Jeremiah 8:15 (Pym 30, 1969). -/
def v0_221 : VerseOf .Hebrew := [
    [.Qof, .Vav, .He],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Ayin, .Tav],
    [.Mem, .Resh, .Pe, .He],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Ayin, .Tav, .He]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 30 ∧ verseTotal .Hebrew v0_221 = 1969 := ⟨rfl, rfl⟩

/-- Jeremiah 8:16 (Pym 73, 4349). -/
def v0_222 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .NunFinal],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Nun, .Het, .Resh, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .Vav],
    [.Mem, .Qof, .Vav, .Lamed],
    [.Mem, .Tsadi, .He, .Lamed, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Resh, .Yod, .Vav],
    [.Resh, .Ayin, .Shin, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Bet, .Vav, .Alef, .Vav],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Vav, .Alef, .He],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Bet, .He]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 73 ∧ verseTotal .Hebrew v0_222 = 4349 := ⟨rfl, rfl⟩

/-- Jeremiah 8:17 (Pym 52, 3268). -/
def v0_223 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Shin, .Lamed, .Het],
    [.Bet, .Kaf, .MemFinal],
    [.Nun, .Het, .Shin, .Yod, .MemFinal],
    [.Tsadi, .Pe, .Ayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Het, .Shin],
    [.Vav, .Nun, .Shin, .Kaf, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 52 ∧ verseTotal .Hebrew v0_223 = 3268 := ⟨rfl, rfl⟩

/-- Jeremiah 8:18 (Pym 24, 856). -/
def v0_224 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Lamed, .Yod, .Gimel, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Gimel, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Bet, .Yod],
    [.Dalet, .Vav, .Yod]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 24 ∧ verseTotal .Hebrew v0_224 = 856 := ⟨rfl, rfl⟩

/-- Jeremiah 8:19 (Pym 75, 3564). -/
def v0_225 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Ayin, .Tav],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Het, .Qof, .Yod, .MemFinal],
    [.He, .Yod, .He, .Vav, .He],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .MemFinal],
    [.Mem, .Lamed, .Kaf, .He],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.He, .Kaf, .Ayin, .Samekh, .Vav, .Nun, .Yod],
    [.Bet, .Pe, .Samekh, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .He, .Bet, .Lamed, .Yod],
    [.Nun, .Kaf, .Resh]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 75 ∧ verseTotal .Hebrew v0_225 = 3564 := ⟨rfl, rfl⟩

/-- Jeremiah 8:20 (Pym 28, 1567). -/
def v0_226 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Kaf, .Lamed, .He],
    [.Qof, .Yod, .TsadiFinal],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .Vav, .Alef],
    [.Nun, .Vav, .Shin, .Ayin, .Nun, .Vav]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 28 ∧ verseTotal .Hebrew v0_226 = 1567 := ⟨rfl, rfl⟩

/-- Jeremiah 8:21 (Pym 31, 3680). -/
def v0_227 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Resh],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.He, .Shin, .Bet, .Resh, .Tav, .Yod],
    [.Qof, .Dalet, .Resh, .Tav, .Yod],
    [.Shin, .Mem, .He],
    [.He, .Het, .Zayin, .Qof, .Tav, .Nun, .Yod]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 31 ∧ verseTotal .Hebrew v0_227 = 3680 := ⟨rfl, rfl⟩

/-- Jeremiah 8:22 (Pym 43, 3027). -/
def v0_228 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Resh, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .MemFinal],
    [.Resh, .Pe, .Alef],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .Tav, .He],
    [.Alef, .Resh, .Kaf, .Tav],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 43 ∧ verseTotal .Hebrew v0_228 = 3027 := ⟨rfl, rfl⟩

/-- Jeremiah 8:23 (Pym 50, 2934). -/
def v0_229 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Qof, .Vav, .Resh],
    [.Dalet, .Mem, .Ayin, .He],
    [.Vav, .Alef, .Bet, .Kaf, .He],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Tav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 50 ∧ verseTotal .Hebrew v0_229 = 2934 := ⟨rfl, rfl⟩

/-- Jeremiah 9:1 (Pym 61, 3518). -/
def v0_230 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .Nun, .Nun, .Yod],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Lamed, .Vav, .NunFinal],
    [.Alef, .Resh, .Het, .Yod, .MemFinal],
    [.Vav, .Alef, .Ayin, .Zayin, .Bet, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .MemFinal],
    [.Mem, .Nun, .Alef, .Pe, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Resh, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 61 ∧ verseTotal .Hebrew v0_230 = 3518 := ⟨rfl, rfl⟩

/-- Jeremiah 9:2 (Pym 69, 4599). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Qof, .Shin, .Tav, .MemFinal],
    [.Shin, .Qof, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Alef, .Mem, .Vav, .Nun, .He],
    [.Gimel, .Bet, .Resh, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .Alef, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 69 ∧ verseTotal .Hebrew v0_231 = 4599 := ⟨rfl, rfl⟩

/-- Jeremiah 9:3 (Pym 54, 2904). -/
def v0_232 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Mem, .Resh, .Ayin, .He, .Vav],
    [.He, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Het],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Tet, .Het, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Het],
    [.Ayin, .Qof, .Vav, .Bet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Resh, .Ayin],
    [.Resh, .Kaf, .Yod, .Lamed],
    [.Yod, .He, .Lamed, .KafFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 54 ∧ verseTotal .Hebrew v0_232 = 2904 := ⟨rfl, rfl⟩

/-- Jeremiah 9:4 (Pym 48, 3236). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Bet, .Resh, .Ayin, .He, .Vav],
    [.Yod, .He, .Tav, .Lamed, .Vav],
    [.Vav, .Alef, .Mem, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Mem, .Dalet, .Vav],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Qof, .Resh],
    [.He, .Ayin, .Vav, .He],
    [.Nun, .Lamed, .Alef, .Vav]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 48 ∧ verseTotal .Hebrew v0_233 = 3236 := ⟨rfl, rfl⟩

/-- Jeremiah 9:5 (Pym 35, 2827). -/
def v0_234 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Tav, .KafFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Mem, .Resh, .Mem, .He],
    [.Bet, .Mem, .Resh, .Mem, .He],
    [.Mem, .Alef, .Nun, .Vav],
    [.Dalet, .Ayin, .Tav],
    [.Alef, .Vav, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 35 ∧ verseTotal .Hebrew v0_234 = 2827 := ⟨rfl, rfl⟩

/-- Jeremiah 9:6 (Pym 51, 3077). -/
def v0_235 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Nun, .Nun, .Yod],
    [.Tsadi, .Vav, .Resh, .Pe, .MemFinal],
    [.Vav, .Bet, .Het, .Nun, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .KafFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 51 ∧ verseTotal .Hebrew v0_235 = 3077 := ⟨rfl, rfl⟩

/-- Jeremiah 9:7 (Pym 50, 3595). -/
def v0_236 : VerseOf .Hebrew := [
    [.Het, .TsadiFinal],
    [.Shin, .Vav, .Het, .Tet],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Mem, .Resh, .Mem, .He],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Pe, .Yod, .Vav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Vav, .Bet, .Qof, .Resh, .Bet, .Vav],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Vav]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 50 ∧ verseTotal .Hebrew v0_236 = 3595 := ⟨rfl, rfl⟩

/-- Jeremiah 9:8 (Pym 44, 2572). -/
def v0_237 : VerseOf .Hebrew := [
    [.He, .Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Bet, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Zayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Qof, .MemFinal],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 44 ∧ verseTotal .Hebrew v0_237 = 2572 := ⟨rfl, rfl⟩

/-- Jeremiah 9:9 (Pym 86, 4612). -/
def v0_238 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Alef],
    [.Bet, .Kaf, .Yod],
    [.Vav, .Nun, .He, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .Alef, .Vav, .Tav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Qof, .Yod, .Nun, .He],
    [.Kaf, .Yod],
    [.Nun, .Tsadi, .Tav, .Vav],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Mem, .Qof, .Nun, .He],
    [.Mem, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Nun, .Dalet, .Dalet, .Vav],
    [.He, .Lamed, .Kaf, .Vav]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 86 ∧ verseTotal .Hebrew v0_238 = 4612 := ⟨rfl, rfl⟩

/-- Jeremiah 9:10 (Pym 52, 4585). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Tav, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav, .NunFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Yod, .Vav, .Shin, .Bet]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 52 ∧ verseTotal .Hebrew v0_239 = 4585 := ⟨rfl, rfl⟩

/-- Jeremiah 9:11 (Pym 69, 3838). -/
def v0_240 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Alef, .Bet, .Dalet, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Tsadi, .Tav, .He],
    [.Kaf, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Ayin, .Bet, .Resh]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 69 ∧ verseTotal .Hebrew v0_240 = 3838 := ⟨rfl, rfl⟩

/-- Jeremiah 9:12 (Pym 56, 4201). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Zayin, .Bet, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .He]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 56 ∧ verseTotal .Hebrew v0_241 = 4201 := ⟨rfl, rfl⟩

/-- Jeremiah 9:13 (Pym 41, 2921). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Resh, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Dalet, .Vav, .MemFinal],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 41 ∧ verseTotal .Hebrew v0_242 = 2921 := ⟨rfl, rfl⟩

/-- Jeremiah 9:14 (Pym 61, 3844). -/
def v0_243 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Alef, .Kaf, .Yod, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Ayin, .Nun, .He],
    [.Vav, .He, .Shin, .Qof, .Yod, .Tav, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Resh, .Alef, .Shin]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 61 ∧ verseTotal .Hebrew v0_243 = 3844 := ⟨rfl, rfl⟩

/-- Jeremiah 9:15 (Pym 60, 4446). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Tsadi, .Vav, .Tav, .Yod, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 60 ∧ verseTotal .Hebrew v0_244 = 4446 := ⟨rfl, rfl⟩

/-- Jeremiah 9:16 (Pym 62, 4115). -/
def v0_245 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Tav, .Bet, .Vav, .Nun, .Nun, .Vav],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Mem, .Qof, .Vav, .Nun, .Nun, .Vav, .Tav],
    [.Vav, .Tav, .Bet, .Vav, .Alef, .Yod, .Nun, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Het, .Kaf, .Mem, .Vav, .Tav],
    [.Shin, .Lamed, .Het, .Vav],
    [.Vav, .Tav, .Bet, .Vav, .Alef, .Nun, .He]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 62 ∧ verseTotal .Hebrew v0_245 = 4115 := ⟨rfl, rfl⟩

/-- Jeremiah 9:17 (Pym 51, 3193). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .He, .Resh, .Nun, .He],
    [.Vav, .Tav, .Shin, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Nun, .He, .Yod],
    [.Vav, .Tav, .Resh, .Dalet, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Dalet, .Mem, .Ayin, .He],
    [.Vav, .Ayin, .Pe, .Ayin, .Pe, .Yod, .Nun, .Vav],
    [.Yod, .Zayin, .Lamed, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 51 ∧ verseTotal .Hebrew v0_246 = 3193 := ⟨rfl, rfl⟩

/-- Jeremiah 9:18 (Pym 59, 3424). -/
def v0_247 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Nun, .He, .Yod],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Yod, .KafFinal],
    [.Shin, .Dalet, .Dalet, .Nun, .Vav],
    [.Bet, .Shin, .Nun, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 59 ∧ verseTotal .Hebrew v0_247 = 3424 := ⟨rfl, rfl⟩

/-- Jeremiah 9:19 (Pym 62, 3947). -/
def v0_248 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Nun, .He],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Qof, .Het],
    [.Alef, .Zayin, .Nun, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Pe, .Yod, .Vav],
    [.Vav, .Lamed, .Mem, .Dalet, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Nun, .He, .Yod],
    [.Vav, .Alef, .Shin, .He],
    [.Resh, .Ayin, .Vav, .Tav, .He],
    [.Qof, .Yod, .Nun, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 62 ∧ verseTotal .Hebrew v0_248 = 3947 := ⟨rfl, rfl⟩

/-- Jeremiah 9:20 (Pym 54, 3378). -/
def v0_249 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .He],
    [.Mem, .Vav, .Tav],
    [.Bet, .Het, .Lamed, .Vav, .Nun, .Yod, .Nun, .Vav],
    [.Bet, .Alef],
    [.Bet, .Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Mem, .Resh, .Het, .Bet, .Vav, .Tav]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 54 ∧ verseTotal .Hebrew v0_249 = 3378 := ⟨rfl, rfl⟩

/-- Jeremiah 9:21 (Pym 61, 2967). -/
def v0_250 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Kaf, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Pe, .Lamed, .He],
    [.Nun, .Bet, .Lamed, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Kaf, .Dalet, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Kaf, .Ayin, .Mem, .Yod, .Resh],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.He, .Qof, .Tsadi, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Alef, .Samekh, .PeFinal]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 61 ∧ verseTotal .Hebrew v0_250 = 2967 := ⟨rfl, rfl⟩

/-- Jeremiah 9:22 (Pym 61, 4353). -/
def v0_251 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Tav, .He, .Lamed, .Lamed],
    [.Het, .Kaf, .MemFinal],
    [.Bet, .Het, .Kaf, .Mem, .Tav, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Tav, .He, .Lamed, .Lamed],
    [.He, .Gimel, .Bet, .Vav, .Resh],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Tav, .He, .Lamed, .Lamed],
    [.Ayin, .Shin, .Yod, .Resh],
    [.Bet, .Ayin, .Shin, .Resh, .Vav]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 61 ∧ verseTotal .Hebrew v0_251 = 4353 := ⟨rfl, rfl⟩

/-- Jeremiah 9:23 (Pym 77, 4592). -/
def v0_252 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Yod, .Tav, .He, .Lamed, .Lamed],
    [.He, .Mem, .Tav, .He, .Lamed, .Lamed],
    [.He, .Shin, .Kaf, .Lamed],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Vav, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Lamed, .He],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 77 ∧ verseTotal .Hebrew v0_252 = 4592 := ⟨rfl, rfl⟩

/-- Jeremiah 9:24 (Pym 36, 1463). -/
def v0_253 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Bet, .Ayin, .Resh, .Lamed, .He]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 36 ∧ verseTotal .Hebrew v0_253 = 1463 := ⟨rfl, rfl⟩

/-- Jeremiah 9:25 (Pym 94, 4260). -/
def v0_254 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Qof, .Tsadi, .Vav, .Tsadi, .Yod],
    [.Pe, .Alef, .He],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Resh, .Lamed, .Yod],
    [.Lamed, .Bet]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 94 ∧ verseTotal .Hebrew v0_254 = 4260 := ⟨rfl, rfl⟩

/-- Jeremiah 10:1 (Pym 33, 2884). -/
def v0_255 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 33 ∧ verseTotal .Hebrew v0_255 = 2884 := ⟨rfl, rfl⟩

/-- Jeremiah 10:2 (Pym 58, 3823). -/
def v0_256 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .Mem, .Dalet, .Vav],
    [.Vav, .Mem, .Alef, .Tav, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Het, .Tav, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .He, .Mem, .He]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 58 ∧ verseTotal .Hebrew v0_256 = 3823 := ⟨rfl, rfl⟩

/-- Jeremiah 10:3 (Pym 44, 3047). -/
def v0_257 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Qof, .Vav, .Tav],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .TsadiFinal],
    [.Mem, .Yod, .Ayin, .Resh],
    [.Kaf, .Resh, .Tav, .Vav],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Het, .Resh, .Shin],
    [.Bet, .Mem, .Ayin, .Tsadi, .Dalet]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 44 ∧ verseTotal .Hebrew v0_257 = 3047 := ⟨rfl, rfl⟩

/-- Jeremiah 10:4 (Pym 42, 2013). -/
def v0_258 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Zayin, .He, .Bet],
    [.Yod, .Yod, .Pe, .He, .Vav],
    [.Bet, .Mem, .Samekh, .Mem, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Qof, .Bet, .Vav, .Tav],
    [.Yod, .Het, .Zayin, .Qof, .Vav, .MemFinal],
    [.Vav, .Lamed, .Vav, .Alef],
    [.Yod, .Pe, .Yod, .Qof]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 42 ∧ verseTotal .Hebrew v0_258 = 2013 := ⟨rfl, rfl⟩

/-- Jeremiah 10:5 (Pym 70, 4052). -/
def v0_259 : VerseOf .Hebrew := [
    [.Kaf, .Tav, .Mem, .Resh],
    [.Mem, .Qof, .Shin, .He],
    [.He, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Nun, .Shin, .Vav, .Alef],
    [.Yod, .Nun, .Shin, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Ayin, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Yod, .Tet, .Yod, .Bet],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 70 ∧ verseTotal .Hebrew v0_259 = 4052 := ⟨rfl, rfl⟩

/-- Jeremiah 10:6 (Pym 33, 1289). -/
def v0_260 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Tav, .He],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed],
    [.Shin, .Mem, .KafFinal],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .He]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 33 ∧ verseTotal .Hebrew v0_260 = 1289 := ⟨rfl, rfl⟩

/-- Jeremiah 10:7 (Pym 56, 1967). -/
def v0_261 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .KafFinal],
    [.Yod, .Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Het, .Kaf, .Mem, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .MemFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Vav, .KafFinal]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 56 ∧ verseTotal .Hebrew v0_261 = 1967 := ⟨rfl, rfl⟩

/-- Jeremiah 10:8 (Pym 30, 1402). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Het, .Tav],
    [.Yod, .Bet, .Ayin, .Resh, .Vav],
    [.Vav, .Yod, .Kaf, .Samekh, .Lamed, .Vav],
    [.Mem, .Vav, .Samekh, .Resh],
    [.He, .Bet, .Lamed, .Yod, .MemFinal],
    [.Ayin, .TsadiFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 30 ∧ verseTotal .Hebrew v0_262 = 1402 := ⟨rfl, rfl⟩

/-- Jeremiah 10:9 (Pym 68, 5473). -/
def v0_263 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Resh, .Qof, .Ayin],
    [.Mem, .Tav, .Resh, .Shin, .Yod, .Shin],
    [.Yod, .Vav, .Bet, .Alef],
    [.Vav, .Zayin, .He, .Bet],
    [.Mem, .Alef, .Vav, .Pe, .Zayin],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Resh, .Shin],
    [.Vav, .Yod, .Dalet, .Yod],
    [.Tsadi, .Vav, .Resh, .PeFinal],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Lamed, .Bet, .Vav, .Shin, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 68 ∧ verseTotal .Hebrew v0_263 = 5473 := ⟨rfl, rfl⟩

/-- Jeremiah 10:10 (Pym 61, 2834). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Mem, .Tav],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Qof, .Tsadi, .Pe, .Vav],
    [.Tav, .Resh, .Ayin, .Shin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Zayin, .Ayin, .Mem, .Vav]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 61 ∧ verseTotal .Hebrew v0_264 = 2834 := ⟨rfl, rfl⟩

/-- Jeremiah 10:11 (Pym 60, 3322). -/
def v0_265 : VerseOf .Hebrew := [
    [.Kaf, .Dalet, .Nun, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .He, .Vav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Shin, .Mem, .Yod, .Alef],
    [.Vav, .Alef, .Resh, .Qof, .Alef],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Mem, .Alef, .Resh, .Ayin, .Alef],
    [.Vav, .Mem, .NunFinal],
    [.Tav, .Het, .Vav, .Tav],
    [.Shin, .Mem, .Yod, .Alef],
    [.Alef, .Lamed, .He]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 60 ∧ verseTotal .Hebrew v0_265 = 3322 := ⟨rfl, rfl⟩

/-- Jeremiah 10:12 (Pym 38, 3056). -/
def v0_266 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Kaf, .Het, .Vav],
    [.Mem, .Kaf, .Yod, .NunFinal],
    [.Tav, .Bet, .Lamed],
    [.Bet, .Het, .Kaf, .Mem, .Tav, .Vav],
    [.Vav, .Bet, .Tav, .Bet, .Vav, .Nun, .Tav, .Vav],
    [.Nun, .Tet, .He],
    [.Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 38 ∧ verseTotal .Hebrew v0_266 = 3056 := ⟨rfl, rfl⟩

/-- Jeremiah 10:13 (Pym 63, 4683). -/
def v0_267 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Tav, .Tav, .Vav],
    [.He, .Mem, .Vav, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .He],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Resh, .Qof, .Yod, .MemFinal],
    [.Lamed, .Mem, .Tet, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Resh, .Vav, .Het],
    [.Mem, .Alef, .Tsadi, .Resh, .Tav, .Yod, .Vav]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 63 ∧ verseTotal .Hebrew v0_267 = 4683 := ⟨rfl, rfl⟩

/-- Jeremiah 10:14 (Pym 44, 2943). -/
def v0_268 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Ayin, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .Dalet, .Ayin, .Tav],
    [.He, .Bet, .Yod, .Shin],
    [.Kaf, .Lamed],
    [.Tsadi, .Vav, .Resh, .PeFinal],
    [.Mem, .Pe, .Samekh, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Resh],
    [.Nun, .Samekh, .Kaf, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Vav, .Het],
    [.Bet, .MemFinal]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 44 ∧ verseTotal .Hebrew v0_268 = 2943 := ⟨rfl, rfl⟩

/-- Jeremiah 10:15 (Pym 29, 2611). -/
def v0_269 : VerseOf .Hebrew := [
    [.He, .Bet, .Lamed],
    [.He, .Mem, .He],
    [.Mem, .Ayin, .Shin, .He],
    [.Tav, .Ayin, .Tav, .Ayin, .Yod, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Yod, .Alef, .Bet, .Dalet, .Vav]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 29 ∧ verseTotal .Hebrew v0_269 = 2611 := ⟨rfl, rfl⟩

/-- Jeremiah 10:16 (Pym 51, 3033). -/
def v0_270 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Kaf, .Alef, .Lamed, .He],
    [.Het, .Lamed, .Qof],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.He, .Kaf, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Bet, .Tet],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 51 ∧ verseTotal .Hebrew v0_270 = 3033 := ⟨rfl, rfl⟩

/-- Jeremiah 10:17 (Pym 23, 2102). -/
def v0_271 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Pe, .Yod],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .Tav, .KafFinal],
    [.Yod, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 23 ∧ verseTotal .Hebrew v0_271 = 2102 := ⟨rfl, rfl⟩

/-- Jeremiah 10:18 (Pym 57, 3402). -/
def v0_272 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Qof, .Vav, .Lamed, .Ayin],
    [.Alef, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .He, .Tsadi, .Resh, .Vav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 57 ∧ verseTotal .Hebrew v0_272 = 3402 := ⟨rfl, rfl⟩

/-- Jeremiah 10:19 (Pym 41, 2395). -/
def v0_273 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod],
    [.Lamed, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Resh, .Yod],
    [.Nun, .Het, .Lamed, .He],
    [.Mem, .Kaf, .Tav, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .KafFinal],
    [.Zayin, .He],
    [.Het, .Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Alef, .Nun, .Vav]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 41 ∧ verseTotal .Hebrew v0_273 = 2395 := ⟨rfl, rfl⟩

/-- Jeremiah 10:20 (Pym 57, 3109). -/
def v0_274 : VerseOf .Hebrew := [
    [.Alef, .He, .Lamed, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Yod, .Tav, .Resh, .Yod],
    [.Nun, .Tav, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Tsadi, .Alef, .Nun, .Yod],
    [.Vav, .Alef, .Yod, .Nun, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Nun, .Tet, .He],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .He, .Lamed, .Yod],
    [.Vav, .Mem, .Qof, .Yod, .MemFinal],
    [.Yod, .Resh, .Yod, .Ayin, .Vav, .Tav, .Yod]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 57 ∧ verseTotal .Hebrew v0_274 = 3109 := ⟨rfl, rfl⟩

/-- Jeremiah 10:21 (Pym 51, 3276). -/
def v0_275 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Bet, .Ayin, .Resh, .Vav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Shin, .Kaf, .Yod, .Lamed, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Resh, .Ayin, .Yod, .Tav, .MemFinal],
    [.Nun, .Pe, .Vav, .Tsadi, .He]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 51 ∧ verseTotal .Hebrew v0_275 = 3276 := ⟨rfl, rfl⟩

/-- Jeremiah 10:22 (Pym 56, 3939). -/
def v0_276 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Shin, .Mem, .Vav, .Ayin, .He],
    [.He, .Nun, .He],
    [.Bet, .Alef, .He],
    [.Vav, .Resh, .Ayin, .Shin],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Mem, .Mem, .He],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Tav, .Nun, .Yod, .MemFinal]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 56 ∧ verseTotal .Hebrew v0_276 = 3939 := ⟨rfl, rfl⟩

/-- Jeremiah 10:23 (Pym 41, 1975). -/
def v0_277 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Lamed, .Alef],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Lamed, .KafFinal],
    [.Vav, .He, .Kaf, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Tsadi, .Ayin, .Dalet, .Vav]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 41 ∧ verseTotal .Hebrew v0_277 = 1975 := ⟨rfl, rfl⟩

/-- Jeremiah 10:24 (Pym 30, 1651). -/
def v0_278 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Resh, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .KafFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed],
    [.Bet, .Alef, .Pe, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Mem, .Ayin, .Tet, .Nun, .Yod]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 30 ∧ verseTotal .Hebrew v0_278 = 1651 := ⟨rfl, rfl⟩

/-- Jeremiah 10:25 (Pym 81, 5455). -/
def v0_279 : VerseOf .Hebrew := [
    [.Shin, .Pe, .KafFinal],
    [.Het, .Mem, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Alef, .Kaf, .Lamed, .He, .Vav],
    [.Vav, .Yod, .Kaf, .Lamed, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Nun, .Vav, .He, .Vav],
    [.He, .Shin, .Mem, .Vav]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 81 ∧ verseTotal .Hebrew v0_279 = 5455 := ⟨rfl, rfl⟩

/-- Jeremiah 11:1 (Pym 29, 1772). -/
def v0_280 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 29 ∧ verseTotal .Hebrew v0_280 = 1772 := ⟨rfl, rfl⟩

/-- Jeremiah 11:2 (Pym 48, 4101). -/
def v0_281 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Dalet, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 48 ∧ verseTotal .Hebrew v0_281 = 4101 := ⟨rfl, rfl⟩

/-- Jeremiah 11:3 (Pym 60, 4934). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Resh, .Vav, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 60 ∧ verseTotal .Hebrew v0_282 = 4934 := ⟨rfl, rfl⟩

/-- Jeremiah 11:4 (Pym 115, 7952). -/
def v0_283 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Kaf, .Vav, .Resh],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 115 ∧ verseTotal .Hebrew v0_283 = 7952 := ⟨rfl, rfl⟩

/-- Jeremiah 11:5 (Pym 74, 5517). -/
def v0_284 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Vav, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Ayin, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .NunFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 74 ∧ verseTotal .Hebrew v0_284 = 5517 := ⟨rfl, rfl⟩

/-- Jeremiah 11:6 (Pym 83, 6395). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 83 ∧ verseTotal .Hebrew v0_285 = 6395 := ⟨rfl, rfl⟩

/-- Jeremiah 11:7 (Pym 72, 4259). -/
def v0_286 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Ayin, .Dalet],
    [.He, .Ayin, .Dalet, .Tav, .Yod],
    [.Bet, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Ayin, .Lamed, .Vav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Vav, .He, .Ayin, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed, .Yod]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 72 ∧ verseTotal .Hebrew v0_286 = 4259 := ⟨rfl, rfl⟩

/-- Jeremiah 11:8 (Pym 86, 6965). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Tet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Resh, .Yod, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Resh, .Ayin],
    [.Vav, .Alef, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Vav]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 86 ∧ verseTotal .Hebrew v0_287 = 6965 := ⟨rfl, rfl⟩

/-- Jeremiah 11:9 (Pym 40, 2364). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Qof, .Shin, .Resh],
    [.Bet, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 40 ∧ verseTotal .Hebrew v0_288 = 2364 := ⟨rfl, rfl⟩

/-- Jeremiah 11:10 (Pym 108, 9173). -/
def v0_289 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Nun, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Alef, .Nun, .Vav],
    [.Lamed, .Shin, .Mem, .Vav, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Vav, .He, .Mem, .He],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .MemFinal],
    [.He, .Pe, .Resh, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 108 ∧ verseTotal .Hebrew v0_289 = 9173 := ⟨rfl, rfl⟩

/-- Jeremiah 11:11 (Pym 66, 2945). -/
def v0_290 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 66 ∧ verseTotal .Hebrew v0_290 = 2945 := ⟨rfl, rfl⟩

/-- Jeremiah 11:12 (Pym 74, 4699). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Shin, .Yod, .Ayin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.Resh, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 74 ∧ verseTotal .Hebrew v0_291 = 4699 := ⟨rfl, rfl⟩

/-- Jeremiah 11:13 (Pym 66, 5212). -/
def v0_292 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Ayin, .Resh, .Yod, .KafFinal],
    [.He, .Yod, .Vav],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Samekh, .Pe, .Resh],
    [.Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Shin, .Mem, .Tav, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Lamed, .Bet, .Shin, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Lamed, .Qof, .Tet, .Resh],
    [.Lamed, .Bet, .Ayin, .Lamed]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 66 ∧ verseTotal .Hebrew v0_292 = 5212 := ⟨rfl, rfl⟩

/-- Jeremiah 11:14 (Pym 65, 5422). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Alef],
    [.Bet, .Ayin, .Dalet, .MemFinal],
    [.Resh, .Nun, .He],
    [.Vav, .Tav, .Pe, .Lamed, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .Nun, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Ayin, .Tav],
    [.Qof, .Resh, .Alef, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Ayin, .Dalet],
    [.Resh, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 65 ∧ verseTotal .Hebrew v0_293 = 5422 := ⟨rfl, rfl⟩

/-- Jeremiah 11:15 (Pym 60, 4697). -/
def v0_294 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Lamed, .Yod, .Dalet, .Yod, .Dalet, .Yod],
    [.Bet, .Bet, .Yod, .Tav, .Yod],
    [.Ayin, .Shin, .Vav, .Tav, .He],
    [.He, .Mem, .Zayin, .Mem, .Tav, .He],
    [.He, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Bet, .Shin, .Resh],
    [.Qof, .Dalet, .Shin],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .Tav, .Kaf, .Yod],
    [.Alef, .Zayin],
    [.Tav, .Ayin, .Lamed, .Zayin, .Yod]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 60 ∧ verseTotal .Hebrew v0_294 = 4697 := ⟨rfl, rfl⟩

/-- Jeremiah 11:16 (Pym 60, 4423). -/
def v0_295 : VerseOf .Hebrew := [
    [.Zayin, .Yod, .Tav],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Yod, .Pe, .He],
    [.Pe, .Resh, .Yod],
    [.Tav, .Alef, .Resh],
    [.Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.He, .Mem, .Vav, .Lamed, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.He, .Tsadi, .Yod, .Tav],
    [.Alef, .Shin],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Resh, .Ayin, .Vav],
    [.Dalet, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 60 ∧ verseTotal .Hebrew v0_295 = 4423 := ⟨rfl, rfl⟩

/-- Jeremiah 11:17 (Pym 77, 5513). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Nun, .Vav, .Tet, .Ayin],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Resh, .Ayin, .He],
    [.Bet, .Gimel, .Lamed, .Lamed],
    [.Resh, .Ayin, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .He, .Kaf, .Ayin, .Samekh, .Nun, .Yod],
    [.Lamed, .Qof, .Tet, .Resh],
    [.Lamed, .Bet, .Ayin, .Lamed]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 77 ∧ verseTotal .Hebrew v0_296 = 5513 := ⟨rfl, rfl⟩

/-- Jeremiah 11:18 (Pym 33, 1182). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Dalet, .Ayin, .He],
    [.Alef, .Zayin],
    [.He, .Resh, .Alef, .Yod, .Tav, .Nun, .Yod],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 33 ∧ verseTotal .Hebrew v0_297 = 1182 := ⟨rfl, rfl⟩

/-- Jeremiah 11:19 (Pym 85, 5222). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Kaf, .Kaf, .Bet, .Shin],
    [.Alef, .Lamed, .Vav, .PeFinal],
    [.Yod, .Vav, .Bet, .Lamed],
    [.Lamed, .Tet, .Bet, .Vav, .Het],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Het, .Shin, .Bet, .Vav],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Nun, .Shin, .Het, .Yod, .Tav, .He],
    [.Ayin, .TsadiFinal],
    [.Bet, .Lamed, .Het, .Mem, .Vav],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .Nun, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 85 ∧ verseTotal .Hebrew v0_298 = 5222 := ⟨rfl, rfl⟩

/-- Jeremiah 11:20 (Pym 56, 3747). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Pe, .Tet],
    [.Tsadi, .Dalet, .Qof],
    [.Bet, .Het, .NunFinal],
    [.Kaf, .Lamed, .Yod, .Vav, .Tav],
    [.Vav, .Lamed, .Bet],
    [.Alef, .Resh, .Alef, .He],
    [.Nun, .Qof, .Mem, .Tav, .KafFinal],
    [.Mem, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Resh, .Yod, .Bet, .Yod]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 56 ∧ verseTotal .Hebrew v0_299 = 3747 := ⟨rfl, rfl⟩

/-- Jeremiah 11:21 (Pym 65, 5205). -/
def v0_300 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .Nun, .Tav, .Vav, .Tav],
    [.He, .Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Bet, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav],
    [.Bet, .Yod, .Dalet, .Nun, .Vav]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 65 ∧ verseTotal .Hebrew v0_300 = 5205 := ⟨rfl, rfl⟩

/-- Jeremiah 11:22 (Pym 65, 3640). -/
def v0_301 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Nun, .Nun, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Yod, .Mem, .Tav, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Mem, .Tav, .Vav],
    [.Bet, .Resh, .Ayin, .Bet]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 65 ∧ verseTotal .Hebrew v0_301 = 3640 := ⟨rfl, rfl⟩

/-- Jeremiah 11:23 (Pym 43, 4454). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Yod, .Alef],
    [.Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Shin, .Nun, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 43 ∧ verseTotal .Hebrew v0_302 = 4454 := ⟨rfl, rfl⟩

/-- Jeremiah 12:1 (Pym 65, 3585). -/
def v0_303 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Yod, .Bet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .KafFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Dalet, .Resh, .KafFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tsadi, .Lamed, .Het, .He],
    [.Shin, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Bet, .Gimel, .Dalet]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 65 ∧ verseTotal .Hebrew v0_303 = 3585 := ⟨rfl, rfl⟩

/-- Jeremiah 12:2 (Pym 49, 3925). -/
def v0_304 : VerseOf .Hebrew := [
    [.Nun, .Tet, .Ayin, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Shin, .Resh, .Shin, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Gimel, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Pe, .Resh, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Alef, .Tav, .He],
    [.Bet, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .Resh, .Het, .Vav, .Qof],
    [.Mem, .Kaf, .Lamed, .Yod, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 49 ∧ verseTotal .Hebrew v0_304 = 3925 := ⟨rfl, rfl⟩

/-- Jeremiah 12:3 (Pym 57, 4086). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .Nun, .Yod],
    [.Tav, .Resh, .Alef, .Nun, .Yod],
    [.Vav, .Bet, .Het, .Nun, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.He, .Tav, .Qof, .MemFinal],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Tet, .Bet, .Het, .He],
    [.Vav, .He, .Qof, .Dalet, .Shin, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Gimel, .He]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 57 ∧ verseTotal .Hebrew v0_305 = 4086 := ⟨rfl, rfl⟩

/-- Jeremiah 12:4 (Pym 71, 6116). -/
def v0_306 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Tav, .Alef, .Bet, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Shin, .Bet],
    [.Kaf, .Lamed],
    [.He, .Shin, .Dalet, .He],
    [.Yod, .Yod, .Bet, .Shin],
    [.Mem, .Resh, .Ayin, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .He],
    [.Samekh, .Pe, .Tav, .He],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Vav, .Ayin, .Vav, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Alef, .Het, .Resh, .Yod, .Tav, .Nun, .Vav]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 71 ∧ verseTotal .Hebrew v0_306 = 6116 := ⟨rfl, rfl⟩

/-- Jeremiah 12:5 (Pym 70, 5363). -/
def v0_307 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Resh, .Tsadi, .Tav, .He],
    [.Vav, .Yod, .Lamed, .Alef, .Vav, .KafFinal],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Tav, .Tav, .Het, .Resh, .He],
    [.Alef, .Tav],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Vav, .Tet, .Het],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Gimel, .Alef, .Vav, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 70 ∧ verseTotal .Hebrew v0_307 = 5363 := ⟨rfl, rfl⟩

/-- Jeremiah 12:6 (Pym 68, 2703). -/
def v0_308 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .KafFinal],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Qof, .Resh, .Alef, .Vav],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Mem, .NunFinal],
    [.Bet, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Tet, .Vav, .Bet, .Vav, .Tav]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 68 ∧ verseTotal .Hebrew v0_308 = 2703 := ⟨rfl, rfl⟩

/-- Jeremiah 12:7 (Pym 46, 5235). -/
def v0_309 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Yod],
    [.Nun, .Tet, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Dalet, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Kaf, .PeFinal],
    [.Alef, .Yod, .Bet, .Yod, .He]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 46 ∧ verseTotal .Hebrew v0_309 = 5235 := ⟨rfl, rfl⟩

/-- Jeremiah 12:8 (Pym 42, 3170). -/
def v0_310 : VerseOf .Hebrew := [
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Yod],
    [.Nun, .Het, .Lamed, .Tav, .Yod],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Bet, .Yod, .Ayin, .Resh],
    [.Nun, .Tav, .Nun, .He],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Qof, .Vav, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Shin, .Nun, .Alef, .Tav, .Yod, .He]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 42 ∧ verseTotal .Hebrew v0_310 = 3170 := ⟨rfl, rfl⟩

/-- Jeremiah 12:9 (Pym 52, 2575). -/
def v0_311 : VerseOf .Hebrew := [
    [.He, .Ayin, .Yod, .Tet],
    [.Tsadi, .Bet, .Vav, .Ayin],
    [.Nun, .Het, .Lamed, .Tav, .Yod],
    [.Lamed, .Yod],
    [.He, .Ayin, .Yod, .Tet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Kaf, .Vav],
    [.Alef, .Samekh, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.He, .Tav, .Yod, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 52 ∧ verseTotal .Hebrew v0_311 = 2575 := ⟨rfl, rfl⟩

/-- Jeremiah 12:10 (Pym 51, 5201). -/
def v0_312 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Shin, .Het, .Tav, .Vav],
    [.Kaf, .Resh, .Mem, .Yod],
    [.Bet, .Samekh, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Tav, .Yod],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Tav],
    [.Het, .Mem, .Dalet, .Tav, .Yod],
    [.Lamed, .Mem, .Dalet, .Bet, .Resh],
    [.Shin, .Mem, .Mem, .He]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 51 ∧ verseTotal .Hebrew v0_312 = 5201 := ⟨rfl, rfl⟩

/-- Jeremiah 12:11 (Pym 43, 2908). -/
def v0_313 : VerseOf .Hebrew := [
    [.Shin, .Mem, .He],
    [.Lamed, .Shin, .Mem, .Mem, .He],
    [.Alef, .Bet, .Lamed, .He],
    [.Ayin, .Lamed, .Yod],
    [.Shin, .Mem, .Mem, .He],
    [.Nun, .Shin, .Mem, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 43 ∧ verseTotal .Hebrew v0_313 = 2908 := ⟨rfl, rfl⟩

/-- Jeremiah 12:12 (Pym 65, 3663). -/
def v0_314 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Shin, .Pe, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Vav],
    [.Shin, .Dalet, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Resh, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Kaf, .Lamed, .He],
    [.Mem, .Qof, .Tsadi, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 65 ∧ verseTotal .Hebrew v0_314 = 3663 := ⟨rfl, rfl⟩

/-- Jeremiah 12:13 (Pym 52, 2883). -/
def v0_315 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Qof, .Tsadi, .Yod, .MemFinal],
    [.Qof, .Tsadi, .Resh, .Vav],
    [.Nun, .Het, .Lamed, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Lamed, .Vav],
    [.Vav, .Bet, .Shin, .Vav],
    [.Mem, .Tav, .Bet, .Vav, .Alef, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 52 ∧ verseTotal .Hebrew v0_315 = 2883 := ⟨rfl, rfl⟩

/-- Jeremiah 12:14 (Pym 90, 7479). -/
def v0_316 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Shin, .Kaf, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.He, .Nun, .Gimel, .Ayin, .Yod, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Het, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .Shin, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav, .Vav, .Shin],
    [.Mem, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 90 ∧ verseTotal .Hebrew v0_316 = 7479 := ⟨rfl, rfl⟩

/-- Jeremiah 12:15 (Pym 52, 4707). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Nun, .Tav, .Shin, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Shin, .Vav, .Bet],
    [.Vav, .Resh, .Het, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Nun, .Het, .Lamed, .Tav, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 52 ∧ verseTotal .Hebrew v0_317 = 4707 := ⟨rfl, rfl⟩

/-- Jeremiah 12:16 (Pym 72, 4084). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Mem, .Dalet],
    [.Yod, .Lamed, .Mem, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .He, .Shin, .Bet, .Ayin],
    [.Bet, .Shin, .Mem, .Yod],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .He, .Shin, .Bet, .Ayin],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Vav, .Nun, .Bet, .Nun, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 72 ∧ verseTotal .Hebrew v0_318 = 4084 := ⟨rfl, rfl⟩

/-- Jeremiah 12:17 (Pym 41, 2998). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Nun, .Tav, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Tav, .Vav, .Shin],
    [.Vav, .Alef, .Bet, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 41 ∧ verseTotal .Hebrew v0_319 = 2998 := ⟨rfl, rfl⟩

/-- Jeremiah 13:1 (Pym 56, 3969). -/
def v0_320 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Qof, .Nun, .Yod, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Zayin, .Vav, .Resh],
    [.Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Alef, .He, .Vav]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 56 ∧ verseTotal .Hebrew v0_320 = 3969 := ⟨rfl, rfl⟩

/-- Jeremiah 13:2 (Pym 30, 1981). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Zayin, .Vav, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Tav, .Nun, .Yod]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 30 ∧ verseTotal .Hebrew v0_321 = 1981 := ⟨rfl, rfl⟩

/-- Jeremiah 13:3 (Pym 22, 1335). -/
def v0_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 22 ∧ verseTotal .Hebrew v0_322 = 1335 := ⟨rfl, rfl⟩

/-- Jeremiah 13:4 (Pym 53, 4680). -/
def v0_323 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Alef, .Tav],
    [.He, .Alef, .Zayin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Qof, .Nun, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .KafFinal],
    [.Vav, .Qof, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Pe, .Resh, .Tav, .He],
    [.Vav, .Tet, .Mem, .Nun, .He, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Nun, .Qof, .Yod, .Qof],
    [.He, .Samekh, .Lamed, .Ayin]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 53 ∧ verseTotal .Hebrew v0_323 = 4680 := ⟨rfl, rfl⟩

/-- Jeremiah 13:5 (Pym 30, 1921). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tet, .Mem, .Nun, .He, .Vav],
    [.Bet, .Pe, .Resh, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .Yod]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 30 ∧ verseTotal .Hebrew v0_324 = 1921 := ⟨rfl, rfl⟩

/-- Jeremiah 13:6 (Pym 65, 4444). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Pe, .Resh, .Tav, .He],
    [.Vav, .Qof, .Het],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Zayin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .KafFinal],
    [.Lamed, .Tet, .Mem, .Nun, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 65 ∧ verseTotal .Hebrew v0_325 = 4444 := ⟨rfl, rfl⟩

/-- Jeremiah 13:7 (Pym 65, 4706). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .KafFinal],
    [.Pe, .Resh, .Tav, .He],
    [.Vav, .Alef, .Het, .Pe, .Resh],
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Alef, .Zayin, .Vav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tet, .Mem, .Nun, .Tav, .Yod, .Vav],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Shin, .Het, .Tav],
    [.He, .Alef, .Zayin, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Lamed, .Het],
    [.Lamed, .Kaf, .Lamed]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 65 ∧ verseTotal .Hebrew v0_326 = 4706 := ⟨rfl, rfl⟩

/-- Jeremiah 13:8 (Pym 18, 575). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 18 ∧ verseTotal .Hebrew v0_327 = 575 := ⟨rfl, rfl⟩

/-- Jeremiah 13:9 (Pym 44, 2807). -/
def v0_328 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .He],
    [.Alef, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Resh, .Bet]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 44 ∧ verseTotal .Hebrew v0_328 = 2807 := ⟨rfl, rfl⟩

/-- Jeremiah 13:10 (Pym 100, 5950). -/
def v0_329 : VerseOf .Hebrew := [
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Resh, .Ayin],
    [.He, .Mem, .Alef, .Nun, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Vav, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Shin, .Resh, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .MemFinal],
    [.Vav, .Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Zayin, .Vav, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Lamed, .Het],
    [.Lamed, .Kaf, .Lamed]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 100 ∧ verseTotal .Hebrew v0_329 = 5950 := ⟨rfl, rfl⟩

/-- Jeremiah 13:11 (Pym 101, 7833). -/
def v0_330 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Qof],
    [.He, .Alef, .Zayin, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Tav, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Kaf, .NunFinal],
    [.He, .Dalet, .Bet, .Qof, .Tav, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Shin, .MemFinal],
    [.Vav, .Lamed, .Tav, .He, .Lamed, .He],
    [.Vav, .Lamed, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 101 ∧ verseTotal .Hebrew v0_330 = 7833 := ⟨rfl, rfl⟩

/-- Jeremiah 13:12 (Pym 81, 3395). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Nun, .Bet, .Lamed],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Yod, .Dalet, .Ayin],
    [.Lamed, .Alef],
    [.Nun, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Nun, .Bet, .Lamed],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Yod, .Yod, .NunFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 81 ∧ verseTotal .Hebrew v0_331 = 3395 := ⟨rfl, rfl⟩

/-- Jeremiah 13:13 (Pym 107, 6886). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Shin, .Kaf, .Resh, .Vav, .NunFinal]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 107 ∧ verseTotal .Hebrew v0_332 = 6886 := ⟨rfl, rfl⟩

/-- Jeremiah 13:14 (Pym 67, 3038). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .He, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Alef, .Het, .Mem, .Vav, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Vav, .Samekh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Resh, .Het, .MemFinal],
    [.Mem, .He, .Shin, .Het, .Yod, .Tav, .MemFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 67 ∧ verseTotal .Hebrew v0_333 = 3038 := ⟨rfl, rfl⟩

/-- Jeremiah 13:15 (Pym 27, 1210). -/
def v0_334 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Bet, .He, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 27 ∧ verseTotal .Hebrew v0_334 = 1210 := ⟨rfl, rfl⟩

/-- Jeremiah 13:16 (Pym 80, 5969). -/
def v0_335 : VerseOf .Hebrew := [
    [.Tav, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Het, .Shin, .KafFinal],
    [.Vav, .Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Tav, .Nun, .Gimel, .Pe, .Vav],
    [.Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Nun, .Shin, .PeFinal],
    [.Vav, .Qof, .Vav, .Yod, .Tav, .MemFinal],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Vav, .Shin, .Mem, .He],
    [.Lamed, .Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Yod, .Shin, .Yod, .Tav],
    [.Lamed, .Ayin, .Resh, .Pe, .Lamed]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 80 ∧ verseTotal .Hebrew v0_335 = 5969 := ⟨rfl, rfl⟩

/-- Jeremiah 13:17 (Pym 66, 4902). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav, .He],
    [.Bet, .Mem, .Samekh, .Tav, .Resh, .Yod, .MemFinal],
    [.Tav, .Bet, .Kaf, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Gimel, .Vav, .He],
    [.Vav, .Dalet, .Mem, .Ayin],
    [.Tav, .Dalet, .Mem, .Ayin],
    [.Vav, .Tav, .Resh, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Dalet, .Mem, .Ayin, .He],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Bet, .He],
    [.Ayin, .Dalet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 66 ∧ verseTotal .Hebrew v0_336 = 4902 := ⟨rfl, rfl⟩

/-- Jeremiah 13:18 (Pym 48, 4437). -/
def v0_337 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Gimel, .Bet, .Yod, .Resh, .He],
    [.He, .Shin, .Pe, .Yod, .Lamed, .Vav],
    [.Shin, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Mem, .Resh, .Alef, .Shin, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 48 ∧ verseTotal .Hebrew v0_337 = 4437 := ⟨rfl, rfl⟩

/-- Jeremiah 13:19 (Pym 40, 2551). -/
def v0_338 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Yod],
    [.He, .Nun, .Gimel, .Bet],
    [.Samekh, .Gimel, .Resh, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Pe, .Tav, .Het],
    [.He, .Gimel, .Lamed, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Lamed, .He],
    [.He, .Gimel, .Lamed, .Tav],
    [.Shin, .Lamed, .Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 40 ∧ verseTotal .Hebrew v0_338 = 2551 := ⟨rfl, rfl⟩

/-- Jeremiah 13:20 (Pym 44, 3139). -/
def v0_339 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Resh, .Alef, .Yod],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Alef, .Yod, .He],
    [.He, .Ayin, .Dalet, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 44 ∧ verseTotal .Hebrew v0_339 = 3139 := ⟨rfl, rfl⟩

/-- Jeremiah 13:21 (Pym 64, 4184). -/
def v0_340 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Alef, .Mem, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Mem, .Dalet, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Lamed, .Resh, .Alef, .Shin],
    [.He, .Lamed, .Vav, .Alef],
    [.Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Yod, .Alef, .Het, .Zayin, .Vav, .KafFinal],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Shin, .Tav],
    [.Lamed, .Dalet, .He]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 64 ∧ verseTotal .Hebrew v0_340 = 4184 := ⟨rfl, rfl⟩

/-- Jeremiah 13:22 (Pym 51, 2431). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh, .Yod],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Qof, .Resh, .Alef, .Nun, .Yod],
    [.Alef, .Lamed, .He],
    [.Bet, .Resh, .Bet],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Nun, .Gimel, .Lamed, .Vav],
    [.Shin, .Vav, .Lamed, .Yod, .KafFinal],
    [.Nun, .Het, .Mem, .Samekh, .Vav],
    [.Ayin, .Qof, .Bet, .Yod, .KafFinal]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 51 ∧ verseTotal .Hebrew v0_341 = 2431 := ⟨rfl, rfl⟩

/-- Jeremiah 13:23 (Pym 48, 3233). -/
def v0_342 : VerseOf .Hebrew := [
    [.He, .Yod, .He, .Pe, .KafFinal],
    [.Kaf, .Vav, .Shin, .Yod],
    [.Ayin, .Vav, .Resh, .Vav],
    [.Vav, .Nun, .Mem, .Resh],
    [.Het, .Bet, .Resh, .Bet, .Resh, .Tav, .Yod, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Yod, .Tet, .Yod, .Bet],
    [.Lamed, .Mem, .Dalet, .Yod],
    [.He, .Resh, .Ayin]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 48 ∧ verseTotal .Hebrew v0_342 = 3233 := ⟨rfl, rfl⟩

/-- Jeremiah 13:24 (Pym 21, 1415). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Pe, .Yod, .Tsadi, .MemFinal],
    [.Kaf, .Qof, .Shin],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Lamed, .Resh, .Vav, .Het],
    [.Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 21 ∧ verseTotal .Hebrew v0_343 = 1415 := ⟨rfl, rfl⟩

/-- Jeremiah 13:25 (Pym 46, 4086). -/
def v0_344 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Gimel, .Vav, .Resh, .Lamed, .KafFinal],
    [.Mem, .Nun, .Tav],
    [.Mem, .Dalet, .Yod, .KafFinal],
    [.Mem, .Alef, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Het, .Tav],
    [.Alef, .Vav, .Tav, .Yod],
    [.Vav, .Tav, .Bet, .Tet, .Het, .Yod],
    [.Bet, .Shin, .Qof, .Resh]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 46 ∧ verseTotal .Hebrew v0_344 = 4086 := ⟨rfl, rfl⟩

/-- Jeremiah 13:26 (Pym 32, 2002). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Het, .Shin, .Pe, .Tav, .Yod],
    [.Shin, .Vav, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Nun, .Resh, .Alef, .He],
    [.Qof, .Lamed, .Vav, .Nun, .KafFinal]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 32 ∧ verseTotal .Hebrew v0_345 = 2002 := ⟨rfl, rfl⟩

/-- Jeremiah 13:27 (Pym 71, 5788). -/
def v0_346 : VerseOf .Hebrew := [
    [.Nun, .Alef, .Pe, .Yod, .KafFinal],
    [.Vav, .Mem, .Tsadi, .He, .Lamed, .Vav, .Tav, .Yod, .KafFinal],
    [.Zayin, .Mem, .Tav],
    [.Zayin, .Nun, .Vav, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Bet, .Shin, .Dalet, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .KafFinal],
    [.Alef, .Vav, .Yod],
    [.Lamed, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Tet, .He, .Resh, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Tav, .Yod],
    [.Ayin, .Dalet]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 71 ∧ verseTotal .Hebrew v0_346 = 5788 := ⟨rfl, rfl⟩

/-- Jeremiah 14:1 (Pym 33, 2074). -/
def v0_347 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 33 ∧ verseTotal .Hebrew v0_347 = 2074 := ⟨rfl, rfl⟩

/-- Jeremiah 14:2 (Pym 43, 2998). -/
def v0_348 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Lamed, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .He],
    [.Alef, .Mem, .Lamed, .Lamed, .Vav],
    [.Qof, .Dalet, .Resh, .Vav],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tsadi, .Vav, .Het, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Lamed, .Tav, .He]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 43 ∧ verseTotal .Hebrew v0_348 = 2998 := ⟨rfl, rfl⟩

/-- Jeremiah 14:3 (Pym 69, 3392). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Resh, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Het, .Vav],
    [.Tsadi, .Ayin, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Kaf, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Yod, .Qof, .MemFinal],
    [.Bet, .Shin, .Vav],
    [.Vav, .He, .Kaf, .Lamed, .Mem, .Vav],
    [.Vav, .Het, .Pe, .Vav],
    [.Resh, .Alef, .Shin, .MemFinal]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 69 ∧ verseTotal .Hebrew v0_349 = 3392 := ⟨rfl, rfl⟩

/-- Jeremiah 14:4 (Pym 42, 2679). -/
def v0_350 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Het, .Tav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Gimel, .Shin, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Shin, .Vav],
    [.Alef, .Kaf, .Resh, .Yod, .MemFinal],
    [.Het, .Pe, .Vav],
    [.Resh, .Alef, .Shin, .MemFinal]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 42 ∧ verseTotal .Hebrew v0_350 = 2679 := ⟨rfl, rfl⟩

/-- Jeremiah 14:5 (Pym 31, 1351). -/
def v0_351 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Yod, .Lamed, .Tav],
    [.Bet, .Shin, .Dalet, .He],
    [.Yod, .Lamed, .Dalet, .He],
    [.Vav, .Ayin, .Zayin, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Dalet, .Shin, .Alef]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 31 ∧ verseTotal .Hebrew v0_351 = 1351 := ⟨rfl, rfl⟩

/-- Jeremiah 14:6 (Pym 45, 2812). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Resh, .Alef, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Yod, .MemFinal],
    [.Shin, .Alef, .Pe, .Vav],
    [.Resh, .Vav, .Het],
    [.Kaf, .Tav, .Nun, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Shin, .Bet]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 45 ∧ verseTotal .Hebrew v0_352 = 2812 := ⟨rfl, rfl⟩

/-- Jeremiah 14:7 (Pym 48, 2544). -/
def v0_353 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Vav, .Nun, .Yod, .Nun, .Vav],
    [.Ayin, .Nun, .Vav],
    [.Bet, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Vav],
    [.Mem, .Shin, .Vav, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Het, .Tet, .Alef, .Nun, .Vav]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 48 ∧ verseTotal .Hebrew v0_353 = 2544 := ⟨rfl, rfl⟩

/-- Jeremiah 14:8 (Pym 47, 3317). -/
def v0_354 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Vav, .Shin, .Yod, .Ayin, .Vav],
    [.Bet, .Ayin, .Tav],
    [.Tsadi, .Resh, .He],
    [.Lamed, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.Kaf, .Gimel, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Alef, .Resh, .Het],
    [.Nun, .Tet, .He],
    [.Lamed, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 47 ∧ verseTotal .Hebrew v0_354 = 3317 := ⟨rfl, rfl⟩

/-- Jeremiah 14:9 (Pym 66, 3900). -/
def v0_355 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Nun, .Dalet, .He, .MemFinal],
    [.Kaf, .Gimel, .Bet, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .Qof, .Resh, .Bet, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Mem, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Nun, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Tav, .Nun, .Het, .Nun, .Vav]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 66 ∧ verseTotal .Hebrew v0_355 = 3900 := ⟨rfl, rfl⟩

/-- Jeremiah 14:10 (Pym 68, 3271). -/
def v0_356 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .NunFinal],
    [.Alef, .He, .Bet, .Vav],
    [.Lamed, .Nun, .Vav, .Ayin],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Shin, .Kaf, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Resh, .Tsadi, .MemFinal],
    [.Ayin, .Tav, .He],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Het, .Tet, .Alef, .Tav, .MemFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 68 ∧ verseTotal .Hebrew v0_356 = 3271 := ⟨rfl, rfl⟩

/-- Jeremiah 14:11 (Pym 33, 1555). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Tet, .Vav, .Bet, .He]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 33 ∧ verseTotal .Hebrew v0_357 = 1555 := ⟨rfl, rfl⟩

/-- Jeremiah 14:12 (Pym 71, 3604). -/
def v0_358 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Mem, .Vav],
    [.Alef, .Yod, .Nun, .Nun, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Resh, .Nun, .Tav, .MemFinal],
    [.Vav, .Kaf, .Yod],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .He],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Alef, .Yod, .Nun, .Nun, .Yod],
    [.Resh, .Tsadi, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Kaf, .Lamed, .He],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 71 ∧ verseTotal .Hebrew v0_358 = 3604 := ⟨rfl, rfl⟩

/-- Jeremiah 14:13 (Pym 77, 3753). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Vav],
    [.Het, .Resh, .Bet],
    [.Vav, .Resh, .Ayin, .Bet],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Mem, .Tav],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 77 ∧ verseTotal .Hebrew v0_359 = 3753 := ⟨rfl, rfl⟩

/-- Jeremiah 14:14 (Pym 98, 6395). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Qof, .Resh],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Shin, .Qof, .Resh],
    [.Vav, .Qof, .Samekh, .MemFinal],
    [.Vav, .Alef, .Lamed, .Vav, .Lamed],
    [.Vav, .Tav, .Resh, .Mem, .Vav, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Mem, .He],
    [.Mem, .Tav, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 98 ∧ verseTotal .Hebrew v0_360 = 6395 := ⟨rfl, rfl⟩

/-- Jeremiah 14:15 (Pym 95, 4659). -/
def v0_361 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Vav, .Resh, .Ayin, .Bet],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Yod, .Tav, .Mem, .Vav],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .He, .Mem, .He]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 95 ∧ verseTotal .Hebrew v0_361 = 4659 := ⟨rfl, rfl⟩

/-- Jeremiah 14:16 (Pym 102, 6743). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Mem, .Shin, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Bet],
    [.Vav, .He, .Het, .Resh, .Bet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Bet, .Resh],
    [.Lamed, .He, .Mem, .He],
    [.He, .Mem, .He],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Shin, .Pe, .Kaf, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 102 ∧ verseTotal .Hebrew v0_362 = 6743 := ⟨rfl, rfl⟩

/-- Jeremiah 14:17 (Pym 84, 5698). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Tav, .Resh, .Dalet, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Dalet, .Mem, .Ayin, .He],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Dalet, .Mem, .Yod, .Nun, .He],
    [.Kaf, .Yod],
    [.Shin, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Nun, .Shin, .Bet, .Resh, .He],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Kaf, .He],
    [.Nun, .Het, .Lamed, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 84 ∧ verseTotal .Hebrew v0_363 = 5698 := ⟨rfl, rfl⟩

/-- Jeremiah 14:18 (Pym 75, 3735). -/
def v0_364 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Tav, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .He, .Nun, .He],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Alef, .Tav, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Tav, .Het, .Lamed, .Vav, .Alef, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Nun, .Bet, .Yod, .Alef],
    [.Gimel, .MemFinal],
    [.Kaf, .He, .NunFinal],
    [.Samekh, .Het, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 75 ∧ verseTotal .Hebrew v0_364 = 3735 := ⟨rfl, rfl⟩

/-- Jeremiah 14:19 (Pym 82, 4851). -/
def v0_365 : VerseOf .Hebrew := [
    [.He, .Mem, .Alef, .Samekh],
    [.Mem, .Alef, .Samekh, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .MemFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Ayin, .Lamed, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.He, .Kaf, .Yod, .Tav, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Resh, .Pe, .Alef],
    [.Qof, .Vav, .He],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Lamed, .Ayin, .Tav],
    [.Mem, .Resh, .Pe, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Ayin, .Tav, .He]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 82 ∧ verseTotal .Hebrew v0_365 = 4851 := ⟨rfl, rfl⟩

/-- Jeremiah 14:20 (Pym 33, 1547). -/
def v0_366 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Shin, .Ayin, .Nun, .Vav],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 33 ∧ verseTotal .Hebrew v0_366 = 1547 := ⟨rfl, rfl⟩

/-- Jeremiah 14:21 (Pym 44, 3795). -/
def v0_367 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Nun, .Alef, .TsadiFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Nun, .Bet, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Resh],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.Alef, .Tav, .Nun, .Vav]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 44 ∧ verseTotal .Hebrew v0_367 = 3795 := ⟨rfl, rfl⟩

/-- Jeremiah 14:22 (Pym 78, 4525). -/
def v0_368 : VerseOf .Hebrew := [
    [.He, .Yod, .Shin],
    [.Bet, .He, .Bet, .Lamed, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Gimel, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Tav, .Nun, .Vav],
    [.Resh, .Bet, .Bet, .Yod, .MemFinal],
    [.He, .Lamed, .Alef],
    [.Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Qof, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 78 ∧ verseTotal .Hebrew v0_368 = 4525 := ⟨rfl, rfl⟩

/-- Jeremiah 15:1 (Pym 60, 2782). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Shin, .He],
    [.Vav, .Shin, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Shin, .Lamed, .Het],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 60 ∧ verseTotal .Hebrew v0_369 = 2782 := ⟨rfl, rfl⟩

/-- Jeremiah 15:2 (Pym 87, 6338). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Nun, .He],
    [.Nun, .Tsadi, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Het, .Resh, .Bet],
    [.Lamed, .Het, .Resh, .Bet],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Resh, .Ayin, .Bet],
    [.Lamed, .Resh, .Ayin, .Bet],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Shin, .Bet, .Yod],
    [.Lamed, .Shin, .Bet, .Yod]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 87 ∧ verseTotal .Hebrew v0_370 = 6338 := ⟨rfl, rfl⟩

/-- Jeremiah 15:3 (Pym 84, 6395). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Lamed, .He, .Resh, .Gimel],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Lamed, .Samekh, .Het, .Bet],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .He, .Mem, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .He, .Shin, .Het, .Yod, .Tav]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 84 ∧ verseTotal .Hebrew v0_371 = 6395 := ⟨rfl, rfl⟩

/-- Jeremiah 15:4 (Pym 64, 4278). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Lamed, .Zayin, .Vav, .Ayin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Gimel, .Lamed, .Lamed],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .NunFinal],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 64 ∧ verseTotal .Hebrew v0_372 = 4278 := ⟨rfl, rfl⟩

/-- Jeremiah 15:5 (Pym 44, 2203). -/
def v0_373 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Yod, .Het, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Mem, .Yod],
    [.Yod, .Nun, .Vav, .Dalet],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .Yod],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Lamed, .Shin, .Alef, .Lamed],
    [.Lamed, .Shin, .Lamed, .MemFinal],
    [.Lamed, .KafFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 44 ∧ verseTotal .Hebrew v0_373 = 2203 := ⟨rfl, rfl⟩

/-- Jeremiah 15:6 (Pym 53, 4283). -/
def v0_374 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Nun, .Tet, .Shin, .Tav],
    [.Alef, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Het, .Vav, .Resh],
    [.Tav, .Lamed, .Kaf, .Yod],
    [.Vav, .Alef, .Tet],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Shin, .Het, .Yod, .Tav, .KafFinal],
    [.Nun, .Lamed, .Alef, .Yod, .Tav, .Yod],
    [.He, .Nun, .Het, .MemFinal]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 53 ∧ verseTotal .Hebrew v0_374 = 4283 := ⟨rfl, rfl⟩

/-- Jeremiah 15:7 (Pym 47, 3748). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Zayin, .Resh, .MemFinal],
    [.Bet, .Mem, .Zayin, .Resh, .He],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Kaf, .Lamed, .Tav, .Yod],
    [.Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Vav, .Alef],
    [.Shin, .Bet, .Vav]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 47 ∧ verseTotal .Hebrew v0_375 = 3748 := ⟨rfl, rfl⟩

/-- Jeremiah 15:8 (Pym 67, 4352). -/
def v0_376 : VerseOf .Hebrew := [
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .Mem, .Nun, .Tav, .Vav],
    [.Mem, .Het, .Vav, .Lamed],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .MemFinal],
    [.Bet, .Het, .Vav, .Resh],
    [.Shin, .Dalet, .Dalet],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.He, .Pe, .Lamed, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Bet, .He, .Lamed, .Vav, .Tav]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 67 ∧ verseTotal .Hebrew v0_376 = 4352 := ⟨rfl, rfl⟩

/-- Jeremiah 15:9 (Pym 76, 4950). -/
def v0_377 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Lamed, .Lamed, .He],
    [.Yod, .Lamed, .Dalet, .Tav],
    [.He, .Shin, .Bet, .Ayin, .He],
    [.Nun, .Pe, .Het, .He],
    [.Nun, .Pe, .Shin, .He],
    [.Bet, .Alef, .He],
    [.Shin, .Mem, .Shin, .He],
    [.Bet, .Ayin, .Dalet],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Bet, .Vav, .Shin, .He],
    [.Vav, .Het, .Pe, .Resh, .He],
    [.Vav, .Shin, .Alef, .Resh, .Yod, .Tav, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 76 ∧ verseTotal .Hebrew v0_377 = 4950 := ⟨rfl, rfl⟩

/-- Jeremiah 15:10 (Pym 62, 3485). -/
def v0_378 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod],
    [.Lamed, .Yod],
    [.Alef, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Lamed, .Dalet, .Tav, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Resh, .Yod, .Bet],
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Vav],
    [.Bet, .Yod],
    [.Kaf, .Lamed, .He],
    [.Mem, .Qof, .Lamed, .Lamed, .Vav, .Nun, .Yod]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 62 ∧ verseTotal .Hebrew v0_378 = 3485 := ⟨rfl, rfl⟩

/-- Jeremiah 15:11 (Pym 52, 3919). -/
def v0_379 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Resh, .Vav, .Tav, .KafFinal],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Alef, .MemFinal],
    [.Lamed, .Vav, .Alef],
    [.He, .Pe, .Gimel, .Ayin, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Bet, .Ayin, .Tav],
    [.Resh, .Ayin, .He],
    [.Vav, .Bet, .Ayin, .Tav],
    [.Tsadi, .Resh, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Bet]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 52 ∧ verseTotal .Hebrew v0_379 = 3919 := ⟨rfl, rfl⟩

/-- Jeremiah 15:12 (Pym 22, 1793). -/
def v0_380 : VerseOf .Hebrew := [
    [.He, .Yod, .Resh, .Ayin],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Nun, .Het, .Shin, .Tav]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 22 ∧ verseTotal .Hebrew v0_380 = 1793 := ⟨rfl, rfl⟩

/-- Jeremiah 15:13 (Pym 47, 2229). -/
def v0_381 : VerseOf .Hebrew := [
    [.Het, .Yod, .Lamed, .KafFinal],
    [.Vav, .Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Bet, .Zayin],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Alef],
    [.Bet, .Mem, .Het, .Yod, .Resh],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 47 ∧ verseTotal .Hebrew v0_381 = 2229 := ⟨rfl, rfl⟩

/-- Jeremiah 15:14 (Pym 45, 3166). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Shin],
    [.Qof, .Dalet, .Het, .He],
    [.Bet, .Alef, .Pe, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Tav, .Vav, .Qof, .Dalet]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 45 ∧ verseTotal .Hebrew v0_382 = 3166 := ⟨rfl, rfl⟩

/-- Jeremiah 15:15 (Pym 62, 4187). -/
def v0_383 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh, .Nun, .Yod],
    [.Vav, .Pe, .Qof, .Dalet, .Nun, .Yod],
    [.Vav, .He, .Nun, .Qof, .MemFinal],
    [.Lamed, .Yod],
    [.Mem, .Resh, .Dalet, .Pe, .Yod],
    [.Alef, .Lamed],
    [.Lamed, .Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .KafFinal],
    [.Tav, .Qof, .Het, .Nun, .Yod],
    [.Dalet, .Ayin],
    [.Shin, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Het, .Resh, .Pe, .He]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 62 ∧ verseTotal .Hebrew v0_383 = 4187 := ⟨rfl, rfl⟩

/-- Jeremiah 15:16 (Pym 66, 3763). -/
def v0_384 : VerseOf .Hebrew := [
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Lamed, .Yod],
    [.Lamed, .Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Shin, .Mem, .Het, .Tav],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 66 ∧ verseTotal .Hebrew v0_384 = 3763 := ⟨rfl, rfl⟩

/-- Jeremiah 15:17 (Pym 48, 3061). -/
def v0_385 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Samekh, .Vav, .Dalet],
    [.Mem, .Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Ayin, .Lamed, .Zayin],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Dalet, .Dalet],
    [.Yod, .Shin, .Bet, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Zayin, .Ayin, .MemFinal],
    [.Mem, .Lamed, .Alef, .Tav, .Nun, .Yod]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 48 ∧ verseTotal .Hebrew v0_385 = 3061 := ⟨rfl, rfl⟩

/-- Jeremiah 15:18 (Pym 57, 2341). -/
def v0_386 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.He, .Yod, .He],
    [.Kaf, .Alef, .Bet, .Yod],
    [.Nun, .Tsadi, .Het],
    [.Vav, .Mem, .Kaf, .Tav, .Yod],
    [.Alef, .Nun, .Vav, .Shin, .He],
    [.Mem, .Alef, .Nun, .He],
    [.He, .Resh, .Pe, .Alef],
    [.He, .Yod, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Kaf, .Zayin, .Bet],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Alef, .Mem, .Nun, .Vav]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 57 ∧ verseTotal .Hebrew v0_386 = 2341 := ⟨rfl, rfl⟩

/-- Jeremiah 15:19 (Pym 81, 5337). -/
def v0_387 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Vav, .Bet],
    [.Vav, .Alef, .Shin, .Yod, .Bet, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef],
    [.Yod, .Qof, .Resh],
    [.Mem, .Zayin, .Vav, .Lamed, .Lamed],
    [.Kaf, .Pe, .Yod],
    [.Tav, .He, .Yod, .He],
    [.Yod, .Shin, .Bet, .Vav],
    [.He, .Mem, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 81 ∧ verseTotal .Hebrew v0_387 = 5337 := ⟨rfl, rfl⟩

/-- Jeremiah 15:20 (Pym 75, 4209). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Het, .Vav, .Mem, .Tav],
    [.Nun, .Het, .Shin, .Tav],
    [.Bet, .Tsadi, .Vav, .Resh, .He],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin, .KafFinal],
    [.Vav, .Lamed, .He, .Tsadi, .Yod, .Lamed, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 75 ∧ verseTotal .Hebrew v0_388 = 4209 := ⟨rfl, rfl⟩

/-- Jeremiah 15:21 (Pym 28, 2005). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod, .KafFinal],
    [.Mem, .Yod, .Dalet],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Pe, .Dalet, .Tav, .Yod, .KafFinal],
    [.Mem, .Kaf, .PeFinal],
    [.Ayin, .Resh, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 28 ∧ verseTotal .Hebrew v0_389 = 2005 := ⟨rfl, rfl⟩

/-- Jeremiah 16:1 (Pym 18, 575). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 18 ∧ verseTotal .Hebrew v0_390 = 575 := ⟨rfl, rfl⟩

/-- Jeremiah 16:2 (Pym 36, 1784). -/
def v0_391 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 36 ∧ verseTotal .Hebrew v0_391 = 1784 := ⟨rfl, rfl⟩

/-- Jeremiah 16:3 (Pym 85, 4740). -/
def v0_392 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Bet, .Nun, .Vav, .Tav],
    [.He, .Yod, .Lamed, .Vav, .Dalet, .Yod, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Mem, .Tav, .MemFinal],
    [.He, .Yod, .Lamed, .Dalet, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.He, .Mem, .Vav, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 85 ∧ verseTotal .Hebrew v0_392 = 4740 := ⟨rfl, rfl⟩

/-- Jeremiah 16:4 (Pym 96, 5430). -/
def v0_393 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Vav, .Tav, .Yod],
    [.Tav, .Het, .Lamed, .Alef, .Yod, .MemFinal],
    [.Yod, .Mem, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Bet, .Resh, .Vav],
    [.Lamed, .Dalet, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Vav, .Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .He, .Mem, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 96 ∧ verseTotal .Hebrew v0_393 = 5430 := ⟨rfl, rfl⟩

/-- Jeremiah 16:5 (Pym 89, 5908). -/
def v0_394 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Mem, .Resh, .Zayin, .Het],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Lamed, .KafFinal],
    [.Lamed, .Samekh, .Pe, .Vav, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Nun, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Samekh, .Pe, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Vav, .Mem, .Yod],
    [.Mem, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Het, .Mem, .Yod, .MemFinal]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 89 ∧ verseTotal .Hebrew v0_394 = 5908 := ⟨rfl, rfl⟩

/-- Jeremiah 16:6 (Pym 59, 2969). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav, .Vav],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Qof, .Tet, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Bet, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .Gimel, .Dalet, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Het],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 59 ∧ verseTotal .Hebrew v0_395 = 2969 := ⟨rfl, rfl⟩

/-- Jeremiah 16:7 (Pym 58, 3087). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Pe, .Resh, .Samekh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Lamed],
    [.Lamed, .Nun, .Het, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Qof, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Vav, .Samekh],
    [.Tav, .Nun, .Het, .Vav, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Mem, .Vav]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 58 ∧ verseTotal .Hebrew v0_396 = 3087 := ⟨rfl, rfl⟩

/-- Jeremiah 16:8 (Pym 32, 4005). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Tav],
    [.Mem, .Shin, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 32 ∧ verseTotal .Hebrew v0_397 = 4005 := ⟨rfl, rfl⟩

/-- Jeremiah 16:9 (Pym 86, 5009). -/
def v0_398 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Shin, .Bet, .Yod, .Tav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .Mem, .Yod, .Kaf, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Shin, .Mem, .Het, .He],
    [.Qof, .Vav, .Lamed],
    [.Het, .Tav, .NunFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Kaf, .Lamed, .He]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 86 ∧ verseTotal .Hebrew v0_398 = 5009 := ⟨rfl, rfl⟩

/-- Jeremiah 16:10 (Pym 109, 4928). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Gimel, .Yod, .Dalet],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Mem, .He],
    [.Ayin, .Vav, .Nun, .Nun, .Vav],
    [.Vav, .Mem, .He],
    [.Het, .Tet, .Alef, .Tav, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 109 ∧ verseTotal .Hebrew v0_399 = 4928 := ⟨rfl, rfl⟩
