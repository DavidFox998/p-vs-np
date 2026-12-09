/-!
# The Tapestry — Tanakh 25-Zech, part 1 of 1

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


/-- Zechariah 1:1 (Pym 62, 4066). -/
def v0_0 : VerseOf .Hebrew := [
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Kaf, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 62 ∧ verseTotal .Hebrew v0_0 = 4066 := ⟨rfl, rfl⟩

/-- Zechariah 1:2 (Pym 19, 1145). -/
def v0_1 : VerseOf .Hebrew := [
    [.Qof, .Tsadi, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Qof, .Tsadi, .PeFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 19 ∧ verseTotal .Hebrew v0_1 = 1145 := ⟨rfl, rfl⟩

/-- Zechariah 1:3 (Pym 64, 3667). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 64 ∧ verseTotal .Hebrew v0_2 = 3667 := ⟨rfl, rfl⟩

/-- Zechariah 1:4 (Pym 115, 6301). -/
def v0_3 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .He, .Yod, .Vav],
    [.Kaf, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Vav, .Bet, .Vav],
    [.Nun, .Alef],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Lamed, .Yod, .Lamed, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 115 ∧ verseTotal .Hebrew v0_3 = 6301 := ⟨rfl, rfl⟩

/-- Zechariah 1:5 (Pym 29, 869). -/
def v0_4 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Yod, .He],
    [.He, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Het, .Yod, .Vav]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 29 ∧ verseTotal .Hebrew v0_4 = 869 := ⟨rfl, rfl⟩

/-- Zechariah 1:6 (Pym 107, 6914). -/
def v0_5 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Vav, .Het, .Qof, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Shin, .Yod, .Gimel, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Zayin, .Mem, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .Nun, .Vav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 107 ∧ verseTotal .Hebrew v0_5 = 6914 := ⟨rfl, rfl⟩

/-- Zechariah 1:7 (Pym 89, 6633). -/
def v0_6 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Het, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Shin],
    [.Shin, .Bet, .Tet],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Kaf, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .Vav, .Alef],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 89 ∧ verseTotal .Hebrew v0_6 = 6633 := ⟨rfl, rfl⟩

/-- Zechariah 1:8 (Pym 79, 3847). -/
def v0_7 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Samekh, .Vav, .Samekh],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Yod, .NunFinal],
    [.He, .He, .Dalet, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Tsadi, .Lamed, .He],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Shin, .Resh, .Qof, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 79 ∧ verseTotal .Hebrew v0_7 = 3847 := ⟨rfl, rfl⟩

/-- Zechariah 1:9 (Pym 47, 1424). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Resh, .Alef, .KafFinal],
    [.Mem, .He],
    [.He, .Mem, .He],
    [.Alef, .Lamed, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 47 ∧ verseTotal .Hebrew v0_8 = 1424 := ⟨rfl, rfl⟩

/-- Zechariah 1:10 (Pym 49, 2698). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Ayin, .Mem, .Dalet],
    [.Bet, .Yod, .NunFinal],
    [.He, .He, .Dalet, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 49 ∧ verseTotal .Hebrew v0_9 = 2698 := ⟨rfl, rfl⟩

/-- Zechariah 1:11 (Pym 64, 3976). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Mem, .Dalet],
    [.Bet, .Yod, .NunFinal],
    [.He, .He, .Dalet, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Tav, .He, .Lamed, .Kaf, .Nun, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Bet, .Tav],
    [.Vav, .Shin, .Qof, .Tet, .Tav]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 64 ∧ verseTotal .Hebrew v0_10 = 3976 := ⟨rfl, rfl⟩

/-- Zechariah 1:12 (Pym 77, 6160). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Het, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Ayin, .Mem, .Tav, .He],
    [.Zayin, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 77 ∧ verseTotal .Hebrew v0_11 = 6160 := ⟨rfl, rfl⟩

/-- Zechariah 1:13 (Pym 41, 1609). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Nun, .Het, .Mem, .Yod, .MemFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 41 ∧ verseTotal .Hebrew v0_12 = 1609 := ⟨rfl, rfl⟩

/-- Zechariah 1:14 (Pym 67, 3553). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Qof, .Nun, .Alef, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 67 ∧ verseTotal .Hebrew v0_13 = 3553 := ⟨rfl, rfl⟩

/-- Zechariah 1:15 (Pym 54, 3275). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Tsadi, .PeFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Shin, .Alef, .Nun, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Qof, .Tsadi, .Pe, .Tav, .Yod],
    [.Mem, .Ayin, .Tet],
    [.Vav, .He, .Mem, .He],
    [.Ayin, .Zayin, .Resh, .Vav],
    [.Lamed, .Resh, .Ayin, .He]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 54 ∧ verseTotal .Hebrew v0_14 = 3275 := ⟨rfl, rfl⟩

/-- Zechariah 1:16 (Pym 67, 4009). -/
def v0_15 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Tav, .Yod],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav, .Yod],
    [.Yod, .Bet, .Nun, .He],
    [.Bet, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Qof, .Vav, .He],
    [.Yod, .Nun, .Tet, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 67 ∧ verseTotal .Hebrew v0_15 = 4009 := ⟨rfl, rfl⟩

/-- Zechariah 1:17 (Pym 72, 4152). -/
def v0_16 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Pe, .Vav, .Tsadi, .Yod, .Nun, .He],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Tet, .Vav, .Bet],
    [.Vav, .Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Bet, .Het, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 72 ∧ verseTotal .Hebrew v0_16 = 4152 := ⟨rfl, rfl⟩

/-- Zechariah 2:1 (Pym 27, 2152). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Qof, .Resh, .Nun, .Vav, .Tav]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 27 ∧ verseTotal .Hebrew v0_17 = 2152 := ⟨rfl, rfl⟩

/-- Zechariah 2:2 (Pym 66, 4452). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed, .He],
    [.He, .Qof, .Resh, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Resh, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 66 ∧ verseTotal .Hebrew v0_18 = 4452 := ⟨rfl, rfl⟩

/-- Zechariah 2:3 (Pym 20, 1139). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Het, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 20 ∧ verseTotal .Hebrew v0_19 = 1139 := ⟨rfl, rfl⟩

/-- Zechariah 2:4 (Pym 123, 9153). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He],
    [.He, .Qof, .Resh, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Resh, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Pe, .Yod],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .He],
    [.Lamed, .He, .Het, .Resh, .Yod, .Dalet],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .Dalet, .Vav, .Tav],
    [.Alef, .Tav],
    [.Qof, .Resh, .Nun, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Qof, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Zayin, .Resh, .Vav, .Tav, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 123 ∧ verseTotal .Hebrew v0_20 = 9153 := ⟨rfl, rfl⟩

/-- Zechariah 2:5 (Pym 30, 1150). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Bet, .Yod, .Dalet, .Vav],
    [.Het, .Bet, .Lamed],
    [.Mem, .Dalet, .He]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 30 ∧ verseTotal .Hebrew v0_21 = 1150 := ⟨rfl, rfl⟩

/-- Zechariah 2:6 (Pym 52, 3337). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .He],
    [.Alef, .Tav, .He],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Kaf, .Mem, .He],
    [.Resh, .Het, .Bet, .He],
    [.Vav, .Kaf, .Mem, .He],
    [.Alef, .Resh, .Kaf, .He]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 52 ∧ verseTotal .Hebrew v0_22 = 3337 := ⟨rfl, rfl⟩

/-- Zechariah 2:7 (Pym 35, 1630). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Alef, .Het, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 35 ∧ verseTotal .Hebrew v0_23 = 1630 := ⟨rfl, rfl⟩

/-- Zechariah 2:8 (Pym 56, 4218). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Vav],
    [.Resh, .TsadiFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Lamed, .Zayin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Zayin, .Vav, .Tav],
    [.Tav, .Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Resh, .Bet],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 56 ∧ verseTotal .Hebrew v0_24 = 4218 := ⟨rfl, rfl⟩

/-- Zechariah 2:9 (Pym 42, 1591). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Vav, .Mem, .Tav],
    [.Alef, .Shin],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Lamed, .Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .He, .Yod, .He],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 42 ∧ verseTotal .Hebrew v0_25 = 1591 := ⟨rfl, rfl⟩

/-- Zechariah 2:10 (Pym 58, 3744). -/
def v0_26 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.He, .Vav, .Yod],
    [.Vav, .Nun, .Samekh, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Vav, .Het, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Pe, .Resh, .Shin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 58 ∧ verseTotal .Hebrew v0_26 = 3744 := ⟨rfl, rfl⟩

/-- Zechariah 2:11 (Pym 22, 1425). -/
def v0_27 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Mem, .Lamed, .Tet, .Yod],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Bet, .Tav],
    [.Bet, .Bet, .Lamed]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 22 ∧ verseTotal .Hebrew v0_27 = 1425 := ⟨rfl, rfl⟩

/-- Zechariah 2:12 (Pym 65, 3316). -/
def v0_28 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Het, .Resh],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Shin, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Kaf, .MemFinal],
    [.Nun, .Gimel, .Ayin],
    [.Bet, .Bet, .Bet, .Tav],
    [.Ayin, .Yod, .Nun, .Vav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 65 ∧ verseTotal .Hebrew v0_28 = 3316 := ⟨rfl, rfl⟩

/-- Zechariah 2:13 (Pym 56, 2936). -/
def v0_29 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Nun, .Yod, .PeFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Shin, .Lamed, .Lamed],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Het, .Nun, .Yod]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 56 ∧ verseTotal .Hebrew v0_29 = 2936 := ⟨rfl, rfl⟩

/-- Zechariah 2:14 (Pym 40, 2681). -/
def v0_30 : VerseOf .Hebrew := [
    [.Resh, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Het, .Yod],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Bet, .Alef],
    [.Vav, .Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 40 ∧ verseTotal .Hebrew v0_30 = 2681 := ⟨rfl, rfl⟩

/-- Zechariah 2:15 (Pym 72, 3486). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Lamed, .Vav, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 72 ∧ verseTotal .Hebrew v0_31 = 3486 := ⟨rfl, rfl⟩

/-- Zechariah 2:16 (Pym 43, 2533). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Het, .Lamed, .Qof, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Het, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 43 ∧ verseTotal .Hebrew v0_32 = 2533 := ⟨rfl, rfl⟩

/-- Zechariah 2:17 (Pym 30, 1795). -/
def v0_33 : VerseOf .Hebrew := [
    [.He, .Samekh],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Vav, .Resh],
    [.Mem, .Mem, .Ayin, .Vav, .NunFinal],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 30 ∧ verseTotal .Hebrew v0_33 = 1795 := ⟨rfl, rfl⟩

/-- Zechariah 3:1 (Pym 57, 2693). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Tet, .NunFinal],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Shin, .Tet, .Nun, .Vav]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 57 ∧ verseTotal .Hebrew v0_34 = 2693 := ⟨rfl, rfl⟩

/-- Zechariah 3:2 (Pym 66, 3079). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Tet, .NunFinal],
    [.Yod, .Gimel, .Ayin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .KafFinal],
    [.He, .Shin, .Tet, .NunFinal],
    [.Vav, .Yod, .Gimel, .Ayin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .KafFinal],
    [.He, .Bet, .Het, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Zayin, .He],
    [.Alef, .Vav, .Dalet],
    [.Mem, .Tsadi, .Lamed],
    [.Mem, .Alef, .Shin]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 66 ∧ verseTotal .Hebrew v0_35 = 3079 := ⟨rfl, rfl⟩

/-- Zechariah 3:3 (Pym 35, 1341). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.He, .Yod, .He],
    [.Lamed, .Bet, .Shin],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Tsadi, .Vav, .Alef, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Alef, .KafFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 35 ∧ verseTotal .Hebrew v0_36 = 1341 := ⟨rfl, rfl⟩

/-- Zechariah 3:4 (Pym 88, 4538). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Samekh, .Yod, .Resh, .Vav],
    [.He, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.He, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Resh, .Alef, .He],
    [.He, .Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Vav, .He, .Lamed, .Bet, .Shin],
    [.Alef, .Tav, .KafFinal],
    [.Mem, .Het, .Lamed, .Tsadi, .Vav, .Tav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 88 ∧ verseTotal .Hebrew v0_37 = 4538 := ⟨rfl, rfl⟩

/-- Zechariah 3:5 (Pym 69, 3764). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Tsadi, .Nun, .Yod, .PeFinal],
    [.Tet, .He, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.He, .Tsadi, .Nun, .Yod, .PeFinal],
    [.He, .Tet, .He, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Lamed, .Bet, .Shin, .He, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Dalet]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 69 ∧ verseTotal .Hebrew v0_38 = 3764 := ⟨rfl, rfl⟩

/-- Zechariah 3:6 (Pym 22, 871). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Dalet],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 22 ∧ verseTotal .Hebrew v0_39 = 871 := ⟨rfl, rfl⟩

/-- Zechariah 3:7 (Pym 94, 8669). -/
def v0_40 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Tav, .Lamed, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Yod],
    [.Tav, .Shin, .Mem, .Resh],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Tav, .Dalet, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Tav, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Het, .Tsadi, .Resh, .Yod],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Mem, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 94 ∧ verseTotal .Hebrew v0_40 = 8669 := ⟨rfl, rfl⟩

/-- Zechariah 3:8 (Pym 70, 4039). -/
def v0_41 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Tav, .He],
    [.Vav, .Resh, .Ayin, .Yod, .KafFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Vav, .Pe, .Tav],
    [.He, .Mem, .He],
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Tsadi, .Mem, .Het]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 70 ∧ verseTotal .Hebrew v0_41 = 4039 := ⟨rfl, rfl⟩

/-- Zechariah 3:9 (Pym 91, 6612). -/
def v0_42 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.He, .Alef, .Bet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Het, .Tav],
    [.Shin, .Bet, .Ayin, .He],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Pe, .Tav, .Het],
    [.Pe, .Tav, .Het, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Mem, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Yod, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 91 ∧ verseTotal .Hebrew v0_42 = 6612 := ⟨rfl, rfl⟩

/-- Zechariah 3:10 (Pym 51, 4293). -/
def v0_43 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Tav, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Gimel, .Pe, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Tav, .Alef, .Nun, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 51 ∧ verseTotal .Hebrew v0_43 = 4293 := ⟨rfl, rfl⟩

/-- Zechariah 4:1 (Pym 38, 2907). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Vav, .Yod, .Ayin, .Yod, .Resh, .Nun, .Yod],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Vav, .Resh],
    [.Mem, .Shin, .Nun, .Tav, .Vav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 38 ∧ verseTotal .Hebrew v0_44 = 2907 := ⟨rfl, rfl⟩

/-- Zechariah 4:2 (Pym 94, 7672). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Nun, .Vav, .Resh, .Tav],
    [.Zayin, .He, .Bet],
    [.Kaf, .Lamed, .He],
    [.Vav, .Gimel, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Nun, .Resh, .Tav, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Mem, .Vav, .Tsadi, .Qof, .Vav, .Tav],
    [.Lamed, .Nun, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .He]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 94 ∧ verseTotal .Hebrew v0_45 = 7672 := ⟨rfl, rfl⟩

/-- Zechariah 4:3 (Pym 37, 1689). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Het, .Dalet],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.He, .Gimel, .Lamed, .He],
    [.Vav, .Alef, .Het, .Dalet],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Alef, .Lamed, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 37 ∧ verseTotal .Hebrew v0_46 = 1689 := ⟨rfl, rfl⟩

/-- Zechariah 4:4 (Pym 34, 1141). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 34 ∧ verseTotal .Hebrew v0_47 = 1141 := ⟨rfl, rfl⟩

/-- Zechariah 4:5 (Pym 49, 1753). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Mem, .He],
    [.He, .Mem, .He],
    [.Alef, .Lamed, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 49 ∧ verseTotal .Hebrew v0_48 = 1753 := ⟨rfl, rfl⟩

/-- Zechariah 4:6 (Pym 69, 2703). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Het, .Yod, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Kaf, .Het],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Resh, .Vav, .Het, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 69 ∧ verseTotal .Hebrew v0_49 = 2703 := ⟨rfl, rfl⟩

/-- Zechariah 4:7 (Pym 54, 4046). -/
def v0_50 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Lamed, .Mem, .Yod, .Shin, .Resh],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .NunFinal],
    [.He, .Resh, .Alef, .Shin, .He],
    [.Tav, .Shin, .Alef, .Vav, .Tav],
    [.Het, .NunFinal],
    [.Het, .NunFinal],
    [.Lamed, .He]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 54 ∧ verseTotal .Hebrew v0_50 = 4046 := ⟨rfl, rfl⟩

/-- Zechariah 4:8 (Pym 18, 575). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 18 ∧ verseTotal .Hebrew v0_51 = 575 := ⟨rfl, rfl⟩

/-- Zechariah 4:9 (Pym 56, 2976). -/
def v0_52 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Yod, .Samekh, .Dalet, .Vav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Dalet, .Yod, .Vav],
    [.Tav, .Bet, .Tsadi, .Ayin, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 56 ∧ verseTotal .Hebrew v0_52 = 2976 := ⟨rfl, rfl⟩

/-- Zechariah 4:10 (Pym 75, 3471). -/
def v0_53 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Bet, .Zayin],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Qof, .Tet, .Nun, .Vav, .Tav],
    [.Vav, .Shin, .Mem, .Het, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .NunFinal],
    [.He, .Bet, .Dalet, .Yod, .Lamed],
    [.Bet, .Yod, .Dalet],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Shin, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .He],
    [.Mem, .Shin, .Vav, .Tet, .Tet, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 75 ∧ verseTotal .Hebrew v0_53 = 3471 := ⟨rfl, rfl⟩

/-- Zechariah 4:11 (Pym 48, 2343). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.Shin, .Nun, .Yod],
    [.He, .Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.He, .Mem, .Nun, .Vav, .Resh, .He],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Mem, .Alef, .Vav, .Lamed, .He]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 48 ∧ verseTotal .Hebrew v0_54 = 2343 := ⟨rfl, rfl⟩

/-- Zechariah 4:12 (Pym 67, 5411). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .NunFinal],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.Shin, .Tav, .Yod],
    [.Shin, .Bet, .Lamed, .Yod],
    [.He, .Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Nun, .Yod],
    [.Tsadi, .Nun, .Tav, .Resh, .Vav, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.He, .Mem, .Resh, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Zayin, .He, .Bet]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 67 ∧ verseTotal .Hebrew v0_55 = 5411 := ⟨rfl, rfl⟩

/-- Zechariah 4:13 (Pym 35, 1519). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 35 ∧ verseTotal .Hebrew v0_56 = 1519 := ⟨rfl, rfl⟩

/-- Zechariah 4:14 (Pym 37, 1701). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.He, .Yod, .Tsadi, .He, .Resh],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 37 ∧ verseTotal .Hebrew v0_57 = 1701 := ⟨rfl, rfl⟩

/-- Zechariah 5:1 (Pym 29, 1275). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Vav, .Bet],
    [.Vav, .Alef, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Gimel, .Lamed, .He],
    [.Ayin, .Pe, .He]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 29 ∧ verseTotal .Hebrew v0_58 = 1275 := ⟨rfl, rfl⟩

/-- Zechariah 5:2 (Pym 58, 3435). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .He],
    [.Mem, .Gimel, .Lamed, .He],
    [.Ayin, .Pe, .He],
    [.Alef, .Resh, .Kaf, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet, .He],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Alef, .Mem, .He]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 58 ∧ verseTotal .Hebrew v0_59 = 3435 := ⟨rfl, rfl⟩

/-- Zechariah 5:3 (Pym 68, 3024). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.He, .Yod, .Vav, .Tsadi, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Nun, .Bet],
    [.Mem, .Zayin, .He],
    [.Kaf, .Mem, .Vav, .He],
    [.Nun, .Qof, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Shin, .Bet, .Ayin],
    [.Mem, .Zayin, .He],
    [.Kaf, .Mem, .Vav, .He],
    [.Nun, .Qof, .He]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 68 ∧ verseTotal .Hebrew v0_60 = 3024 := ⟨rfl, rfl⟩

/-- Zechariah 5:4 (Pym 83, 5966). -/
def v0_61 : VerseOf .Hebrew := [
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Bet, .Alef, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Gimel, .Nun, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Nun, .Shin, .Bet, .Ayin],
    [.Bet, .Shin, .Mem, .Yod],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Vav, .Lamed, .Nun, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .Vav]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 83 ∧ verseTotal .Hebrew v0_61 = 5966 := ⟨rfl, rfl⟩

/-- Zechariah 5:5 (Pym 48, 2418). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Mem, .He],
    [.He, .Yod, .Vav, .Tsadi, .Alef, .Tav],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 48 ∧ verseTotal .Hebrew v0_62 = 2418 := ⟨rfl, rfl⟩

/-- Zechariah 5:6 (Pym 47, 2769). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Yod, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Yod, .Pe, .He],
    [.He, .Yod, .Vav, .Tsadi, .Alef, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Yod, .Nun, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 47 ∧ verseTotal .Hebrew v0_63 = 2769 := ⟨rfl, rfl⟩

/-- Zechariah 5:7 (Pym 39, 4183). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Kaf, .Resh],
    [.Ayin, .Pe, .Resh, .Tav],
    [.Nun, .Shin, .Alef, .Tav],
    [.Vav, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Yod, .Pe, .He]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 39 ∧ verseTotal .Hebrew v0_64 = 4183 := ⟨rfl, rfl⟩

/-- Zechariah 5:8 (Pym 51, 4276). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Zayin, .Alef, .Tav],
    [.He, .Resh, .Shin, .Ayin, .He],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Alef, .Yod, .Pe, .He],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.He, .Ayin, .Pe, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Pe, .Yod, .He]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 51 ∧ verseTotal .Hebrew v0_65 = 4276 := ⟨rfl, rfl⟩

/-- Zechariah 5:9 (Pym 91, 5465). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Vav, .Tsadi, .Alef, .Vav, .Tav],
    [.Vav, .Resh, .Vav, .Het],
    [.Bet, .Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .He, .Nun, .He],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Nun, .Pe, .Yod],
    [.He, .Het, .Samekh, .Yod, .Dalet, .He],
    [.Vav, .Tav, .Shin, .Alef, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Pe, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 91 ∧ verseTotal .Hebrew v0_66 = 5465 := ⟨rfl, rfl⟩

/-- Zechariah 5:10 (Pym 36, 1707). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Alef, .Nun, .He],
    [.He, .Mem, .He],
    [.Mem, .Vav, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Pe, .He]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 36 ∧ verseTotal .Hebrew v0_67 = 1707 := ⟨rfl, rfl⟩

/-- Zechariah 5:11 (Pym 46, 3272). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Nun, .Ayin, .Resh],
    [.Vav, .He, .Vav, .Kaf, .NunFinal],
    [.Vav, .He, .Nun, .Yod, .Het, .He],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Kaf, .Nun, .Tav, .He]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 46 ∧ verseTotal .Hebrew v0_68 = 3272 := ⟨rfl, rfl⟩

/-- Zechariah 6:1 (Pym 61, 4445). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Bet],
    [.Vav, .Alef, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Resh, .Kaf, .Bet, .Vav, .Tav],
    [.Yod, .Tsadi, .Alef, .Vav, .Tav],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .He, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Yod],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 61 ∧ verseTotal .Hebrew v0_69 = 4445 := ⟨rfl, rfl⟩

/-- Zechariah 6:2 (Pym 44, 2875). -/
def v0_70 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Resh, .Kaf, .Bet, .He],
    [.He, .Resh, .Alef, .Shin, .Nun, .He],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Resh, .Kaf, .Bet, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Shin, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 44 ∧ verseTotal .Hebrew v0_70 = 2875 := ⟨rfl, rfl⟩

/-- Zechariah 6:3 (Pym 51, 3203). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Resh, .Kaf, .Bet, .He],
    [.He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Resh, .Kaf, .Bet, .He],
    [.He, .Resh, .Bet, .Ayin, .Yod, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Bet, .Resh, .Dalet, .Yod, .MemFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 51 ∧ verseTotal .Hebrew v0_71 = 3203 := ⟨rfl, rfl⟩

/-- Zechariah 6:4 (Pym 30, 870). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Yod],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 30 ∧ verseTotal .Hebrew v0_72 = 870 := ⟨rfl, rfl⟩

/-- Zechariah 6:5 (Pym 57, 3415). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Het, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Vav, .Tsadi, .Alef, .Vav, .Tav],
    [.Mem, .He, .Tav, .Yod, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 57 ∧ verseTotal .Hebrew v0_73 = 3415 := ⟨rfl, rfl⟩

/-- Zechariah 6:6 (Pym 71, 3697). -/
def v0_74 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.He, .Shin, .Het, .Resh, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .He, .Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .He, .Bet, .Resh, .Dalet, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Tav, .Yod, .Mem, .NunFinal]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 71 ∧ verseTotal .Hebrew v0_74 = 3697 := ⟨rfl, rfl⟩

/-- Zechariah 6:7 (Pym 61, 4267). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Mem, .Tsadi, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .He, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.He, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Tav, .He, .Lamed, .Kaf, .Nun, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 61 ∧ verseTotal .Hebrew v0_75 = 4267 := ⟨rfl, rfl⟩

/-- Zechariah 6:8 (Pym 58, 3277). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Alef, .Tav, .Yod],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .He],
    [.He, .Yod, .Vav, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.He, .Nun, .Yod, .Het, .Vav],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 58 ∧ verseTotal .Hebrew v0_76 = 3277 := ⟨rfl, rfl⟩

/-- Zechariah 6:9 (Pym 18, 575). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 18 ∧ verseTotal .Hebrew v0_77 = 575 := ⟨rfl, rfl⟩

/-- Zechariah 6:10 (Pym 79, 4659). -/
def v0_78 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Vav, .Het],
    [.Mem, .Alef, .Tav],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Mem, .Het, .Lamed, .Dalet, .Yod],
    [.Vav, .Mem, .Alef, .Tav],
    [.Tet, .Vav, .Bet, .Yod, .He],
    [.Vav, .Mem, .Alef, .Tav],
    [.Yod, .Dalet, .Ayin, .Yod, .He],
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Tav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Bet, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Alef, .Shin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Tsadi, .Pe, .Nun, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Mem, .Bet, .Bet, .Lamed]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 79 ∧ verseTotal .Hebrew v0_78 = 4659 := ⟨rfl, rfl⟩

/-- Zechariah 6:11 (Pym 52, 4230). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Tet, .Resh, .Vav, .Tav],
    [.Vav, .Shin, .Mem, .Tav],
    [.Bet, .Resh, .Alef, .Shin],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Tsadi, .Dalet, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 52 ∧ verseTotal .Hebrew v0_79 = 4230 := ⟨rfl, rfl⟩

/-- Zechariah 6:12 (Pym 68, 4455). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Mem, .Het],
    [.Shin, .Mem, .Vav],
    [.Vav, .Mem, .Tav, .Het, .Tav, .Yod, .Vav],
    [.Yod, .Tsadi, .Mem, .Het],
    [.Vav, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 68 ∧ verseTotal .Hebrew v0_80 = 4455 := ⟨rfl, rfl⟩

/-- Zechariah 6:13 (Pym 75, 3919). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Alef],
    [.He, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .Ayin, .Tsadi, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 75 ∧ verseTotal .Hebrew v0_81 = 3919 := ⟨rfl, rfl⟩

/-- Zechariah 6:14 (Pym 54, 2208). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Tet, .Resh, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Het, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Tet, .Vav, .Bet, .Yod, .He],
    [.Vav, .Lamed, .Yod, .Dalet, .Ayin, .Yod, .He],
    [.Vav, .Lamed, .Het, .NunFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Pe, .Nun, .Yod, .He],
    [.Lamed, .Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 54 ∧ verseTotal .Hebrew v0_82 = 2208 := ⟨rfl, rfl⟩

/-- Zechariah 6:15 (Pym 81, 3749). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Vav, .Qof, .Yod, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Vav, .Bet, .Nun, .Vav],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Tav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 81 ∧ verseTotal .Hebrew v0_83 = 3749 := ⟨rfl, rfl⟩

/-- Zechariah 7:1 (Pym 59, 3751). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Tav, .Shin, .Ayin, .Yod],
    [.Bet, .Kaf, .Samekh, .Lamed, .Vav]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 59 ∧ verseTotal .Hebrew v0_84 = 3751 := ⟨rfl, rfl⟩

/-- Zechariah 7:2 (Pym 42, 3341). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Shin, .Resh],
    [.Alef, .Tsadi, .Resh],
    [.Vav, .Resh, .Gimel, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Lamed, .Het, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 42 ∧ verseTotal .Hebrew v0_85 = 3341 := ⟨rfl, rfl⟩

/-- Zechariah 7:3 (Pym 78, 5086). -/
def v0_86 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Bet, .Kaf, .He],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Het, .Mem, .Shin, .Yod],
    [.He, .Nun, .Zayin, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Zayin, .He],
    [.Kaf, .Mem, .He],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 78 ∧ verseTotal .Hebrew v0_86 = 5086 := ⟨rfl, rfl⟩

/-- Zechariah 7:4 (Pym 23, 1074). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 23 ∧ verseTotal .Hebrew v0_87 = 1074 := ⟨rfl, rfl⟩

/-- Zechariah 7:5 (Pym 73, 4279). -/
def v0_88 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Tsadi, .Mem, .Tav, .MemFinal],
    [.Vav, .Samekh, .Pe, .Vav, .Dalet],
    [.Bet, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Vav, .Bet, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Zayin, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.He, .Tsadi, .Vav, .MemFinal],
    [.Tsadi, .Mem, .Tav, .Nun, .Yod],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 73 ∧ verseTotal .Hebrew v0_88 = 4279 := ⟨rfl, rfl⟩

/-- Zechariah 7:6 (Pym 37, 3426). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Tav, .Shin, .Tav, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.He, .Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.He, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 37 ∧ verseTotal .Hebrew v0_89 = 3426 := ⟨rfl, rfl⟩

/-- Zechariah 7:7 (Pym 85, 5924). -/
def v0_90 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Shin, .Bet, .Tav],
    [.Vav, .Shin, .Lamed, .Vav, .He],
    [.Vav, .Ayin, .Resh, .Yod, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .He],
    [.Vav, .He, .Nun, .Gimel, .Bet],
    [.Vav, .He, .Shin, .Pe, .Lamed, .He],
    [.Yod, .Shin, .Bet]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 85 ∧ verseTotal .Hebrew v0_90 = 5924 := ⟨rfl, rfl⟩

/-- Zechariah 7:8 (Pym 22, 807). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 22 ∧ verseTotal .Hebrew v0_91 = 807 := ⟨rfl, rfl⟩

/-- Zechariah 7:9 (Pym 51, 3822). -/
def v0_92 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Mem, .Tav],
    [.Shin, .Pe, .Tet, .Vav],
    [.Vav, .Het, .Samekh, .Dalet],
    [.Vav, .Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 51 ∧ verseTotal .Hebrew v0_92 = 3822 := ⟨rfl, rfl⟩

/-- Zechariah 7:10 (Pym 48, 3695). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Yod, .Tav, .Vav, .MemFinal],
    [.Gimel, .Resh],
    [.Vav, .Ayin, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Shin, .Qof, .Vav],
    [.Vav, .Resh, .Ayin, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Shin, .Bet, .Vav],
    [.Bet, .Lamed, .Bet, .Bet, .Kaf, .MemFinal]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 48 ∧ verseTotal .Hebrew v0_93 = 3695 := ⟨rfl, rfl⟩

/-- Zechariah 7:11 (Pym 42, 3014). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .Nun, .Vav],
    [.Lamed, .He, .Qof, .Shin, .Yod, .Bet],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Kaf, .Tav, .PeFinal],
    [.Samekh, .Resh, .Resh, .Tav],
    [.Vav, .Alef, .Zayin, .Nun, .Yod, .He, .MemFinal],
    [.He, .Kaf, .Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Shin, .Mem, .Vav, .Ayin]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 42 ∧ verseTotal .Hebrew v0_94 = 3014 := ⟨rfl, rfl⟩

/-- Zechariah 7:12 (Pym 92, 6751). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .MemFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .Mem, .Yod, .Resh],
    [.Mem, .Shin, .Mem, .Vav, .Ayin],
    [.Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Resh, .Vav, .Het, .Vav],
    [.Bet, .Yod, .Dalet],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .Tsadi, .PeFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 92 ∧ verseTotal .Hebrew v0_95 = 6751 := ⟨rfl, rfl⟩

/-- Zechariah 7:13 (Pym 44, 2907). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .NunFinal],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 44 ∧ verseTotal .Hebrew v0_96 = 2907 := ⟨rfl, rfl⟩

/-- Zechariah 7:14 (Pym 65, 3969). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Samekh, .Ayin, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Shin, .Mem, .He],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Vav, .Mem, .Shin, .Bet],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Dalet, .He],
    [.Lamed, .Shin, .Mem, .He]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 65 ∧ verseTotal .Hebrew v0_97 = 3969 := ⟨rfl, rfl⟩

/-- Zechariah 8:1 (Pym 20, 1033). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 20 ∧ verseTotal .Hebrew v0_98 = 1033 := ⟨rfl, rfl⟩

/-- Zechariah 8:2 (Pym 49, 2445). -/
def v0_99 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Lamed, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Qof, .Nun, .Alef, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Het, .Mem, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Lamed, .He]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 49 ∧ verseTotal .Hebrew v0_99 = 2445 := ⟨rfl, rfl⟩

/-- Zechariah 8:3 (Pym 72, 6015). -/
def v0_100 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Nun, .Qof, .Resh, .Alef, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.He, .Alef, .Mem, .Tav],
    [.Vav, .He, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Resh],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 72 ∧ verseTotal .Hebrew v0_100 = 6015 := ⟨rfl, rfl⟩

/-- Zechariah 8:4 (Pym 64, 4710). -/
def v0_101 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Yod, .Shin, .Bet, .Vav],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .Zayin, .Qof, .Nun, .Vav, .Tav],
    [.Bet, .Resh, .Het, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Shin, .Ayin, .Nun, .Tav, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Resh, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 64 ∧ verseTotal .Hebrew v0_101 = 4710 := ⟨rfl, rfl⟩

/-- Zechariah 8:5 (Pym 39, 2669). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Bet, .Vav, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Dalet, .Vav, .Tav],
    [.Mem, .Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Bet, .Resh, .Het, .Bet, .Tav, .Yod, .He]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 39 ∧ verseTotal .Hebrew v0_102 = 2669 := ⟨rfl, rfl⟩

/-- Zechariah 8:6 (Pym 67, 3201). -/
def v0_103 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Pe, .Lamed, .Alef],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .Pe, .Lamed, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 67 ∧ verseTotal .Hebrew v0_103 = 3201 := ⟨rfl, rfl⟩

/-- Zechariah 8:7 (Pym 49, 3470). -/
def v0_104 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Zayin, .Resh, .Het],
    [.Vav, .Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 49 ∧ verseTotal .Hebrew v0_104 = 3470 := ⟨rfl, rfl⟩

/-- Zechariah 8:8 (Pym 60, 3397). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Shin, .Kaf, .Nun, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .Tav],
    [.Vav, .Bet, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 60 ∧ verseTotal .Hebrew v0_105 = 3397 := ⟨rfl, rfl⟩

/-- Zechariah 8:9 (Pym 95, 5137). -/
def v0_106 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Tav, .Het, .Zayin, .Qof, .Nun, .He],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.He, .Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Pe, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Yod, .Samekh, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Lamed, .He, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 95 ∧ verseTotal .Hebrew v0_106 = 5137 := ⟨rfl, rfl⟩

/-- Zechariah 8:10 (Pym 84, 4169). -/
def v0_107 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Shin, .Kaf, .Resh],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .He, .Yod, .He],
    [.Vav, .Shin, .Kaf, .Resh],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Yod, .Nun, .Nun, .He],
    [.Vav, .Lamed, .Yod, .Vav, .Tsadi, .Alef],
    [.Vav, .Lamed, .Bet, .Alef],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Resh],
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Resh, .Ayin, .He, .Vav]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 84 ∧ verseTotal .Hebrew v0_107 = 4169 := ⟨rfl, rfl⟩

/-- Zechariah 8:11 (Pym 45, 2988). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Alef],
    [.Kaf, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 45 ∧ verseTotal .Hebrew v0_108 = 2988 := ⟨rfl, rfl⟩

/-- Zechariah 8:12 (Pym 76, 6963). -/
def v0_109 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Zayin, .Resh, .Ayin],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Gimel, .Pe, .NunFinal],
    [.Tav, .Tav, .NunFinal],
    [.Pe, .Resh, .Yod, .He],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Bet, .Vav, .Lamed, .He],
    [.Vav, .He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Tav, .Nun, .Vav],
    [.Tet, .Lamed, .MemFinal],
    [.Vav, .He, .Nun, .Het, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 76 ∧ verseTotal .Hebrew v0_109 = 6963 := ⟨rfl, rfl⟩

/-- Zechariah 8:13 (Pym 78, 5557). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Qof, .Lamed, .Lamed, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Bet, .Resh, .Kaf, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Tav, .Het, .Zayin, .Qof, .Nun, .He],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 78 ∧ verseTotal .Hebrew v0_110 = 5557 := ⟨rfl, rfl⟩

/-- Zechariah 8:14 (Pym 67, 4716). -/
def v0_111 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Zayin, .Mem, .Mem, .Tav, .Yod],
    [.Lamed, .He, .Resh, .Ayin],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .He, .Qof, .Tsadi, .Yod, .PeFinal],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Het, .Mem, .Tav, .Yod]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 67 ∧ verseTotal .Hebrew v0_111 = 4716 := ⟨rfl, rfl⟩

/-- Zechariah 8:15 (Pym 52, 3972). -/
def v0_112 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Shin, .Bet, .Tav, .Yod],
    [.Zayin, .Mem, .Mem, .Tav, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .He, .Yod, .Tet, .Yod, .Bet],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 52 ∧ verseTotal .Hebrew v0_112 = 3972 := ⟨rfl, rfl⟩

/-- Zechariah 8:16 (Pym 55, 5509). -/
def v0_113 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Mem, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Alef, .Mem, .Tav],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Shin, .Pe, .Tet, .Vav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 55 ∧ verseTotal .Hebrew v0_113 = 5509 := ⟨rfl, rfl⟩

/-- Zechariah 8:17 (Pym 65, 6231). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Shin, .Bet, .Vav],
    [.Bet, .Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Shin, .Qof, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Alef, .He, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Nun, .Alef, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 65 ∧ verseTotal .Hebrew v0_114 = 6231 := ⟨rfl, rfl⟩

/-- Zechariah 8:18 (Pym 23, 1074). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 23 ∧ verseTotal .Hebrew v0_115 = 1074 := ⟨rfl, rfl⟩

/-- Zechariah 8:19 (Pym 104, 5712). -/
def v0_116 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Tsadi, .Vav, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Tsadi, .Vav, .MemFinal],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Vav, .Tsadi, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Tsadi, .Vav, .MemFinal],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Shin, .Mem, .Het, .He],
    [.Vav, .Lamed, .Mem, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Mem, .Tav],
    [.Vav, .He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .He, .Bet, .Vav]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 104 ∧ verseTotal .Hebrew v0_116 = 5712 := ⟨rfl, rfl⟩

/-- Zechariah 8:20 (Pym 40, 2801). -/
def v0_117 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Resh, .Bet, .Vav, .Tav]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 40 ∧ verseTotal .Hebrew v0_117 = 2801 := ⟨rfl, rfl⟩

/-- Zechariah 8:21 (Pym 68, 4240). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Alef, .Het, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Lamed, .Kaf, .He],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Lamed, .Het, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .Kaf, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 68 ∧ verseTotal .Hebrew v0_118 = 4240 := ⟨rfl, rfl⟩

/-- Zechariah 8:22 (Pym 60, 3741). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Het, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 60 ∧ verseTotal .Hebrew v0_119 = 3741 := ⟨rfl, rfl⟩

/-- Zechariah 8:23 (Pym 101, 5444). -/
def v0_120 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Lamed, .Shin, .Nun, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Bet, .Kaf, .Nun, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Lamed, .Kaf, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 101 ∧ verseTotal .Hebrew v0_120 = 5444 := ⟨rfl, rfl⟩

/-- Zechariah 9:1 (Pym 53, 3231). -/
def v0_121 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Dalet, .Resh, .KafFinal],
    [.Vav, .Dalet, .Mem, .Shin, .Qof],
    [.Mem, .Nun, .Het, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Yod, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 53 ∧ verseTotal .Hebrew v0_121 = 3231 := ⟨rfl, rfl⟩

/-- Zechariah 9:2 (Pym 29, 1543). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Het, .Mem, .Tav],
    [.Tav, .Gimel, .Bet, .Lamed],
    [.Bet, .He],
    [.Tsadi, .Resh],
    [.Vav, .Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Het, .Kaf, .Mem, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 29 ∧ verseTotal .Hebrew v0_122 = 1543 := ⟨rfl, rfl⟩

/-- Zechariah 9:3 (Pym 38, 3215). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .NunFinal],
    [.Tsadi, .Resh],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Lamed, .He],
    [.Vav, .Tav, .Tsadi, .Bet, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.Vav, .Het, .Resh, .Vav, .TsadiFinal],
    [.Kaf, .Tet, .Yod, .Tet],
    [.Het, .Vav, .Tsadi, .Vav, .Tav]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 38 ∧ verseTotal .Hebrew v0_123 = 3215 := ⟨rfl, rfl⟩

/-- Zechariah 9:4 (Pym 35, 1613). -/
def v0_124 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Vav, .Resh, .Shin, .Nun, .He],
    [.Vav, .He, .Kaf, .He],
    [.Bet, .Yod, .MemFinal],
    [.Het, .Yod, .Lamed, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Bet, .Alef, .Shin],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 35 ∧ verseTotal .Hebrew v0_124 = 1613 := ⟨rfl, rfl⟩

/-- Zechariah 9:5 (Pym 65, 4578). -/
def v0_125 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Alef],
    [.Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .Tav, .Yod, .Resh, .Alef],
    [.Vav, .Ayin, .Zayin, .He],
    [.Vav, .Tav, .Het, .Yod, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Shin],
    [.Mem, .Bet, .Tet, .He],
    [.Vav, .Alef, .Bet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Ayin, .Zayin, .He],
    [.Vav, .Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 65 ∧ verseTotal .Hebrew v0_125 = 4578 := ⟨rfl, rfl⟩

/-- Zechariah 9:6 (Pym 30, 2483). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Mem, .Zayin, .Resh],
    [.Bet, .Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 30 ∧ verseTotal .Hebrew v0_126 = 2483 := ⟨rfl, rfl⟩

/-- Zechariah 9:7 (Pym 71, 3330). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Resh, .Tav, .Yod],
    [.Dalet, .Mem, .Yod, .Vav],
    [.Mem, .Pe, .Yod, .Vav],
    [.Vav, .Shin, .Qof, .Tsadi, .Yod, .Vav],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod, .Vav],
    [.Vav, .Nun, .Shin, .Alef, .Resh],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Lamed, .PeFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Kaf, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 71 ∧ verseTotal .Hebrew v0_127 = 3330 := ⟨rfl, rfl⟩

/-- Zechariah 9:8 (Pym 56, 3908). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Het, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav, .Yod],
    [.Mem, .Tsadi, .Bet, .He],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Vav, .Mem, .Shin, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Gimel, .Shin],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 56 ∧ verseTotal .Hebrew v0_128 = 3908 := ⟨rfl, rfl⟩

/-- Zechariah 9:9 (Pym 77, 4833). -/
def v0_129 : VerseOf .Hebrew := [
    [.Gimel, .Yod, .Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Resh, .Yod, .Ayin, .Yod],
    [.Bet, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .KafFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Nun, .Vav, .Shin, .Ayin],
    [.He, .Vav, .Alef],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Het, .Mem, .Vav, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .Tav, .Nun, .Vav, .Tav]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 77 ∧ verseTotal .Hebrew v0_129 = 4833 := ⟨rfl, rfl⟩

/-- Zechariah 9:10 (Pym 79, 5686). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Resh, .Kaf, .Bet],
    [.Mem, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.Qof, .Shin, .Tav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Lamed, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .He, .Resh],
    [.Ayin, .Dalet],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 79 ∧ verseTotal .Hebrew v0_130 = 5686 := ⟨rfl, rfl⟩

/-- Zechariah 9:11 (Pym 35, 2578). -/
def v0_131 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Dalet, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Samekh, .Yod, .Resh, .Yod, .KafFinal],
    [.Mem, .Bet, .Vav, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 35 ∧ verseTotal .Hebrew v0_131 = 2578 := ⟨rfl, rfl⟩

/-- Zechariah 9:12 (Pym 40, 2408). -/
def v0_132 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Bet, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Alef, .Samekh, .Yod, .Resh, .Yod],
    [.He, .Tav, .Qof, .Vav, .He],
    [.Gimel, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Gimel, .Yod, .Dalet],
    [.Mem, .Shin, .Nun, .He],
    [.Alef, .Shin, .Yod, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 40 ∧ verseTotal .Hebrew v0_132 = 2408 := ⟨rfl, rfl⟩

/-- Zechariah 9:13 (Pym 65, 4941). -/
def v0_133 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Dalet, .Resh, .Kaf, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Qof, .Shin, .Tav],
    [.Mem, .Lamed, .Alef, .Tav, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Vav, .Resh, .Resh, .Tav, .Yod],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Yod, .Vav, .NunFinal],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .KafFinal],
    [.Kaf, .Het, .Resh, .Bet],
    [.Gimel, .Bet, .Vav, .Resh]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 65 ∧ verseTotal .Hebrew v0_133 = 4941 := ⟨rfl, rfl⟩

/-- Zechariah 9:14 (Pym 57, 3500). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Kaf, .Bet, .Resh, .Qof],
    [.Het, .Tsadi, .Vav],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Yod, .Tav, .Qof, .Ayin],
    [.Vav, .He, .Lamed, .KafFinal],
    [.Bet, .Samekh, .Ayin, .Resh, .Vav, .Tav],
    [.Tav, .Yod, .Mem, .NunFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 57 ∧ verseTotal .Hebrew v0_134 = 3500 := ⟨rfl, rfl⟩

/-- Zechariah 9:15 (Pym 67, 3258). -/
def v0_135 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Gimel, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Kaf, .Bet, .Shin, .Vav],
    [.Alef, .Bet, .Nun, .Yod],
    [.Qof, .Lamed, .Ayin],
    [.Vav, .Shin, .Tav, .Vav],
    [.He, .Mem, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Kaf, .Mem, .Zayin, .Resh, .Qof],
    [.Kaf, .Zayin, .Vav, .Yod, .Vav, .Tav],
    [.Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 67 ∧ verseTotal .Hebrew v0_135 = 3258 := ⟨rfl, rfl⟩

/-- Zechariah 9:16 (Pym 56, 2829). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Nun, .Yod],
    [.Nun, .Zayin, .Resh],
    [.Mem, .Tav, .Nun, .Vav, .Samekh, .Samekh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Vav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 56 ∧ verseTotal .Hebrew v0_136 = 2829 := ⟨rfl, rfl⟩

/-- Zechariah 9:17 (Pym 40, 2408). -/
def v0_137 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Tet, .Vav, .Bet, .Vav],
    [.Vav, .Mem, .He],
    [.Yod, .Pe, .Yod, .Vav],
    [.Dalet, .Gimel, .NunFinal],
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Yod, .Nun, .Vav, .Bet, .Bet],
    [.Bet, .Tav, .Lamed, .Vav, .Tav]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 40 ∧ verseTotal .Hebrew v0_137 = 2408 := ⟨rfl, rfl⟩

/-- Zechariah 10:1 (Pym 57, 4240). -/
def v0_138 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Lamed, .Vav],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Mem, .Tet, .Resh],
    [.Bet, .Ayin, .Tav],
    [.Mem, .Lamed, .Qof, .Vav, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Het, .Zayin, .Yod, .Zayin, .Yod, .MemFinal],
    [.Vav, .Mem, .Tet, .Resh],
    [.Gimel, .Shin, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Ayin, .Shin, .Bet],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 57 ∧ verseTotal .Hebrew v0_138 = 4240 := ⟨rfl, rfl⟩

/-- Zechariah 10:2 (Pym 79, 4212). -/
def v0_139 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .He, .Qof, .Vav, .Samekh, .Mem, .Yod, .MemFinal],
    [.Het, .Zayin, .Vav],
    [.Shin, .Qof, .Resh],
    [.Vav, .Het, .Lamed, .Mem, .Vav, .Tav],
    [.He, .Shin, .Vav, .Alef],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.He, .Bet, .Lamed],
    [.Yod, .Nun, .Het, .Mem, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Nun, .Samekh, .Ayin, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Tsadi, .Alef, .NunFinal],
    [.Yod, .Ayin, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 79 ∧ verseTotal .Hebrew v0_139 = 4212 := ⟨rfl, rfl⟩

/-- Zechariah 10:3 (Pym 79, 4909). -/
def v0_140 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Het, .Resh, .He],
    [.Alef, .Pe, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.He, .Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Pe, .Qof, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Dalet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Samekh, .Vav, .Samekh],
    [.He, .Vav, .Dalet, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 79 ∧ verseTotal .Hebrew v0_140 = 4909 := ⟨rfl, rfl⟩

/-- Zechariah 10:4 (Pym 43, 2554). -/
def v0_141 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Nun, .Vav],
    [.Pe, .Nun, .He],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .Tav, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Qof, .Shin, .Tav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .Tsadi, .Alef],
    [.Kaf, .Lamed],
    [.Nun, .Vav, .Gimel, .Shin],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 43 ∧ verseTotal .Hebrew v0_141 = 2554 := ⟨rfl, rfl⟩

/-- Zechariah 10:5 (Pym 60, 2168). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Kaf, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Vav, .Samekh, .Yod, .MemFinal],
    [.Bet, .Tet, .Yod, .Tet],
    [.Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Shin, .Vav],
    [.Resh, .Kaf, .Bet, .Yod],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 60 ∧ verseTotal .Hebrew v0_142 = 2168 := ⟨rfl, rfl⟩

/-- Zechariah 10:6 (Pym 84, 5798). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Vav, .Shin, .Yod, .Ayin],
    [.Vav, .He, .Vav, .Shin, .Bet, .Vav, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Het, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Zayin, .Nun, .Het, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Ayin, .Nun, .MemFinal]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 84 ∧ verseTotal .Hebrew v0_143 = 5798 := ⟨rfl, rfl⟩

/-- Zechariah 10:7 (Pym 53, 1984). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Kaf, .Gimel, .Bet, .Vav, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Het],
    [.Lamed, .Bet, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Alef, .Vav],
    [.Vav, .Shin, .Mem, .Het, .Vav],
    [.Yod, .Gimel, .Lamed],
    [.Lamed, .Bet, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 53 ∧ verseTotal .Hebrew v0_144 = 1984 := ⟨rfl, rfl⟩

/-- Zechariah 10:8 (Pym 32, 1982). -/
def v0_145 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Qof, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Alef, .Qof, .Bet, .Tsadi, .MemFinal],
    [.Kaf, .Yod],
    [.Pe, .Dalet, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Resh, .Bet, .Vav]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 32 ∧ verseTotal .Hebrew v0_145 = 1982 := ⟨rfl, rfl⟩

/-- Zechariah 10:9 (Pym 41, 2047). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Zayin, .Resh, .Ayin, .MemFinal],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Resh, .Het, .Qof, .Yod, .MemFinal],
    [.Yod, .Zayin, .Kaf, .Resh, .Vav, .Nun, .Yod],
    [.Vav, .Het, .Yod, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 41 ∧ verseTotal .Hebrew v0_146 = 2047 := ⟨rfl, rfl⟩

/-- Zechariah 10:10 (Pym 60, 3162). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav, .Tav, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Shin, .Vav, .Resh],
    [.Alef, .Qof, .Bet, .Tsadi, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Alef, .Bet, .Yod, .Alef, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 60 ∧ verseTotal .Hebrew v0_147 = 3162 := ⟨rfl, rfl⟩

/-- Zechariah 10:11 (Pym 64, 3719). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh],
    [.Bet, .Yod, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Vav, .He, .Kaf, .He],
    [.Bet, .Yod, .MemFinal],
    [.Gimel, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Lamed, .Vav, .Tav],
    [.Yod, .Alef, .Resh],
    [.Vav, .He, .Vav, .Resh, .Dalet],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Shin, .Bet, .Tet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Samekh, .Vav, .Resh]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 64 ∧ verseTotal .Hebrew v0_148 = 3719 := ⟨rfl, rfl⟩

/-- Zechariah 10:12 (Pym 30, 1631). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Resh, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Shin, .Mem, .Vav],
    [.Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 30 ∧ verseTotal .Hebrew v0_149 = 1631 := ⟨rfl, rfl⟩

/-- Zechariah 11:1 (Pym 26, 2088). -/
def v0_150 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Dalet, .Lamed, .Tav, .Yod, .KafFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Shin],
    [.Bet, .Alef, .Resh, .Zayin, .Yod, .KafFinal]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 26 ∧ verseTotal .Hebrew v0_150 = 2088 := ⟨rfl, rfl⟩

/-- Zechariah 11:2 (Pym 55, 3418). -/
def v0_151 : VerseOf .Hebrew := [
    [.He, .Yod, .Lamed, .Lamed],
    [.Bet, .Resh, .Vav, .Shin],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Lamed],
    [.Alef, .Resh, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Resh, .Yod, .MemFinal],
    [.Shin, .Dalet, .Dalet, .Vav],
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Alef, .Lamed, .Vav, .Nun, .Yod],
    [.Bet, .Shin, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Yod, .Ayin, .Resh],
    [.He, .Bet, .Tsadi, .Vav, .Resh]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 55 ∧ verseTotal .Hebrew v0_151 = 3418 := ⟨rfl, rfl⟩

/-- Zechariah 11:3 (Pym 50, 3786). -/
def v0_152 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Yod, .Lamed, .Lamed, .Tav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet, .He],
    [.Alef, .Dalet, .Resh, .Tav, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Shin, .Alef, .Gimel, .Tav],
    [.Kaf, .Pe, .Yod, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 50 ∧ verseTotal .Hebrew v0_152 = 3786 := ⟨rfl, rfl⟩

/-- Zechariah 11:4 (Pym 26, 1373). -/
def v0_153 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.He, .He, .Resh, .Gimel, .He]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 26 ∧ verseTotal .Hebrew v0_153 = 1373 := ⟨rfl, rfl⟩

/-- Zechariah 11:5 (Pym 63, 3412). -/
def v0_154 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Qof, .Nun, .Yod, .He, .NunFinal],
    [.Yod, .He, .Resh, .Gimel, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Shin, .Mem, .Vav],
    [.Vav, .Mem, .Kaf, .Resh, .Yod, .He, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Ayin, .Shin, .Resh],
    [.Vav, .Resh, .Ayin, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Mem, .Vav, .Lamed],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 63 ∧ verseTotal .Hebrew v0_154 = 3412 := ⟨rfl, rfl⟩

/-- Zechariah 11:6 (Pym 88, 4357). -/
def v0_155 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Het, .Mem, .Vav, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Mem, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Yod, .Dalet],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Kaf, .Tav, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tsadi, .Yod, .Lamed],
    [.Mem, .Yod, .Dalet, .MemFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 88 ∧ verseTotal .Hebrew v0_155 = 4357 := ⟨rfl, rfl⟩

/-- Zechariah 11:7 (Pym 78, 5112). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.He, .He, .Resh, .Gimel, .He],
    [.Lamed, .Kaf, .NunFinal],
    [.Ayin, .Nun, .Yod, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Alef, .Qof, .Het],
    [.Lamed, .Yod],
    [.Shin, .Nun, .Yod],
    [.Mem, .Qof, .Lamed, .Vav, .Tav],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Nun, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Alef, .Het, .Dalet],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.He, .Tsadi, .Alef, .NunFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 78 ∧ verseTotal .Hebrew v0_156 = 5112 := ⟨rfl, rfl⟩

/-- Zechariah 11:8 (Pym 48, 3887). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Het, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Bet, .Yod, .Resh, .Het],
    [.Alef, .Het, .Dalet],
    [.Vav, .Tav, .Qof, .Tsadi, .Resh],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .He, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Bet, .Het, .Lamed, .He],
    [.Bet, .Yod]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 48 ∧ verseTotal .Hebrew v0_157 = 3887 := ⟨rfl, rfl⟩

/-- Zechariah 11:9 (Pym 60, 6600). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Ayin, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Mem, .Tav, .He],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .He, .Nun, .Kaf, .Het, .Dalet, .Tav],
    [.Tav, .Kaf, .Het, .Dalet],
    [.Vav, .He, .Nun, .Shin, .Alef, .Resh, .Vav, .Tav],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.Resh, .Ayin, .Vav, .Tav, .He]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 60 ∧ verseTotal .Hebrew v0_158 = 6600 := ⟨rfl, rfl⟩

/-- Zechariah 11:10 (Pym 51, 4843). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.Mem, .Qof, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Nun, .Ayin, .MemFinal],
    [.Vav, .Alef, .Gimel, .Dalet, .Ayin],
    [.Alef, .Tav, .Vav],
    [.Lamed, .He, .Pe, .Yod, .Resh],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 51 ∧ verseTotal .Hebrew v0_159 = 4843 := ⟨rfl, rfl⟩

/-- Zechariah 11:11 (Pym 48, 2493). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .NunFinal],
    [.Ayin, .Nun, .Yod, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 48 ∧ verseTotal .Hebrew v0_160 = 2493 := ⟨rfl, rfl⟩

/-- Zechariah 11:12 (Pym 57, 3485). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.He, .Bet, .Vav],
    [.Shin, .Kaf, .Resh, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Dalet, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Qof, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .Kaf, .Resh, .Yod],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 57 ∧ verseTotal .Hebrew v0_161 = 3485 := ⟨rfl, rfl⟩

/-- Zechariah 11:13 (Pym 84, 5497). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Yod, .Vav, .Tsadi, .Resh],
    [.Alef, .Dalet, .Resh],
    [.He, .Yod, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Tav, .Yod],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Qof, .Het, .He],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Shin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Yod, .Vav, .Tsadi, .Resh]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 84 ∧ verseTotal .Hebrew v0_162 = 5497 := ⟨rfl, rfl⟩

/-- Zechariah 11:14 (Pym 51, 2968). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Gimel, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Mem, .Qof, .Lamed, .Yod],
    [.He, .Shin, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Lamed, .He, .Pe, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Het, .Vav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 51 ∧ verseTotal .Hebrew v0_163 = 2968 := ⟨rfl, rfl⟩

/-- Zechariah 11:15 (Pym 29, 944). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Kaf, .Lamed, .Yod],
    [.Resh, .Ayin, .He],
    [.Alef, .Vav, .Lamed, .Yod]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 29 ∧ verseTotal .Hebrew v0_164 = 944 := ⟨rfl, rfl⟩

/-- Zechariah 11:16 (Pym 93, 5586). -/
def v0_165 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Qof, .Yod, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .Kaf, .Het, .Dalet, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Qof, .Dalet],
    [.He, .Nun, .Ayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Qof, .Shin],
    [.Vav, .He, .Nun, .Shin, .Bet, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Pe, .Alef],
    [.He, .Nun, .Tsadi, .Bet, .He],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Kaf, .Lamed],
    [.Vav, .Bet, .Shin, .Resh],
    [.He, .Bet, .Resh, .Yod, .Alef, .He],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Pe, .Resh, .Samekh, .Yod, .He, .NunFinal],
    [.Yod, .Pe, .Resh, .Qof]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 93 ∧ verseTotal .Hebrew v0_165 = 5586 := ⟨rfl, rfl⟩

/-- Zechariah 11:17 (Pym 68, 3588). -/
def v0_166 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Resh, .Ayin, .Yod],
    [.He, .Alef, .Lamed, .Yod, .Lamed],
    [.Ayin, .Zayin, .Bet, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Het, .Resh, .Bet],
    [.Ayin, .Lamed],
    [.Zayin, .Resh, .Vav, .Ayin, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Yod, .NunFinal],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Yod, .Bet, .Vav, .Shin],
    [.Tav, .Yod, .Bet, .Shin],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .He, .He],
    [.Tav, .Kaf, .He, .He]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 68 ∧ verseTotal .Hebrew v0_166 = 3588 := ⟨rfl, rfl⟩

/-- Zechariah 12:1 (Pym 53, 3031). -/
def v0_167 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tet, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Resh, .Vav, .Het],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .Vav]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 53 ∧ verseTotal .Hebrew v0_167 = 3031 := ⟨rfl, rfl⟩

/-- Zechariah 12:2 (Pym 61, 3460). -/
def v0_168 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Samekh, .PeFinal],
    [.Resh, .Ayin, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 61 ∧ verseTotal .Hebrew v0_168 = 3460 := ⟨rfl, rfl⟩

/-- Zechariah 12:3 (Pym 76, 3920). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Bet, .NunFinal],
    [.Mem, .Ayin, .Mem, .Samekh, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Samekh, .Yod, .He],
    [.Shin, .Resh, .Vav, .Tet],
    [.Yod, .Shin, .Resh, .Tet, .Vav],
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 76 ∧ verseTotal .Hebrew v0_169 = 3920 := ⟨rfl, rfl⟩

/-- Zechariah 12:4 (Pym 81, 3547). -/
def v0_170 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Kaf, .He],
    [.Kaf, .Lamed],
    [.Samekh, .Vav, .Samekh],
    [.Bet, .Tav, .Mem, .He, .Vav, .NunFinal],
    [.Vav, .Resh, .Kaf, .Bet, .Vav],
    [.Bet, .Shin, .Gimel, .Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Pe, .Qof, .Het],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Samekh, .Vav, .Samekh],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Kaf, .He],
    [.Bet, .Ayin, .Vav, .Resh, .Vav, .NunFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 81 ∧ verseTotal .Hebrew v0_170 = 3547 := ⟨rfl, rfl⟩

/-- Zechariah 12:5 (Pym 50, 2180). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Lamed, .Bet, .MemFinal],
    [.Alef, .Mem, .Tsadi, .He],
    [.Lamed, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 50 ∧ verseTotal .Hebrew v0_171 = 2180 := ⟨rfl, rfl⟩

/-- Zechariah 12:6 (Pym 106, 6366). -/
def v0_172 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Kaf, .Yod, .Vav, .Resh],
    [.Alef, .Shin],
    [.Bet, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Pe, .Yod, .Dalet],
    [.Alef, .Shin],
    [.Bet, .Ayin, .Mem, .Yod, .Resh],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Yod, .Shin, .Bet, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 106 ∧ verseTotal .Hebrew v0_172 = 6366 := ⟨rfl, rfl⟩

/-- Zechariah 12:7 (Pym 71, 5748). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Dalet, .Lamed],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Yod, .Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 71 ∧ verseTotal .Hebrew v0_173 = 5748 := ⟨rfl, rfl⟩

/-- Zechariah 12:8 (Pym 82, 2641). -/
def v0_174 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Gimel, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Dalet],
    [.Yod, .Vav, .Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.He, .Nun, .Kaf, .Shin, .Lamed],
    [.Bet, .He, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 82 ∧ verseTotal .Hebrew v0_174 = 2641 := ⟨rfl, rfl⟩

/-- Zechariah 12:9 (Pym 44, 2152). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Bet, .Qof, .Shin],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 44 ∧ verseTotal .Hebrew v0_175 = 2152 := ⟨rfl, rfl⟩

/-- Zechariah 12:10 (Pym 99, 6073). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Kaf, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Vav, .Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Het, .NunFinal],
    [.Vav, .Tav, .Het, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Tet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Qof, .Resh, .Vav],
    [.Vav, .Samekh, .Pe, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Mem, .Samekh, .Pe, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Yod, .Het, .Yod, .Dalet],
    [.Vav, .He, .Mem, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .He, .Mem, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Kaf, .Vav, .Resh]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 99 ∧ verseTotal .Hebrew v0_176 = 6073 := ⟨rfl, rfl⟩

/-- Zechariah 12:11 (Pym 46, 2089). -/
def v0_177 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.He, .Mem, .Samekh, .Pe, .Dalet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Mem, .Samekh, .Pe, .Dalet],
    [.He, .Dalet, .Dalet],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Bet, .Bet, .Qof, .Ayin, .Tav],
    [.Mem, .Gimel, .Dalet, .Vav, .NunFinal]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 46 ∧ verseTotal .Hebrew v0_177 = 2089 := ⟨rfl, rfl⟩

/-- Zechariah 12:12 (Pym 71, 6125). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Pe, .Dalet, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Bet, .Dalet],
    [.Vav, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Yod, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .Dalet],
    [.Vav, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Dalet]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 71 ∧ verseTotal .Hebrew v0_178 = 6125 := ⟨rfl, rfl⟩

/-- Zechariah 12:13 (Pym 45, 3505). -/
def v0_179 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Vav, .Yod],
    [.Lamed, .Bet, .Dalet],
    [.Vav, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Shin, .Mem, .Ayin, .Yod],
    [.Lamed, .Bet, .Dalet],
    [.Vav, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Dalet]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 45 ∧ verseTotal .Hebrew v0_179 = 3505 := ⟨rfl, rfl⟩

/-- Zechariah 12:14 (Pym 38, 3990). -/
def v0_180 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Nun, .Shin, .Alef, .Resh, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Lamed, .Bet, .Dalet],
    [.Vav, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Dalet]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 38 ∧ verseTotal .Hebrew v0_180 = 3990 := ⟨rfl, rfl⟩

/-- Zechariah 13:1 (Pym 50, 2942). -/
def v0_181 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Qof, .Vav, .Resh],
    [.Nun, .Pe, .Tav, .Het],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Lamed, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Lamed, .Nun, .Dalet, .He]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 50 ∧ verseTotal .Hebrew v0_181 = 2942 := ⟨rfl, rfl⟩

/-- Zechariah 13:2 (Pym 92, 5376). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Ayin, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Kaf, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.He, .Tet, .Mem, .Alef, .He],
    [.Alef, .Ayin, .Bet, .Yod, .Resh],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 92 ∧ verseTotal .Hebrew v0_182 = 5376 := ⟨rfl, rfl⟩

/-- Zechariah 13:3 (Pym 86, 3524). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Nun, .Bet, .Alef],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Yod, .Lamed, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Het, .Yod, .He],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Dalet, .Qof, .Resh, .He, .Vav],
    [.Alef, .Bet, .Yod, .He, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Yod, .Lamed, .Dalet, .Yod, .Vav],
    [.Bet, .He, .Nun, .Bet, .Alef, .Vav]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 86 ∧ verseTotal .Hebrew v0_183 = 3524 := ⟨rfl, rfl⟩

/-- Zechariah 13:4 (Pym 61, 3513). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Bet, .Shin, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Het, .Zayin, .Yod, .Nun, .Vav],
    [.Bet, .He, .Nun, .Bet, .Alef, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Alef, .Dalet, .Resh, .Tav],
    [.Shin, .Ayin, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Kaf, .Het, .Shin]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 61 ∧ verseTotal .Hebrew v0_184 = 3513 := ⟨rfl, rfl⟩

/-- Zechariah 13:5 (Pym 44, 1606). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Bet, .Yod, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .Mem, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Qof, .Nun, .Nun, .Yod],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 44 ∧ verseTotal .Hebrew v0_185 = 1606 := ⟨rfl, rfl⟩

/-- Zechariah 13:6 (Pym 46, 2620). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.He, .Mem, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Yod, .NunFinal],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Alef, .He, .Bet, .Yod]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 46 ∧ verseTotal .Hebrew v0_186 = 2620 := ⟨rfl, rfl⟩

/-- Zechariah 13:7 (Pym 71, 5089). -/
def v0_187 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Ayin, .Lamed],
    [.Resh, .Ayin, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Resh],
    [.Ayin, .Mem, .Yod, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .KafFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Tav, .Pe, .Vav, .Tsadi, .Yod, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 71 ∧ verseTotal .Hebrew v0_187 = 5089 := ⟨rfl, rfl⟩

/-- Zechariah 13:8 (Pym 49, 3393). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Yod],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .He],
    [.Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Yod, .Gimel, .Vav, .Ayin, .Vav],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Yod, .Vav, .Tav, .Resh],
    [.Bet, .He]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 49 ∧ verseTotal .Hebrew v0_188 = 3393 := ⟨rfl, rfl⟩

/-- Zechariah 13:9 (Pym 100, 7370). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Tsadi, .Resh, .Pe, .Tav, .Yod, .MemFinal],
    [.Kaf, .Tsadi, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Het, .Nun, .Tav, .Yod, .MemFinal],
    [.Kaf, .Bet, .Het, .NunFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.He, .Vav, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .Mem, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Nun, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Ayin, .Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 100 ∧ verseTotal .Hebrew v0_189 = 7370 := ⟨rfl, rfl⟩

/-- Zechariah 14:1 (Pym 26, 1023). -/
def v0_190 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Het, .Lamed, .Qof],
    [.Shin, .Lamed, .Lamed, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 26 ∧ verseTotal .Hebrew v0_190 = 1023 := ⟨rfl, rfl⟩

/-- Zechariah 14:2 (Pym 96, 6633). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Samekh, .Pe, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Lamed, .Kaf, .Dalet, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Nun, .Shin, .Samekh, .Vav],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Shin, .Yod, .MemFinal],
    [.Tav, .Shin, .Gimel, .Lamed, .Nun, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Het, .Tsadi, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Gimel, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 96 ∧ verseTotal .Hebrew v0_191 = 6633 := ⟨rfl, rfl⟩

/-- Zechariah 14:3 (Pym 37, 903). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Lamed, .Het, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Lamed, .Het, .Mem, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .Bet]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 37 ∧ verseTotal .Hebrew v0_192 = 903 := ⟨rfl, rfl⟩

/-- Zechariah 14:4 (Pym 106, 5290). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet, .Vav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.He, .Zayin, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Vav, .Nun, .Bet, .Qof, .Ayin],
    [.He, .Resh],
    [.He, .Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Mem, .Het, .Tsadi, .Yod, .Vav],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Vav, .Yod, .Mem, .He],
    [.Gimel, .Yod, .Alef],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Mem, .Shin],
    [.Het, .Tsadi, .Yod],
    [.He, .He, .Resh],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Het, .Tsadi, .Yod, .Vav],
    [.Nun, .Gimel, .Bet, .He]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 106 ∧ verseTotal .Hebrew v0_193 = 5290 := ⟨rfl, rfl⟩

/-- Zechariah 14:5 (Pym 86, 4699). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Tav, .MemFinal],
    [.Gimel, .Yod, .Alef],
    [.He, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Gimel, .Yod, .Ayin],
    [.Gimel, .Yod],
    [.He, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Tsadi, .Lamed],
    [.Vav, .Nun, .Samekh, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Samekh, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Shin],
    [.Bet, .Yod, .Mem, .Yod],
    [.Ayin, .Zayin, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 86 ∧ verseTotal .Hebrew v0_194 = 4699 := ⟨rfl, rfl⟩

/-- Zechariah 14:6 (Pym 32, 1332). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Vav, .Resh],
    [.Yod, .Qof, .Resh, .Vav, .Tav],
    [.Yod, .Qof, .Pe, .Alef, .Vav, .NunFinal]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 32 ∧ verseTotal .Hebrew v0_195 = 1332 := ⟨rfl, rfl⟩

/-- Zechariah 14:7 (Pym 51, 1487). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Ayin, .Tav],
    [.Ayin, .Resh, .Bet],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Vav, .Resh]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 51 ∧ verseTotal .Hebrew v0_196 = 1487 := ⟨rfl, rfl⟩

/-- Zechariah 14:8 (Pym 75, 2479). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Het, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.He, .Qof, .Dalet, .Mem, .Vav, .Nun, .Yod],
    [.Vav, .Het, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Bet, .Qof, .Yod, .TsadiFinal],
    [.Vav, .Bet, .Het, .Resh, .PeFinal],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 75 ∧ verseTotal .Hebrew v0_197 = 2479 := ⟨rfl, rfl⟩

/-- Zechariah 14:9 (Pym 46, 1127). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Het, .Dalet],
    [.Vav, .Shin, .Mem, .Vav],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 46 ∧ verseTotal .Hebrew v0_198 = 1127 := ⟨rfl, rfl⟩

/-- Zechariah 14:10 (Pym 103, 6727). -/
def v0_199 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Vav, .Bet],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Ayin, .Resh, .Bet, .He],
    [.Mem, .Gimel, .Bet, .Ayin],
    [.Lamed, .Resh, .Mem, .Vav, .NunFinal],
    [.Nun, .Gimel, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Resh, .Alef, .Mem, .He],
    [.Vav, .Yod, .Shin, .Bet, .He],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Lamed, .Mem, .Shin, .Ayin, .Resh],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Ayin, .Dalet],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.He, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed],
    [.Het, .Nun, .Nun, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Yod, .Qof, .Bet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 103 ∧ verseTotal .Hebrew v0_199 = 6727 := ⟨rfl, rfl⟩

/-- Zechariah 14:11 (Pym 35, 1684). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Vav, .Het, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Bet, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 35 ∧ verseTotal .Hebrew v0_200 = 1684 := ⟨rfl, rfl⟩

/-- Zechariah 14:12 (Pym 99, 6720). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Tav, .He, .Yod, .He],
    [.He, .Mem, .Gimel, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Mem, .Qof],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Tav, .Mem, .Qof, .Nun, .He],
    [.Bet, .Het, .Resh, .Yod, .He, .NunFinal],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .Vav],
    [.Tav, .Mem, .Qof],
    [.Bet, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 99 ∧ verseTotal .Hebrew v0_201 = 6720 := ⟨rfl, rfl⟩

/-- Zechariah 14:13 (Pym 63, 2966). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Mem, .He, .Vav, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Bet, .He],
    [.Bet, .He, .MemFinal],
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Dalet],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Ayin, .Lamed, .Tav, .He],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Resh, .Ayin, .He, .Vav]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 63 ∧ verseTotal .Hebrew v0_202 = 2966 := ⟨rfl, rfl⟩

/-- Zechariah 14:14 (Pym 56, 2050). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Tav, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Samekh, .PeFinal],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 56 ∧ verseTotal .Hebrew v0_203 = 2050 := ⟨rfl, rfl⟩

/-- Zechariah 14:15 (Pym 63, 3548). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.Mem, .Gimel, .Pe, .Tav],
    [.He, .Samekh, .Vav, .Samekh],
    [.He, .Pe, .Resh, .Dalet],
    [.He, .Gimel, .Mem, .Lamed],
    [.Vav, .He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Mem, .Het, .Nun, .Vav, .Tav],
    [.He, .He, .Mem, .He],
    [.Kaf, .Mem, .Gimel, .Pe, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 63 ∧ verseTotal .Hebrew v0_204 = 3548 := ⟨rfl, rfl⟩

/-- Zechariah 14:16 (Pym 79, 5257). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Nun, .Vav, .Tav, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Mem, .Dalet, .Yod],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Het, .Gimel],
    [.Alef, .Tav],
    [.Het, .Gimel],
    [.He, .Samekh, .Kaf, .Vav, .Tav]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 79 ∧ verseTotal .Hebrew v0_205 = 5257 := ⟨rfl, rfl⟩

/-- Zechariah 14:17 (Pym 70, 5225). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.Mem, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.He, .Gimel, .Shin, .MemFinal]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 70 ∧ verseTotal .Hebrew v0_206 = 5225 := ⟨rfl, rfl⟩

/-- Zechariah 14:18 (Pym 80, 5258). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Alef, .He],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.He, .Mem, .Gimel, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Lamed, .Het, .Gimel],
    [.Alef, .Tav],
    [.Het, .Gimel],
    [.He, .Samekh, .Kaf, .Vav, .Tav]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 80 ∧ verseTotal .Hebrew v0_207 = 5258 := ⟨rfl, rfl⟩

/-- Zechariah 14:19 (Pym 49, 3756). -/
def v0_208 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Het, .Tet, .Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Lamed, .Het, .Gimel],
    [.Alef, .Tav],
    [.Het, .Gimel],
    [.He, .Samekh, .Kaf, .Vav, .Tav]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 49 ∧ verseTotal .Hebrew v0_208 = 3756 := ⟨rfl, rfl⟩

/-- Zechariah 14:20 (Pym 65, 3158). -/
def v0_209 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Lamed, .Vav, .Tav],
    [.He, .Samekh, .Vav, .Samekh],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.He, .Samekh, .Yod, .Resh, .Vav, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Mem, .Zayin, .Resh, .Qof, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 65 ∧ verseTotal .Hebrew v0_209 = 3158 := ⟨rfl, rfl⟩

/-- Zechariah 14:21 (Pym 100, 4055). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Samekh, .Yod, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Mem, .He, .MemFinal],
    [.Vav, .Bet, .Shin, .Lamed, .Vav],
    [.Bet, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 100 ∧ verseTotal .Hebrew v0_210 = 4055 := ⟨rfl, rfl⟩
