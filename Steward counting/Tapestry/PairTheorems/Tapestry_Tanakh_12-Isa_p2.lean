/-!
# The Tapestry — Tanakh 12-Isa, part 2 of 4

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


/-- Isaiah 22:3 (Pym 48, 2649). -/
def v1_0 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Tsadi, .Yod, .Nun, .Yod, .KafFinal],
    [.Nun, .Dalet, .Dalet, .Vav],
    [.Yod, .Het, .Dalet],
    [.Mem, .Qof, .Shin, .Tav],
    [.Alef, .Samekh, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Mem, .Tsadi, .Alef, .Yod, .KafFinal],
    [.Alef, .Samekh, .Resh, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Bet, .Resh, .Het, .Vav]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 48 ∧ verseTotal .Hebrew v1_0 = 2649 := ⟨rfl, rfl⟩

/-- Isaiah 22:4 (Pym 45, 3424). -/
def v1_1 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Shin, .Ayin, .Vav],
    [.Mem, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Resh],
    [.Bet, .Bet, .Kaf, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Yod, .Tsadi, .Vav],
    [.Lamed, .Nun, .Het, .Mem, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Dalet],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 45 ∧ verseTotal .Hebrew v1_1 = 3424 := ⟨rfl, rfl⟩

/-- Isaiah 22:5 (Pym 61, 2660). -/
def v1_2 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .He, .Vav, .Mem, .He],
    [.Vav, .Mem, .Bet, .Vav, .Samekh, .He],
    [.Vav, .Mem, .Bet, .Vav, .Kaf, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Het, .Zayin, .Yod, .Vav, .NunFinal],
    [.Mem, .Qof, .Resh, .Qof, .Resh],
    [.Qof, .Resh],
    [.Vav, .Shin, .Vav, .Ayin],
    [.Alef, .Lamed],
    [.He, .He, .Resh]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 61 ∧ verseTotal .Hebrew v1_2 = 2660 := ⟨rfl, rfl⟩

/-- Isaiah 22:6 (Pym 34, 2476). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Yod, .Lamed, .MemFinal],
    [.Nun, .Shin, .Alef],
    [.Alef, .Shin, .Pe, .He],
    [.Bet, .Resh, .Kaf, .Bet],
    [.Alef, .Dalet, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Qof, .Yod, .Resh],
    [.Ayin, .Resh, .He],
    [.Mem, .Gimel, .NunFinal]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 34 ∧ verseTotal .Hebrew v1_3 = 2476 := ⟨rfl, rfl⟩

/-- Isaiah 22:7 (Pym 37, 3447). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Bet, .Het, .Resh],
    [.Ayin, .Mem, .Qof, .Yod, .KafFinal],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Resh, .Kaf, .Bet],
    [.Vav, .He, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Shin, .Tav],
    [.Shin, .Tav, .Vav],
    [.He, .Shin, .Ayin, .Resh, .He]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 37 ∧ verseTotal .Hebrew v1_4 = 3447 := ⟨rfl, rfl⟩

/-- Isaiah 22:8 (Pym 38, 2270). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Tav, .Bet, .Tet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Nun, .Shin, .Qof],
    [.Bet, .Yod, .Tav],
    [.He, .Yod, .Ayin, .Resh]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 38 ∧ verseTotal .Hebrew v1_5 = 2270 := ⟨rfl, rfl⟩

/-- Isaiah 22:9 (Pym 46, 3943). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Qof, .Yod, .Ayin, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Vav],
    [.Vav, .Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.He, .Tav, .Het, .Tav, .Vav, .Nun, .He]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 46 ∧ verseTotal .Hebrew v1_6 = 3943 := ⟨rfl, rfl⟩

/-- Isaiah 22:10 (Pym 36, 3930). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Samekh, .Pe, .Resh, .Tav, .MemFinal],
    [.Vav, .Tav, .Tav, .Tsadi, .Vav],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Tsadi, .Resh],
    [.He, .Het, .Vav, .Mem, .He]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 36 ∧ verseTotal .Hebrew v1_7 = 3930 := ⟨rfl, rfl⟩

/-- Isaiah 22:11 (Pym 63, 4480). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Qof, .Vav, .He],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Het, .Mem, .Tav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Yod],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.He, .Yod, .Shin, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Bet, .Tet, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Shin, .Yod, .He],
    [.Vav, .Yod, .Tsadi, .Resh, .He],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 63 ∧ verseTotal .Hebrew v1_8 = 4480 := ⟨rfl, rfl⟩

/-- Isaiah 22:12 (Pym 49, 2260). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Bet, .Kaf, .Yod],
    [.Vav, .Lamed, .Mem, .Samekh, .Pe, .Dalet],
    [.Vav, .Lamed, .Qof, .Resh, .Het, .He],
    [.Vav, .Lamed, .Het, .Gimel, .Resh],
    [.Shin, .Qof]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 49 ∧ verseTotal .Hebrew v1_9 = 2260 := ⟨rfl, rfl⟩

/-- Isaiah 22:13 (Pym 57, 5333). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Shin, .Mem, .Het, .He],
    [.He, .Resh, .Gimel],
    [.Bet, .Qof, .Resh],
    [.Vav, .Shin, .Het, .Tet],
    [.Tsadi, .Alef, .NunFinal],
    [.Alef, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Vav, .Shin, .Tav, .Vav, .Tav],
    [.Yod, .Yod, .NunFinal],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Shin, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Het, .Resh],
    [.Nun, .Mem, .Vav, .Tav]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 57 ∧ verseTotal .Hebrew v1_10 = 5333 := ⟨rfl, rfl⟩

/-- Isaiah 22:14 (Pym 58, 3079). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .Lamed, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Yod, .Kaf, .Pe, .Resh],
    [.He, .Ayin, .Vav, .NunFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Tav, .Mem, .Tav, .Vav, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 58 ∧ verseTotal .Hebrew v1_11 = 3079 := ⟨rfl, rfl⟩

/-- Isaiah 22:15 (Pym 46, 2563). -/
def v1_12 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Samekh, .Kaf, .NunFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Nun, .Alef],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 46 ∧ verseTotal .Hebrew v1_12 = 2563 := ⟨rfl, rfl⟩

/-- Isaiah 22:16 (Pym 52, 2868). -/
def v1_13 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Pe, .He],
    [.Vav, .Mem, .Yod],
    [.Lamed, .KafFinal],
    [.Pe, .He],
    [.Kaf, .Yod],
    [.Het, .Tsadi, .Bet, .Tav],
    [.Lamed, .KafFinal],
    [.Pe, .He],
    [.Qof, .Bet, .Resh],
    [.Het, .Tsadi, .Bet, .Yod],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Qof, .Bet, .Resh, .Vav],
    [.Het, .Qof, .Qof, .Yod],
    [.Bet, .Samekh, .Lamed, .Ayin],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 52 ∧ verseTotal .Hebrew v1_13 = 2868 := ⟨rfl, rfl⟩

/-- Isaiah 22:17 (Pym 28, 701). -/
def v1_14 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tet, .Lamed, .Tet, .Lamed, .KafFinal],
    [.Tet, .Lamed, .Tet, .Lamed, .He],
    [.Gimel, .Bet, .Resh],
    [.Vav, .Ayin, .Tet, .KafFinal],
    [.Ayin, .Tet, .He]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 28 ∧ verseTotal .Hebrew v1_14 = 701 := ⟨rfl, rfl⟩

/-- Isaiah 22:18 (Pym 64, 4872). -/
def v1_15 : VerseOf .Hebrew := [
    [.Tsadi, .Nun, .Vav, .PeFinal],
    [.Yod, .Tsadi, .Nun, .Pe, .KafFinal],
    [.Tsadi, .Nun, .Pe, .He],
    [.Kaf, .Dalet, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Bet, .Tav],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Shin, .Mem, .He],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Shin, .Mem, .He],
    [.Mem, .Resh, .Kaf, .Bet, .Vav, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal],
    [.Qof, .Lamed, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 64 ∧ verseTotal .Hebrew v1_15 = 4872 := ⟨rfl, rfl⟩

/-- Isaiah 22:19 (Pym 24, 1232). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .He, .Dalet, .Pe, .Tav, .Yod, .KafFinal],
    [.Mem, .Mem, .Tsadi, .Bet, .KafFinal],
    [.Vav, .Mem, .Mem, .Ayin, .Mem, .Dalet, .KafFinal],
    [.Yod, .He, .Resh, .Samekh, .KafFinal]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 24 ∧ verseTotal .Hebrew v1_16 = 1232 := ⟨rfl, rfl⟩

/-- Isaiah 22:20 (Pym 38, 1366). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod],
    [.Lamed, .Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 38 ∧ verseTotal .Hebrew v1_17 = 1366 := ⟨rfl, rfl⟩

/-- Isaiah 22:21 (Pym 67, 4689). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Bet, .Shin, .Tav, .Yod, .Vav],
    [.Kaf, .Tav, .Nun, .Tav, .KafFinal],
    [.Vav, .Alef, .Bet, .Nun, .Tet, .KafFinal],
    [.Alef, .Het, .Zayin, .Qof, .Nun, .Vav],
    [.Vav, .Mem, .Mem, .Shin, .Lamed, .Tav, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .Bet],
    [.Lamed, .Yod, .Vav, .Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 67 ∧ verseTotal .Hebrew v1_18 = 4689 := ⟨rfl, rfl⟩

/-- Isaiah 22:22 (Pym 43, 3934). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Mem, .Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .Vav],
    [.Vav, .Pe, .Tav, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Samekh, .Gimel, .Resh],
    [.Vav, .Samekh, .Gimel, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Pe, .Tav, .Het]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 43 ∧ verseTotal .Hebrew v1_19 = 3934 := ⟨rfl, rfl⟩

/-- Isaiah 22:23 (Pym 39, 2365). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Ayin, .Tav, .Yod, .Vav],
    [.Yod, .Tav, .Dalet],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .Samekh, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 39 ∧ verseTotal .Hebrew v1_20 = 2365 := ⟨rfl, rfl⟩

/-- Isaiah 22:24 (Pym 68, 3131). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.He, .Tsadi, .Alef, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Vav, .He, .Tsadi, .Pe, .Ayin, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Qof, .Tet, .NunFinal],
    [.Mem, .Kaf, .Lamed, .Yod],
    [.He, .Alef, .Gimel, .Nun, .Vav, .Tav],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Nun, .Bet, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 68 ∧ verseTotal .Hebrew v1_21 = 3131 := ⟨rfl, rfl⟩

/-- Isaiah 22:25 (Pym 79, 4980). -/
def v1_22 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Shin],
    [.He, .Yod, .Tav, .Dalet],
    [.He, .Tav, .Qof, .Vav, .Ayin, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Vav, .Nun, .Gimel, .Dalet, .Ayin, .He],
    [.Vav, .Nun, .Pe, .Lamed, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav],
    [.He, .Mem, .Shin, .Alef],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 79 ∧ verseTotal .Hebrew v1_22 = 4980 := ⟨rfl, rfl⟩

/-- Isaiah 23:1 (Pym 49, 4203). -/
def v1_23 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Tsadi, .Resh],
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Mem, .Bet, .Yod, .Tav],
    [.Mem, .Bet, .Vav, .Alef],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Tav, .Yod, .MemFinal],
    [.Nun, .Gimel, .Lamed, .He],
    [.Lamed, .Mem, .Vav]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 49 ∧ verseTotal .Hebrew v1_23 = 4203 := ⟨rfl, rfl⟩

/-- Isaiah 23:2 (Pym 27, 1230). -/
def v1_24 : VerseOf .Hebrew := [
    [.Dalet, .Mem, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Alef, .Yod],
    [.Samekh, .Het, .Resh],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Ayin, .Bet, .Resh],
    [.Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .Vav, .KafFinal]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 27 ∧ verseTotal .Hebrew v1_24 = 1230 := ⟨rfl, rfl⟩

/-- Isaiah 23:3 (Pym 40, 3314). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Shin, .Het, .Resh],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Yod, .Alef, .Vav, .Resh],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Samekh, .Het, .Resh],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 40 ∧ verseTotal .Hebrew v1_25 = 3314 := ⟨rfl, rfl⟩

/-- Isaiah 23:4 (Pym 67, 4508). -/
def v1_26 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Shin, .Yod],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .MemFinal],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Het, .Lamed, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Gimel, .Dalet, .Lamed, .Tav, .Yod],
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Resh, .Vav, .Mem, .Mem, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .Lamed, .Vav, .Tav]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 67 ∧ verseTotal .Hebrew v1_26 = 4508 := ⟨rfl, rfl⟩

/-- Isaiah 23:5 (Pym 24, 2125). -/
def v1_27 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Het, .Yod, .Lamed, .Vav],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Tsadi, .Resh]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 24 ∧ verseTotal .Hebrew v1_27 = 2125 := ⟨rfl, rfl⟩

/-- Isaiah 23:6 (Pym 22, 1917). -/
def v1_28 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh, .Vav],
    [.Tav, .Resh, .Shin, .Yod, .Shin, .He],
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Alef, .Yod]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 22 ∧ verseTotal .Hebrew v1_28 = 1917 := ⟨rfl, rfl⟩

/-- Isaiah 23:7 (Pym 43, 2312). -/
def v1_29 : VerseOf .Hebrew := [
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Zayin, .He],
    [.Mem, .Yod, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Qof, .Dalet, .Mem, .Tav, .He],
    [.Yod, .Bet, .Lamed, .Vav, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .He],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Lamed, .Gimel, .Vav, .Resh]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 43 ∧ verseTotal .Hebrew v1_29 = 2312 := ⟨rfl, rfl⟩

/-- Isaiah 23:8 (Pym 45, 3273). -/
def v1_30 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Ayin, .TsadiFinal],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Resh],
    [.He, .Mem, .Ayin, .Tet, .Yod, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Het, .Resh, .Yod, .He],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Nun, .Ayin, .Nun, .Yod, .He],
    [.Nun, .Kaf, .Bet, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 45 ∧ verseTotal .Hebrew v1_30 = 3273 := ⟨rfl, rfl⟩

/-- Isaiah 23:9 (Pym 40, 1602). -/
def v1_31 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Ayin, .Tsadi, .He],
    [.Lamed, .Het, .Lamed, .Lamed],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Yod],
    [.Lamed, .He, .Qof, .Lamed],
    [.Kaf, .Lamed],
    [.Nun, .Kaf, .Bet, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 40 ∧ verseTotal .Hebrew v1_31 = 1602 := ⟨rfl, rfl⟩

/-- Isaiah 23:10 (Pym 28, 2632). -/
def v1_32 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh, .Yod],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Kaf, .Yod, .Alef, .Resh],
    [.Bet, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Zayin, .Het],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 28 ∧ verseTotal .Hebrew v1_32 = 2632 := ⟨rfl, rfl⟩

/-- Isaiah 23:11 (Pym 45, 1904). -/
def v1_33 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Vav],
    [.Nun, .Tet, .He],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.He, .Resh, .Gimel, .Yod, .Zayin],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .He],
    [.Alef, .Lamed],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Lamed, .Shin, .Mem, .Dalet],
    [.Mem, .Ayin, .Zayin, .Nun, .Yod, .He]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 45 ∧ verseTotal .Hebrew v1_33 = 1904 := ⟨rfl, rfl⟩

/-- Isaiah 23:12 (Pym 64, 4453). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Yod, .Pe, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Ayin, .Lamed, .Vav, .Zayin],
    [.He, .Mem, .Ayin, .Shin, .Qof, .He],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Tav, .Yod, .Yod, .MemFinal],
    [.Qof, .Vav, .Mem, .Yod],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Gimel, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Vav, .Het],
    [.Lamed, .KafFinal]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 64 ∧ verseTotal .Hebrew v1_34 = 4453 := ⟨rfl, rfl⟩

/-- Isaiah 23:13 (Pym 64, 3629). -/
def v1_35 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Zayin, .He],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Alef, .Shin, .Vav, .Resh],
    [.Yod, .Samekh, .Dalet, .He],
    [.Lamed, .Tsadi, .Yod, .Yod, .MemFinal],
    [.He, .Qof, .Yod, .Mem, .Vav],
    [.Bet, .Het, .Yod, .Nun, .Yod, .Vav],
    [.Ayin, .Resh, .Resh, .Vav],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .He],
    [.Shin, .Mem, .He],
    [.Lamed, .Mem, .Pe, .Lamed, .He]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 64 ∧ verseTotal .Hebrew v1_35 = 3629 := ⟨rfl, rfl⟩

/-- Isaiah 23:14 (Pym 26, 2293). -/
def v1_36 : VerseOf .Hebrew := [
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Mem, .Ayin, .Zayin, .Kaf, .NunFinal]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 26 ∧ verseTotal .Hebrew v1_36 = 2293 := ⟨rfl, rfl⟩

/-- Isaiah 23:15 (Pym 66, 4495). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Nun, .Shin, .Kaf, .Het, .Tav],
    [.Tsadi, .Resh],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Qof, .TsadiFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Tsadi, .Resh],
    [.Kaf, .Shin, .Yod, .Resh, .Tav],
    [.He, .Zayin, .Vav, .Nun, .He]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 66 ∧ verseTotal .Hebrew v1_37 = 4495 := ⟨rfl, rfl⟩

/-- Isaiah 23:16 (Pym 47, 2900). -/
def v1_38 : VerseOf .Hebrew := [
    [.Qof, .Het, .Yod],
    [.Kaf, .Nun, .Vav, .Resh],
    [.Samekh, .Bet, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Zayin, .Vav, .Nun, .He],
    [.Nun, .Shin, .Kaf, .Het, .He],
    [.He, .Yod, .Tet, .Yod, .Bet, .Yod],
    [.Nun, .Gimel, .NunFinal],
    [.He, .Resh, .Bet, .Yod],
    [.Shin, .Yod, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Zayin, .Kaf, .Resh, .Yod]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 47 ∧ verseTotal .Hebrew v1_38 = 2900 := ⟨rfl, rfl⟩

/-- Isaiah 23:17 (Pym 66, 4839). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Mem, .Qof, .TsadiFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Tsadi, .Resh],
    [.Vav, .Shin, .Bet, .He],
    [.Lamed, .Alef, .Tav, .Nun, .Nun, .He],
    [.Vav, .Zayin, .Nun, .Tav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 66 ∧ verseTotal .Hebrew v1_39 = 4839 := ⟨rfl, rfl⟩

/-- Isaiah 23:18 (Pym 78, 3918). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Samekh, .Het, .Resh, .He],
    [.Vav, .Alef, .Tav, .Nun, .Nun, .He],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Tsadi, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Samekh, .NunFinal],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Yod, .He],
    [.Samekh, .Het, .Resh, .He],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Lamed, .Shin, .Bet, .Ayin, .He],
    [.Vav, .Lamed, .Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Tav, .Yod, .Qof]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 78 ∧ verseTotal .Hebrew v1_40 = 3918 := ⟨rfl, rfl⟩

/-- Isaiah 24:1 (Pym 39, 1489). -/
def v1_41 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Vav, .Qof, .Qof],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Vav, .Lamed, .Qof, .He],
    [.Vav, .Ayin, .Vav, .He],
    [.Pe, .Nun, .Yod, .He],
    [.Vav, .He, .Pe, .Yod, .TsadiFinal],
    [.Yod, .Shin, .Bet, .Yod, .He]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 39 ∧ verseTotal .Hebrew v1_41 = 1489 := ⟨rfl, rfl⟩

/-- Isaiah 24:2 (Pym 64, 3365). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Ayin, .MemFinal],
    [.Kaf, .Kaf, .He, .NunFinal],
    [.Kaf, .Ayin, .Bet, .Dalet],
    [.Kaf, .Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Kaf, .Shin, .Pe, .Het, .He],
    [.Kaf, .Gimel, .Bet, .Resh, .Tav, .He],
    [.Kaf, .Qof, .Vav, .Nun, .He],
    [.Kaf, .Mem, .Vav, .Kaf, .Resh],
    [.Kaf, .Mem, .Lamed, .Vav, .He],
    [.Kaf, .Lamed, .Vav, .He],
    [.Kaf, .Nun, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef],
    [.Bet, .Vav]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 64 ∧ verseTotal .Hebrew v1_42 = 3365 := ⟨rfl, rfl⟩

/-- Isaiah 24:3 (Pym 39, 2249). -/
def v1_43 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav, .Qof],
    [.Tav, .Bet, .Vav, .Qof],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Bet, .Vav, .Zayin],
    [.Tav, .Bet, .Vav, .Zayin],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 39 ∧ verseTotal .Hebrew v1_43 = 2249 := ⟨rfl, rfl⟩

/-- Isaiah 24:4 (Pym 39, 1845). -/
def v1_44 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Lamed, .He],
    [.Nun, .Bet, .Lamed, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Mem, .Lamed, .Lamed, .He],
    [.Nun, .Bet, .Lamed, .He],
    [.Tav, .Bet, .Lamed],
    [.Alef, .Mem, .Lamed, .Lamed, .Vav],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 39 ∧ verseTotal .Hebrew v1_44 = 1845 := ⟨rfl, rfl⟩

/-- Isaiah 24:5 (Pym 45, 4175). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Het, .Nun, .Pe, .He],
    [.Tav, .Het, .Tav],
    [.Yod, .Shin, .Bet, .Yod, .He],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Het, .Lamed, .Pe, .Vav],
    [.Het, .Qof],
    [.He, .Pe, .Resh, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 45 ∧ verseTotal .Hebrew v1_45 = 4175 := ⟨rfl, rfl⟩

/-- Isaiah 24:6 (Pym 53, 3473). -/
def v1_46 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Shin, .Mem, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Het, .Resh, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Shin, .Alef, .Resh],
    [.Alef, .Nun, .Vav, .Shin],
    [.Mem, .Zayin, .Ayin, .Resh]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 53 ∧ verseTotal .Hebrew v1_46 = 3473 := ⟨rfl, rfl⟩

/-- Isaiah 24:7 (Pym 29, 1743). -/
def v1_47 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Lamed],
    [.Tav, .Yod, .Resh, .Vav, .Shin],
    [.Alef, .Mem, .Lamed, .Lamed, .He],
    [.Gimel, .Pe, .NunFinal],
    [.Nun, .Alef, .Nun, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .Het, .Yod],
    [.Lamed, .Bet]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 29 ∧ verseTotal .Hebrew v1_47 = 1743 := ⟨rfl, rfl⟩

/-- Isaiah 24:8 (Pym 35, 4068). -/
def v1_48 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Tav],
    [.Mem, .Shin, .Vav, .Shin],
    [.Tav, .Pe, .Yod, .MemFinal],
    [.Het, .Dalet, .Lamed],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Zayin, .Yod, .MemFinal],
    [.Shin, .Bet, .Tav],
    [.Mem, .Shin, .Vav, .Shin],
    [.Kaf, .Nun, .Vav, .Resh]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 35 ∧ verseTotal .Hebrew v1_48 = 4068 := ⟨rfl, rfl⟩

/-- Isaiah 24:9 (Pym 24, 2845). -/
def v1_49 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Yod, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Tav, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Yod, .Mem, .Resh],
    [.Shin, .Kaf, .Resh],
    [.Lamed, .Shin, .Tav, .Yod, .Vav]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 24 ∧ verseTotal .Hebrew v1_49 = 2845 := ⟨rfl, rfl⟩

/-- Isaiah 24:10 (Pym 24, 2452). -/
def v1_50 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Resh, .He],
    [.Qof, .Resh, .Yod, .Tav],
    [.Tav, .He, .Vav],
    [.Samekh, .Gimel, .Resh],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Bet, .Vav, .Alef]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 24 ∧ verseTotal .Hebrew v1_50 = 2452 := ⟨rfl, rfl⟩

/-- Isaiah 24:11 (Pym 37, 2456). -/
def v1_51 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .Het, .He],
    [.Ayin, .Lamed],
    [.He, .Yod, .Yod, .NunFinal],
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Ayin, .Resh, .Bet, .He],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .Het, .He],
    [.Gimel, .Lamed, .He],
    [.Mem, .Shin, .Vav, .Shin],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 37 ∧ verseTotal .Hebrew v1_51 = 2456 := ⟨rfl, rfl⟩

/-- Isaiah 24:12 (Pym 22, 2500). -/
def v1_52 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Alef, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Shin, .Mem, .He],
    [.Vav, .Shin, .Alef, .Yod, .He],
    [.Yod, .Kaf, .Tav],
    [.Shin, .Ayin, .Resh]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 22 ∧ verseTotal .Hebrew v1_52 = 2500 := ⟨rfl, rfl⟩

/-- Isaiah 24:13 (Pym 47, 2899). -/
def v1_53 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Nun, .Qof, .PeFinal],
    [.Zayin, .Yod, .Tav],
    [.Kaf, .Ayin, .Vav, .Lamed, .Lamed, .Tav],
    [.Alef, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.Bet, .Tsadi, .Yod, .Resh]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 47 ∧ verseTotal .Hebrew v1_53 = 2899 := ⟨rfl, rfl⟩

/-- Isaiah 24:14 (Pym 31, 1118). -/
def v1_54 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Yod, .Shin, .Alef, .Vav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Yod, .Resh, .Nun, .Vav],
    [.Bet, .Gimel, .Alef, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .He, .Lamed, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 31 ∧ verseTotal .Hebrew v1_54 = 1118 := ⟨rfl, rfl⟩

/-- Isaiah 24:15 (Pym 39, 1512). -/
def v1_55 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Bet, .Alef, .Resh, .Yod, .MemFinal],
    [.Kaf, .Bet, .Dalet, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Yod, .Yod],
    [.He, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 39 ∧ verseTotal .Hebrew v1_55 = 1512 := ⟨rfl, rfl⟩

/-- Isaiah 24:16 (Pym 67, 2922). -/
def v1_56 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Nun, .PeFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Zayin, .Mem, .Resh, .Tav],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Tsadi, .Bet, .Yod],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Alef, .Mem, .Resh],
    [.Resh, .Zayin, .Yod],
    [.Lamed, .Yod],
    [.Resh, .Zayin, .Yod],
    [.Lamed, .Yod],
    [.Alef, .Vav, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Vav, .Bet, .Gimel, .Dalet],
    [.Bet, .Vav, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Dalet, .Vav]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 67 ∧ verseTotal .Hebrew v1_56 = 2922 := ⟨rfl, rfl⟩

/-- Isaiah 24:17 (Pym 22, 1424). -/
def v1_57 : VerseOf .Hebrew := [
    [.Pe, .Het, .Dalet],
    [.Vav, .Pe, .Het, .Tav],
    [.Vav, .Pe, .Het],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 22 ∧ verseTotal .Hebrew v1_57 = 1424 := ⟨rfl, rfl⟩

/-- Isaiah 24:18 (Pym 76, 4805). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Nun, .Samekh],
    [.Mem, .Qof, .Vav, .Lamed],
    [.He, .Pe, .Het, .Dalet],
    [.Yod, .Pe, .Lamed],
    [.Alef, .Lamed],
    [.He, .Pe, .Het, .Tav],
    [.Vav, .He, .Ayin, .Vav, .Lamed, .He],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Pe, .Het, .Tav],
    [.Yod, .Lamed, .Kaf, .Dalet],
    [.Bet, .Pe, .Het],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Bet, .Vav, .Tav],
    [.Mem, .Mem, .Resh, .Vav, .MemFinal],
    [.Nun, .Pe, .Tav, .Het, .Vav],
    [.Vav, .Yod, .Resh, .Ayin, .Shin, .Vav],
    [.Mem, .Vav, .Samekh, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 76 ∧ verseTotal .Hebrew v1_58 = 4805 := ⟨rfl, rfl⟩

/-- Isaiah 24:19 (Pym 39, 3614). -/
def v1_59 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .He],
    [.He, .Tav, .Resh, .Ayin, .Ayin, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Vav, .Resh],
    [.He, .Tav, .Pe, .Vav, .Resh, .Resh, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Tet],
    [.He, .Tav, .Mem, .Vav, .Tet, .Tet, .He],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 39 ∧ verseTotal .Hebrew v1_59 = 3614 := ⟨rfl, rfl⟩

/-- Isaiah 24:20 (Pym 56, 3626). -/
def v1_60 : VerseOf .Hebrew := [
    [.Nun, .Vav, .Ayin],
    [.Tav, .Nun, .Vav, .Ayin],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Kaf, .Vav, .Resh],
    [.Vav, .He, .Tav, .Nun, .Vav, .Dalet, .Dalet, .He],
    [.Kaf, .Mem, .Lamed, .Vav, .Nun, .He],
    [.Vav, .Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Pe, .Shin, .Ayin, .He],
    [.Vav, .Nun, .Pe, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Samekh, .Yod, .PeFinal],
    [.Qof, .Vav, .MemFinal]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 56 ∧ verseTotal .Hebrew v1_60 = 3626 := ⟨rfl, rfl⟩

/-- Isaiah 24:21 (Pym 54, 1509). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Mem, .Resh, .Vav, .MemFinal],
    [.Bet, .Mem, .Resh, .Vav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 54 ∧ verseTotal .Hebrew v1_61 = 1509 := ⟨rfl, rfl⟩

/-- Isaiah 24:22 (Pym 42, 2104). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Samekh, .Pe, .He],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Vav, .Resh],
    [.Vav, .Samekh, .Gimel, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Samekh, .Gimel, .Resh],
    [.Vav, .Mem, .Resh, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Pe, .Qof, .Dalet, .Vav]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 42 ∧ verseTotal .Hebrew v1_62 = 2104 := ⟨rfl, rfl⟩

/-- Isaiah 24:23 (Pym 61, 2638). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Het, .Pe, .Resh, .He],
    [.He, .Lamed, .Bet, .Nun, .He],
    [.Vav, .Bet, .Vav, .Shin, .He],
    [.He, .Het, .Mem, .He],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.Zayin, .Qof, .Nun, .Yod, .Vav],
    [.Kaf, .Bet, .Vav, .Dalet]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 61 ∧ verseTotal .Hebrew v1_63 = 2638 := ⟨rfl, rfl⟩

/-- Isaiah 25:1 (Pym 50, 3195). -/
def v1_64 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Resh, .Vav, .Mem, .Mem, .KafFinal],
    [.Alef, .Vav, .Dalet, .He],
    [.Shin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Pe, .Lamed, .Alef],
    [.Ayin, .Tsadi, .Vav, .Tav],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Alef, .Mem, .Vav, .Nun, .He],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 50 ∧ verseTotal .Hebrew v1_64 = 3195 := ⟨rfl, rfl⟩

/-- Isaiah 25:2 (Pym 50, 3104). -/
def v1_65 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Tav],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Lamed, .Gimel, .Lamed],
    [.Qof, .Resh, .Yod, .He],
    [.Bet, .Tsadi, .Vav, .Resh, .He],
    [.Lamed, .Mem, .Pe, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Vav, .NunFinal],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Nun, .He]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 50 ∧ verseTotal .Hebrew v1_65 = 3104 := ⟨rfl, rfl⟩

/-- Isaiah 25:3 (Pym 34, 1855). -/
def v1_66 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Kaf, .Bet, .Dalet, .Vav, .KafFinal],
    [.Ayin, .MemFinal],
    [.Ayin, .Zayin],
    [.Qof, .Resh, .Yod, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Yod, .Yod, .Resh, .Alef, .Vav, .KafFinal]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 34 ∧ verseTotal .Hebrew v1_66 = 1855 := ⟨rfl, rfl⟩

/-- Isaiah 25:4 (Pym 60, 3203). -/
def v1_67 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .Tav],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Lamed, .Dalet, .Lamed],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Lamed, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Het, .Samekh, .He],
    [.Mem, .Zayin, .Resh, .MemFinal],
    [.Tsadi, .Lamed],
    [.Mem, .Het, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Kaf, .Zayin, .Resh, .MemFinal],
    [.Qof, .Yod, .Resh]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 60 ∧ verseTotal .Hebrew v1_67 = 3203 := ⟨rfl, rfl⟩

/-- Isaiah 25:5 (Pym 44, 2768). -/
def v1_68 : VerseOf .Hebrew := [
    [.Kaf, .Het, .Resh, .Bet],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Kaf, .Nun, .Yod, .Ayin],
    [.Het, .Resh, .Bet],
    [.Bet, .Tsadi, .Lamed],
    [.Ayin, .Bet],
    [.Zayin, .Mem, .Yod, .Resh],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Yod, .Ayin, .Nun, .He]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 44 ∧ verseTotal .Hebrew v1_68 = 2768 := ⟨rfl, rfl⟩

/-- Isaiah 25:6 (Pym 66, 5360). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.He, .Zayin, .He],
    [.Mem, .Shin, .Tav, .He],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Het, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Mem, .Zayin, .Qof, .Qof, .Yod, .MemFinal]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 66 ∧ verseTotal .Hebrew v1_69 = 5360 := ⟨rfl, rfl⟩

/-- Isaiah 25:7 (Pym 51, 1383). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Lamed, .Ayin],
    [.Bet, .He, .Resh],
    [.He, .Zayin, .He],
    [.Pe, .Nun, .Yod],
    [.He, .Lamed, .Vav, .Tet],
    [.He, .Lamed, .Vav, .Tet],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Samekh, .Kaf, .He],
    [.He, .Nun, .Samekh, .Vav, .Kaf, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 51 ∧ verseTotal .Hebrew v1_70 = 1383 := ⟨rfl, rfl⟩

/-- Isaiah 25:8 (Pym 66, 3208). -/
def v1_71 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Ayin],
    [.He, .Mem, .Vav, .Tav],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Vav, .Mem, .Het, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Mem, .Ayin, .He],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .Pe, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Samekh, .Yod, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 66 ∧ verseTotal .Hebrew v1_71 = 3208 := ⟨rfl, rfl⟩

/-- Isaiah 25:9 (Pym 69, 2709). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.He, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Zayin, .He],
    [.Qof, .Vav, .Yod, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav],
    [.Zayin, .He],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Yod, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Nun, .Gimel, .Yod, .Lamed, .He],
    [.Vav, .Nun, .Shin, .Mem, .Het, .He],
    [.Bet, .Yod, .Shin, .Vav, .Ayin, .Tav, .Vav]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 69 ∧ verseTotal .Hebrew v1_72 = 2709 := ⟨rfl, rfl⟩

/-- Isaiah 25:10 (Pym 49, 3015). -/
def v1_73 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Nun, .Vav, .Het],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Nun, .Dalet, .Vav, .Shin],
    [.Mem, .Vav, .Alef, .Bet],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Kaf, .He, .Dalet, .Vav, .Shin],
    [.Mem, .Tav, .Bet, .NunFinal],
    [.Bet, .Mem, .Yod],
    [.Mem, .Dalet, .Mem, .Nun, .He]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 49 ∧ verseTotal .Hebrew v1_73 = 3015 := ⟨rfl, rfl⟩

/-- Isaiah 25:11 (Pym 52, 4695). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Resh, .Shin],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Pe, .Resh, .Shin],
    [.He, .Shin, .Het, .He],
    [.Lamed, .Shin, .Het, .Vav, .Tav],
    [.Vav, .He, .Shin, .Pe, .Yod, .Lamed],
    [.Gimel, .Alef, .Vav, .Tav, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Dalet, .Yod, .Vav]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 52 ∧ verseTotal .Hebrew v1_74 = 4695 := ⟨rfl, rfl⟩

/-- Isaiah 25:12 (Pym 36, 2738). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Tsadi, .Resh],
    [.Mem, .Shin, .Gimel, .Bet],
    [.Het, .Vav, .Mem, .Tav, .Yod, .KafFinal],
    [.He, .Shin, .Het],
    [.He, .Shin, .Pe, .Yod, .Lamed],
    [.He, .Gimel, .Yod, .Ayin],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Pe, .Resh]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 36 ∧ verseTotal .Hebrew v1_75 = 2738 := ⟨rfl, rfl⟩

/-- Isaiah 26:1 (Pym 53, 3504). -/
def v1_76 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Vav, .Shin, .Resh],
    [.He, .Shin, .Yod, .Resh],
    [.He, .Zayin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Yod, .Resh],
    [.Ayin, .Zayin],
    [.Lamed, .Nun, .Vav],
    [.Yod, .Shin, .Vav, .Ayin, .He],
    [.Yod, .Shin, .Yod, .Tav],
    [.Het, .Vav, .Mem, .Vav, .Tav],
    [.Vav, .Het, .Lamed]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 53 ∧ verseTotal .Hebrew v1_76 = 3504 := ⟨rfl, rfl⟩

/-- Isaiah 26:2 (Pym 28, 2037). -/
def v1_77 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het, .Vav],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .Vav, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Shin, .Mem, .Resh],
    [.Alef, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 28 ∧ verseTotal .Hebrew v1_77 = 2037 := ⟨rfl, rfl⟩

/-- Isaiah 26:3 (Pym 26, 1945). -/
def v1_78 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Resh],
    [.Samekh, .Mem, .Vav, .KafFinal],
    [.Tav, .Tsadi, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .KafFinal],
    [.Bet, .Tet, .Vav, .Het]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 26 ∧ verseTotal .Hebrew v1_78 = 1945 := ⟨rfl, rfl⟩

/-- Isaiah 26:4 (Pym 32, 776). -/
def v1_79 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Het, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Ayin, .Dalet, .Yod],
    [.Ayin, .Dalet],
    [.Kaf, .Yod],
    [.Bet, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .Resh],
    [.Ayin, .Vav, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 32 ∧ verseTotal .Hebrew v1_79 = 776 := ⟨rfl, rfl⟩

/-- Isaiah 26:5 (Pym 51, 3483). -/
def v1_80 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Shin, .Het],
    [.Yod, .Shin, .Bet, .Yod],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Qof, .Resh, .Yod, .He],
    [.Nun, .Shin, .Gimel, .Bet, .He],
    [.Yod, .Shin, .Pe, .Yod, .Lamed, .Nun, .He],
    [.Yod, .Shin, .Pe, .Yod, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Gimel, .Yod, .Ayin, .Nun, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Pe, .Resh]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 51 ∧ verseTotal .Hebrew v1_80 = 3483 := ⟨rfl, rfl⟩

/-- Isaiah 26:6 (Pym 24, 1645). -/
def v1_81 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Mem, .Samekh, .Nun, .He],
    [.Resh, .Gimel, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Ayin, .Nun, .Yod],
    [.Pe, .Ayin, .Mem, .Yod],
    [.Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 24 ∧ verseTotal .Hebrew v1_81 = 1645 := ⟨rfl, rfl⟩

/-- Isaiah 26:7 (Pym 29, 2470). -/
def v1_82 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Het],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Resh],
    [.Mem, .Ayin, .Gimel, .Lamed],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Tav, .Pe, .Lamed, .Samekh]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 29 ∧ verseTotal .Hebrew v1_82 = 2470 := ⟨rfl, rfl⟩

/-- Isaiah 26:8 (Pym 38, 2877). -/
def v1_83 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Alef, .Resh, .Het],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Yod, .Nun, .Vav, .KafFinal],
    [.Lamed, .Shin, .Mem, .KafFinal],
    [.Vav, .Lamed, .Zayin, .Kaf, .Resh, .KafFinal],
    [.Tav, .Alef, .Vav, .Tav],
    [.Nun, .Pe, .Shin]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 38 ∧ verseTotal .Hebrew v1_83 = 2877 := ⟨rfl, rfl⟩

/-- Isaiah 26:9 (Pym 61, 4471). -/
def v1_84 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Vav, .Yod, .Tav, .Yod, .KafFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .PeFinal],
    [.Resh, .Vav, .Het, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Alef, .Shin, .Het, .Resh, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Dalet, .Qof],
    [.Lamed, .Mem, .Dalet, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Tav, .Bet, .Lamed]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 61 ∧ verseTotal .Hebrew v1_84 = 4471 := ⟨rfl, rfl⟩

/-- Isaiah 26:10 (Pym 42, 2521). -/
def v1_85 : VerseOf .Hebrew := [
    [.Yod, .Het, .NunFinal],
    [.Resh, .Shin, .Ayin],
    [.Bet, .Lamed],
    [.Lamed, .Mem, .Dalet],
    [.Tsadi, .Dalet, .Qof],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Kaf, .Het, .Vav, .Tav],
    [.Yod, .Ayin, .Vav, .Lamed],
    [.Vav, .Bet, .Lamed],
    [.Yod, .Resh, .Alef, .He],
    [.Gimel, .Alef, .Vav, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 42 ∧ verseTotal .Hebrew v1_85 = 2521 := ⟨rfl, rfl⟩

/-- Isaiah 26:11 (Pym 46, 2637). -/
def v1_86 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Resh, .Mem, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Lamed],
    [.Yod, .Het, .Zayin, .Yod, .Vav, .NunFinal],
    [.Yod, .Het, .Zayin, .Vav],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Qof, .Nun, .Alef, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .PeFinal],
    [.Alef, .Shin],
    [.Tsadi, .Resh, .Yod, .KafFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .MemFinal]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 46 ∧ verseTotal .Hebrew v1_86 = 2637 := ⟨rfl, rfl⟩

/-- Isaiah 26:12 (Pym 34, 2933). -/
def v1_87 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Pe, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Lamed, .Nun, .Vav]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 34 ∧ verseTotal .Hebrew v1_87 = 2933 := ⟨rfl, rfl⟩

/-- Isaiah 26:13 (Pym 39, 1565). -/
def v1_88 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Ayin, .Lamed, .Vav, .Nun, .Vav],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Zayin, .Vav, .Lamed, .Tav, .KafFinal],
    [.Lamed, .Bet, .Dalet],
    [.Bet, .KafFinal],
    [.Nun, .Zayin, .Kaf, .Yod, .Resh],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 39 ∧ verseTotal .Hebrew v1_88 = 1565 := ⟨rfl, rfl⟩

/-- Isaiah 26:14 (Pym 48, 3325). -/
def v1_89 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Yod, .MemFinal],
    [.Bet, .Lamed],
    [.Yod, .Het, .Yod, .Vav],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Bet, .Lamed],
    [.Yod, .Qof, .Mem, .Vav],
    [.Lamed, .Kaf, .NunFinal],
    [.Pe, .Qof, .Dalet, .Tav],
    [.Vav, .Tav, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .Tav, .Alef, .Bet, .Dalet],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Mem, .Vav]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 48 ∧ verseTotal .Hebrew v1_89 = 3325 := ⟨rfl, rfl⟩

/-- Isaiah 26:15 (Pym 38, 2955). -/
def v1_90 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Pe, .Tav],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Pe, .Tav],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Nun, .Kaf, .Bet, .Dalet, .Tav],
    [.Resh, .Het, .Qof, .Tav],
    [.Kaf, .Lamed],
    [.Qof, .Tsadi, .Vav, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 38 ∧ verseTotal .Hebrew v1_90 = 2955 := ⟨rfl, rfl⟩

/-- Isaiah 26:16 (Pym 27, 1514). -/
def v1_91 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Resh],
    [.Pe, .Qof, .Dalet, .Vav, .KafFinal],
    [.Tsadi, .Qof, .Vav, .NunFinal],
    [.Lamed, .Het, .Shin],
    [.Mem, .Vav, .Samekh, .Resh, .KafFinal],
    [.Lamed, .Mem, .Vav]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 27 ∧ verseTotal .Hebrew v1_91 = 1514 := ⟨rfl, rfl⟩

/-- Isaiah 26:17 (Pym 45, 2911). -/
def v1_92 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Vav],
    [.He, .Resh, .He],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Lamed, .Lamed, .Dalet, .Tav],
    [.Tav, .Het, .Yod, .Lamed],
    [.Tav, .Zayin, .Ayin, .Qof],
    [.Bet, .Het, .Bet, .Lamed, .Yod, .He],
    [.Kaf, .NunFinal],
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 45 ∧ verseTotal .Hebrew v1_92 = 2911 := ⟨rfl, rfl⟩

/-- Isaiah 26:18 (Pym 48, 3197). -/
def v1_93 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod, .Nun, .Vav],
    [.Het, .Lamed, .Nun, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Yod, .Lamed, .Dalet, .Nun, .Vav],
    [.Resh, .Vav, .Het],
    [.Yod, .Shin, .Vav, .Ayin, .Tav],
    [.Bet, .Lamed],
    [.Nun, .Ayin, .Shin, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Lamed],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Tav, .Bet, .Lamed]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 48 ∧ verseTotal .Hebrew v1_93 = 3197 := ⟨rfl, rfl⟩

/-- Isaiah 26:19 (Pym 60, 4344). -/
def v1_94 : VerseOf .Hebrew := [
    [.Yod, .Het, .Yod, .Vav],
    [.Mem, .Tav, .Yod, .KafFinal],
    [.Nun, .Bet, .Lamed, .Tav, .Yod],
    [.Yod, .Qof, .Vav, .Mem, .Vav, .NunFinal],
    [.He, .Qof, .Yod, .Tsadi, .Vav],
    [.Vav, .Resh, .Nun, .Nun, .Vav],
    [.Shin, .Kaf, .Nun, .Yod],
    [.Ayin, .Pe, .Resh],
    [.Kaf, .Yod],
    [.Tet, .Lamed],
    [.Alef, .Vav, .Resh, .Tav],
    [.Tet, .Lamed, .KafFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Tav, .Pe, .Yod, .Lamed]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 60 ∧ verseTotal .Hebrew v1_94 = 4344 := ⟨rfl, rfl⟩

/-- Isaiah 26:20 (Pym 46, 2157). -/
def v1_95 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Alef],
    [.Bet, .Het, .Dalet, .Resh, .Yod, .KafFinal],
    [.Vav, .Samekh, .Gimel, .Resh],
    [.Dalet, .Lamed, .Tav, .Yod, .KafFinal],
    [.Bet, .Ayin, .Dalet, .KafFinal],
    [.Het, .Bet, .Yod],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Resh, .Gimel, .Ayin],
    [.Ayin, .Dalet],
    [.Yod, .Ayin, .Bet, .Vav, .Resh],
    [.Zayin, .Ayin, .MemFinal]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 46 ∧ verseTotal .Hebrew v1_95 = 2157 := ⟨rfl, rfl⟩

/-- Isaiah 26:21 (Pym 69, 3644). -/
def v1_96 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav],
    [.Lamed, .Pe, .Qof, .Dalet],
    [.Ayin, .Vav, .NunFinal],
    [.Yod, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Gimel, .Lamed, .Tav, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Samekh, .He],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Resh, .Vav, .Gimel, .Yod, .He]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 69 ∧ verseTotal .Hebrew v1_96 = 3644 := ⟨rfl, rfl⟩

/-- Isaiah 27:1 (Pym 85, 5576). -/
def v1_97 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Het, .Resh, .Bet, .Vav],
    [.He, .Qof, .Shin, .He],
    [.Vav, .He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .He, .Het, .Zayin, .Qof, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Vav, .Yod, .Tav, .NunFinal],
    [.Nun, .Het, .Shin],
    [.Bet, .Resh, .Het],
    [.Vav, .Ayin, .Lamed],
    [.Lamed, .Vav, .Yod, .Tav, .NunFinal],
    [.Nun, .Het, .Shin],
    [.Ayin, .Qof, .Lamed, .Tav, .Vav, .NunFinal],
    [.Vav, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.He, .Tav, .Nun, .Yod, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .MemFinal]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 85 ∧ verseTotal .Hebrew v1_97 = 5576 := ⟨rfl, rfl⟩

/-- Isaiah 27:2 (Pym 19, 548). -/
def v1_98 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Resh, .MemFinal],
    [.Het, .Mem, .Dalet],
    [.Ayin, .Nun, .Vav],
    [.Lamed, .He]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 19 ∧ verseTotal .Hebrew v1_98 = 548 := ⟨rfl, rfl⟩

/-- Isaiah 27:3 (Pym 45, 2163). -/
def v1_99 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tsadi, .Resh, .He],
    [.Lamed, .Resh, .Gimel, .Ayin, .Yod, .MemFinal],
    [.Alef, .Shin, .Qof, .Nun, .He],
    [.Pe, .NunFinal],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Alef, .Tsadi, .Resh, .Nun, .He]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 45 ∧ verseTotal .Hebrew v1_99 = 2163 := ⟨rfl, rfl⟩

/-- Isaiah 27:4 (Pym 44, 3150). -/
def v1_100 : VerseOf .Hebrew := [
    [.Het, .Mem, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Yod],
    [.Mem, .Yod],
    [.Yod, .Tav, .Nun, .Nun, .Yod],
    [.Shin, .Mem, .Yod, .Resh],
    [.Shin, .Yod, .Tav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Pe, .Shin, .Ayin, .He],
    [.Bet, .He],
    [.Alef, .Tsadi, .Yod, .Tav, .Nun, .He],
    [.Yod, .Het, .Dalet]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 44 ∧ verseTotal .Hebrew v1_100 = 3150 := ⟨rfl, rfl⟩

/-- Isaiah 27:5 (Pym 32, 1869). -/
def v1_101 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Yod, .Het, .Zayin, .Qof],
    [.Bet, .Mem, .Ayin, .Vav, .Zayin, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Yod]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 32 ∧ verseTotal .Hebrew v1_101 = 1869 := ⟨rfl, rfl⟩

/-- Isaiah 27:6 (Pym 42, 3203). -/
def v1_102 : VerseOf .Hebrew := [
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Yod, .Shin, .Resh, .Shin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Yod, .Tsadi, .Yod, .TsadiFinal],
    [.Vav, .Pe, .Resh, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Pe, .Nun, .Yod],
    [.Tav, .Bet, .Lamed],
    [.Tav, .Nun, .Vav, .Bet, .He]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 42 ∧ verseTotal .Hebrew v1_102 = 3203 := ⟨rfl, rfl⟩

/-- Isaiah 27:7 (Pym 27, 1293). -/
def v1_103 : VerseOf .Hebrew := [
    [.He, .Kaf, .Mem, .Kaf, .Tav],
    [.Mem, .Kaf, .He, .Vav],
    [.He, .Kaf, .He, .Vav],
    [.Alef, .MemFinal],
    [.Kaf, .He, .Resh, .Gimel],
    [.He, .Resh, .Gimel, .Yod, .Vav],
    [.He, .Resh, .Gimel]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 27 ∧ verseTotal .Hebrew v1_103 = 1293 := ⟨rfl, rfl⟩

/-- Isaiah 27:8 (Pym 37, 1998). -/
def v1_104 : VerseOf .Hebrew := [
    [.Bet, .Samekh, .Alef, .Samekh, .Alef, .He],
    [.Bet, .Shin, .Lamed, .Het, .He],
    [.Tav, .Resh, .Yod, .Bet, .Nun, .He],
    [.He, .Gimel, .He],
    [.Bet, .Resh, .Vav, .Het, .Vav],
    [.He, .Qof, .Shin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 37 ∧ verseTotal .Hebrew v1_104 = 1998 := ⟨rfl, rfl⟩

/-- Isaiah 27:9 (Pym 79, 4543). -/
def v1_105 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Zayin, .He],
    [.Kaf, .Lamed],
    [.Pe, .Resh, .Yod],
    [.He, .Samekh, .Resh],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Bet, .Shin, .Vav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Bet, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Alef, .Bet, .Nun, .Yod],
    [.Gimel, .Resh],
    [.Mem, .Nun, .Pe, .Tsadi, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Mem, .Vav],
    [.Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 79 ∧ verseTotal .Hebrew v1_105 = 4543 := ⟨rfl, rfl⟩

/-- Isaiah 27:10 (Pym 55, 3125). -/
def v1_106 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Bet, .Tsadi, .Vav, .Resh, .He],
    [.Bet, .Dalet, .Dalet],
    [.Nun, .Vav, .He],
    [.Mem, .Shin, .Lamed, .Het],
    [.Vav, .Nun, .Ayin, .Zayin, .Bet],
    [.Kaf, .Mem, .Dalet, .Bet, .Resh],
    [.Shin, .MemFinal],
    [.Yod, .Resh, .Ayin, .He],
    [.Ayin, .Gimel, .Lamed],
    [.Vav, .Shin, .MemFinal],
    [.Yod, .Resh, .Bet, .TsadiFinal],
    [.Vav, .Kaf, .Lamed, .He],
    [.Samekh, .Ayin, .Pe, .Yod, .He]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 55 ∧ verseTotal .Hebrew v1_106 = 3125 := ⟨rfl, rfl⟩

/-- Isaiah 27:11 (Pym 75, 5568). -/
def v1_107 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Bet, .Shin],
    [.Qof, .Tsadi, .Yod, .Resh, .He],
    [.Tav, .Shin, .Bet, .Resh, .Nun, .He],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav, .Tav],
    [.Mem, .Alef, .Yod, .Resh, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Het, .Mem, .Nun, .Vav],
    [.Ayin, .Shin, .He, .Vav],
    [.Vav, .Yod, .Tsadi, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Het, .Nun, .Nun, .Vav]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 75 ∧ verseTotal .Hebrew v1_107 = 5568 := ⟨rfl, rfl⟩

/-- Isaiah 27:12 (Pym 63, 3381). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Het, .Bet, .Tet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Bet, .Lamed, .Tav],
    [.He, .Nun, .He, .Resh],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Lamed, .Qof, .Tet, .Vav],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 63 ∧ verseTotal .Hebrew v1_108 = 3381 := ⟨rfl, rfl⟩

/-- Isaiah 27:13 (Pym 85, 4976). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Tav, .Qof, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Alef, .Vav],
    [.He, .Alef, .Bet, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .He, .Nun, .Dalet, .Het, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .He, .Resh],
    [.He, .Qof, .Dalet, .Shin],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 85 ∧ verseTotal .Hebrew v1_109 = 4976 := ⟨rfl, rfl⟩

/-- Isaiah 28:1 (Pym 60, 5155). -/
def v1_110 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Gimel, .Alef, .Vav, .Tav],
    [.Shin, .Kaf, .Resh, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Yod, .TsadiFinal],
    [.Nun, .Bet, .Lamed],
    [.Tsadi, .Bet, .Yod],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Gimel, .Yod, .Alef],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Mem, .Yod],
    [.Yod, .Yod, .NunFinal]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 60 ∧ verseTotal .Hebrew v1_110 = 5155 := ⟨rfl, rfl⟩

/-- Isaiah 28:2 (Pym 57, 3049). -/
def v1_111 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Het, .Zayin, .Qof],
    [.Vav, .Alef, .Mem, .TsadiFinal],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Zayin, .Resh, .MemFinal],
    [.Bet, .Resh, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Qof, .Tet, .Bet],
    [.Kaf, .Zayin, .Resh, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .Bet, .Yod, .Resh, .Yod, .MemFinal],
    [.Shin, .Tet, .Pe, .Yod, .MemFinal],
    [.He, .Nun, .Yod, .Het],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Dalet]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 57 ∧ verseTotal .Hebrew v1_111 = 3049 := ⟨rfl, rfl⟩

/-- Isaiah 28:3 (Pym 30, 2996). -/
def v1_112 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Tav, .Resh, .Mem, .Samekh, .Nun, .He],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Gimel, .Alef, .Vav, .Tav],
    [.Shin, .Kaf, .Vav, .Resh, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 30 ∧ verseTotal .Hebrew v1_112 = 2996 := ⟨rfl, rfl⟩

/-- Isaiah 28:4 (Pym 80, 6249). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Tsadi, .Yod, .Tsadi, .Tav],
    [.Nun, .Bet, .Lamed],
    [.Tsadi, .Bet, .Yod],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Gimel, .Yod, .Alef],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Kaf, .Bet, .Kaf, .Vav, .Resh, .He],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Qof, .Yod, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Alef, .He],
    [.He, .Resh, .Alef, .He],
    [.Alef, .Vav, .Tav, .He],
    [.Bet, .Ayin, .Vav, .Dalet, .He],
    [.Bet, .Kaf, .Pe, .Vav],
    [.Yod, .Bet, .Lamed, .Ayin, .Nun, .He]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 80 ∧ verseTotal .Hebrew v1_113 = 6249 := ⟨rfl, rfl⟩

/-- Isaiah 28:5 (Pym 48, 3590). -/
def v1_114 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Ayin, .Tet, .Resh, .Tav],
    [.Tsadi, .Bet, .Yod],
    [.Vav, .Lamed, .Tsadi, .Pe, .Yod, .Resh, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .He],
    [.Lamed, .Shin, .Alef, .Resh],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 48 ∧ verseTotal .Hebrew v1_114 = 3590 := ⟨rfl, rfl⟩

/-- Isaiah 28:6 (Pym 42, 2873). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Resh, .Vav, .Het],
    [.Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Yod, .Vav, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Lamed, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Mem, .Shin, .Yod, .Bet, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Shin, .Ayin, .Resh, .He]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 42 ∧ verseTotal .Hebrew v1_115 = 2873 := ⟨rfl, rfl⟩

/-- Isaiah 28:7 (Pym 72, 4727). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Bet, .Yod, .Yod, .NunFinal],
    [.Shin, .Gimel, .Vav],
    [.Vav, .Bet, .Shin, .Kaf, .Resh],
    [.Tav, .Ayin, .Vav],
    [.Kaf, .He, .NunFinal],
    [.Vav, .Nun, .Bet, .Yod, .Alef],
    [.Shin, .Gimel, .Vav],
    [.Bet, .Shin, .Kaf, .Resh],
    [.Nun, .Bet, .Lamed, .Ayin, .Vav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Yod, .NunFinal],
    [.Tav, .Ayin, .Vav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Kaf, .Resh],
    [.Shin, .Gimel, .Vav],
    [.Bet, .Resh, .Alef, .He],
    [.Pe, .Qof, .Vav],
    [.Pe, .Lamed, .Yod, .Lamed, .Yod, .He]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 72 ∧ verseTotal .Hebrew v1_116 = 4727 := ⟨rfl, rfl⟩

/-- Isaiah 28:8 (Pym 27, 1386). -/
def v1_117 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Qof, .Yod, .Alef],
    [.Tsadi, .Alef, .He],
    [.Bet, .Lamed, .Yod],
    [.Mem, .Qof, .Vav, .MemFinal]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 27 ∧ verseTotal .Hebrew v1_117 = 1386 := ⟨rfl, rfl⟩

/-- Isaiah 28:9 (Pym 44, 2854). -/
def v1_118 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Yod, .Vav, .Resh, .He],
    [.Dalet, .Ayin, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Shin, .Mem, .Vav, .Ayin, .He],
    [.Gimel, .Mem, .Vav, .Lamed, .Yod],
    [.Mem, .Het, .Lamed, .Bet],
    [.Ayin, .Tav, .Yod, .Qof, .Yod],
    [.Mem, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 44 ∧ verseTotal .Hebrew v1_118 = 2854 := ⟨rfl, rfl⟩

/-- Isaiah 28:10 (Pym 34, 2212). -/
def v1_119 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tsadi, .Vav],
    [.Lamed, .Tsadi, .Vav],
    [.Tsadi, .Vav],
    [.Lamed, .Tsadi, .Vav],
    [.Qof, .Vav],
    [.Lamed, .Qof, .Vav],
    [.Qof, .Vav],
    [.Lamed, .Qof, .Vav],
    [.Zayin, .Ayin, .Yod, .Resh],
    [.Shin, .MemFinal],
    [.Zayin, .Ayin, .Yod, .Resh],
    [.Shin, .MemFinal]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 34 ∧ verseTotal .Hebrew v1_119 = 2212 := ⟨rfl, rfl⟩

/-- Isaiah 28:11 (Pym 32, 1912). -/
def v1_120 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Lamed, .Ayin, .Gimel, .Yod],
    [.Shin, .Pe, .He],
    [.Vav, .Bet, .Lamed, .Shin, .Vav, .NunFinal],
    [.Alef, .Het, .Resh, .Tav],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 32 ∧ verseTotal .Hebrew v1_120 = 1912 := ⟨rfl, rfl⟩

/-- Isaiah 28:12 (Pym 50, 2819). -/
def v1_121 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.He, .Mem, .Nun, .Vav, .Het, .He],
    [.He, .Nun, .Yod, .Het, .Vav],
    [.Lamed, .Ayin, .Yod, .PeFinal],
    [.Vav, .Zayin, .Alef, .Tav],
    [.He, .Mem, .Resh, .Gimel, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Vav, .Alef],
    [.Shin, .Mem, .Vav, .Ayin]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 50 ∧ verseTotal .Hebrew v1_121 = 2819 := ⟨rfl, rfl⟩

/-- Isaiah 28:13 (Pym 81, 4496). -/
def v1_122 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav],
    [.Lamed, .Tsadi, .Vav],
    [.Tsadi, .Vav],
    [.Lamed, .Tsadi, .Vav],
    [.Qof, .Vav],
    [.Lamed, .Qof, .Vav],
    [.Qof, .Vav],
    [.Lamed, .Qof, .Vav],
    [.Zayin, .Ayin, .Yod, .Resh],
    [.Shin, .MemFinal],
    [.Zayin, .Ayin, .Yod, .Resh],
    [.Shin, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Kaf, .Shin, .Lamed, .Vav],
    [.Alef, .Het, .Vav, .Resh],
    [.Vav, .Nun, .Shin, .Bet, .Resh, .Vav],
    [.Vav, .Nun, .Vav, .Qof, .Shin, .Vav],
    [.Vav, .Nun, .Lamed, .Kaf, .Dalet, .Vav]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 81 ∧ verseTotal .Hebrew v1_122 = 4496 := ⟨rfl, rfl⟩

/-- Isaiah 28:14 (Pym 42, 2886). -/
def v1_123 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Lamed, .Tsadi, .Vav, .NunFinal],
    [.Mem, .Shin, .Lamed, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 42 ∧ verseTotal .Hebrew v1_123 = 2886 := ⟨rfl, rfl⟩

/-- Isaiah 28:15 (Pym 81, 6870). -/
def v1_124 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Kaf, .Resh, .Tav, .Nun, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Mem, .Vav, .Tav],
    [.Vav, .Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Het, .Zayin, .He],
    [.Shin, .Yod, .Tet],
    [.Shin, .Vav, .Tet, .PeFinal],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Nun, .Vav],
    [.Kaf, .Zayin, .Bet],
    [.Mem, .Het, .Samekh, .Nun, .Vav],
    [.Vav, .Bet, .Shin, .Qof, .Resh],
    [.Nun, .Samekh, .Tav, .Resh, .Nun, .Vav]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 81 ∧ verseTotal .Hebrew v1_124 = 6870 := ⟨rfl, rfl⟩

/-- Isaiah 28:16 (Pym 64, 2935). -/
def v1_125 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Yod, .Samekh, .Dalet],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Bet, .NunFinal],
    [.Bet, .Het, .NunFinal],
    [.Pe, .Nun, .Tav],
    [.Yod, .Qof, .Resh, .Tav],
    [.Mem, .Vav, .Samekh, .Dalet],
    [.Mem, .Vav, .Samekh, .Dalet],
    [.He, .Mem, .Alef, .Mem, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .Shin]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 64 ∧ verseTotal .Hebrew v1_125 = 2935 := ⟨rfl, rfl⟩

/-- Isaiah 28:17 (Pym 49, 4026). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Qof, .Vav],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Lamed, .Mem, .Shin, .Qof, .Lamed, .Tav],
    [.Vav, .Yod, .Ayin, .He],
    [.Bet, .Resh, .Dalet],
    [.Mem, .Het, .Samekh, .He],
    [.Kaf, .Zayin, .Bet],
    [.Vav, .Samekh, .Tav, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Tet, .Pe, .Vav]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 49 ∧ verseTotal .Hebrew v1_126 = 4026 := ⟨rfl, rfl⟩

/-- Isaiah 28:18 (Pym 60, 5526). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.Bet, .Resh, .Yod, .Tav, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Vav, .Tav],
    [.Vav, .Het, .Zayin, .Vav, .Tav, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Shin, .Vav, .Tet],
    [.Shin, .Vav, .Tet, .PeFinal],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Vav],
    [.Lamed, .Mem, .Resh, .Mem, .Samekh]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 60 ∧ verseTotal .Hebrew v1_127 = 5526 := ⟨rfl, rfl⟩

/-- Isaiah 28:19 (Pym 57, 2874). -/
def v1_128 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Yod],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Yod, .Qof, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Vav, .Bet, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .He, .Yod, .He],
    [.Resh, .Qof],
    [.Zayin, .Vav, .Ayin, .He],
    [.He, .Bet, .Yod, .NunFinal],
    [.Shin, .Mem, .Vav, .Ayin, .He]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 57 ∧ verseTotal .Hebrew v1_128 = 2874 := ⟨rfl, rfl⟩

/-- Isaiah 28:20 (Pym 30, 2626). -/
def v1_129 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Tsadi, .Resh],
    [.He, .Mem, .Tsadi, .Ayin],
    [.Mem, .He, .Shin, .Tav, .Resh, .Ayin],
    [.Vav, .He, .Mem, .Samekh, .Kaf, .He],
    [.Tsadi, .Resh, .He],
    [.Kaf, .He, .Tav, .Kaf, .Nun, .Samekh]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 30 ∧ verseTotal .Hebrew v1_129 = 2626 := ⟨rfl, rfl⟩

/-- Isaiah 28:21 (Pym 69, 4656). -/
def v1_130 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He, .Resh],
    [.Pe, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Ayin, .Mem, .Qof],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Yod, .Resh, .Gimel, .Zayin],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Ayin, .Shin, .He, .Vav],
    [.Zayin, .Resh],
    [.Mem, .Ayin, .Shin, .He, .Vav],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav],
    [.Nun, .Kaf, .Resh, .Yod, .He],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 69 ∧ verseTotal .Hebrew v1_130 = 4656 := ⟨rfl, rfl⟩

/-- Isaiah 28:22 (Pym 67, 4912). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Lamed, .Vav, .Tsadi, .Tsadi, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Het, .Zayin, .Qof, .Vav],
    [.Mem, .Vav, .Samekh, .Resh, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .He],
    [.Vav, .Nun, .Het, .Resh, .Tsadi, .He],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Mem, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 67 ∧ verseTotal .Hebrew v1_131 = 4912 := ⟨rfl, rfl⟩

/-- Isaiah 28:23 (Pym 31, 2143). -/
def v1_132 : VerseOf .Hebrew := [
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Qof, .Vav, .Lamed, .Yod],
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Mem, .Resh, .Tav, .Yod]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 31 ∧ verseTotal .Hebrew v1_132 = 2143 := ⟨rfl, rfl⟩

/-- Isaiah 28:24 (Pym 33, 2727). -/
def v1_133 : VerseOf .Hebrew := [
    [.He, .Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Het, .Resh, .Shin],
    [.He, .Het, .Resh, .Shin],
    [.Lamed, .Zayin, .Resh, .Ayin],
    [.Yod, .Pe, .Tav, .Het],
    [.Vav, .Yod, .Shin, .Dalet, .Dalet],
    [.Alef, .Dalet, .Mem, .Tav, .Vav]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 33 ∧ verseTotal .Hebrew v1_133 = 2727 := ⟨rfl, rfl⟩

/-- Isaiah 28:25 (Pym 58, 3988). -/
def v1_134 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .MemFinal],
    [.Shin, .Vav, .He],
    [.Pe, .Nun, .Yod, .He],
    [.Vav, .He, .Pe, .Yod, .TsadiFinal],
    [.Qof, .Tsadi, .Het],
    [.Vav, .Kaf, .Mem, .NunFinal],
    [.Yod, .Zayin, .Resh, .Qof],
    [.Vav, .Shin, .MemFinal],
    [.Het, .Tet, .He],
    [.Shin, .Vav, .Resh, .He],
    [.Vav, .Shin, .Ayin, .Resh, .He],
    [.Nun, .Samekh, .Mem, .NunFinal],
    [.Vav, .Kaf, .Samekh, .Mem, .Tav],
    [.Gimel, .Bet, .Lamed, .Tav, .Vav]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 58 ∧ verseTotal .Hebrew v1_134 = 3988 := ⟨rfl, rfl⟩

/-- Isaiah 28:26 (Pym 20, 1065). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh, .Vav],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Yod, .Vav, .Resh, .Nun, .Vav]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 20 ∧ verseTotal .Hebrew v1_135 = 1065 := ⟨rfl, rfl⟩

/-- Isaiah 28:27 (Pym 55, 2166). -/
def v1_136 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh, .Vav, .TsadiFinal],
    [.Yod, .Vav, .Dalet, .Shin],
    [.Qof, .Tsadi, .Het],
    [.Vav, .Alef, .Vav, .Pe, .NunFinal],
    [.Ayin, .Gimel, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Mem, .NunFinal],
    [.Yod, .Vav, .Samekh, .Bet],
    [.Kaf, .Yod],
    [.Bet, .Mem, .Tet, .He],
    [.Yod, .Het, .Bet, .Tet],
    [.Qof, .Tsadi, .Het],
    [.Vav, .Kaf, .Mem, .NunFinal],
    [.Bet, .Shin, .Bet, .Tet]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 55 ∧ verseTotal .Hebrew v1_136 = 2166 := ⟨rfl, rfl⟩

/-- Isaiah 28:28 (Pym 51, 2593). -/
def v1_137 : VerseOf .Hebrew := [
    [.Lamed, .Het, .MemFinal],
    [.Yod, .Vav, .Dalet, .Qof],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Alef, .Dalet, .Vav, .Shin],
    [.Yod, .Dalet, .Vav, .Shin, .Nun, .Vav],
    [.Vav, .He, .Mem, .MemFinal],
    [.Gimel, .Lamed, .Gimel, .Lamed],
    [.Ayin, .Gimel, .Lamed, .Tav, .Vav],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Qof, .Nun, .Vav]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 51 ∧ verseTotal .Hebrew v1_137 = 2593 := ⟨rfl, rfl⟩

/-- Isaiah 28:29 (Pym 39, 2296). -/
def v1_138 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Tsadi, .Alef, .He],
    [.He, .Pe, .Lamed, .Yod, .Alef],
    [.Ayin, .Tsadi, .He],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Tav, .Vav, .Shin, .Yod, .He]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 39 ∧ verseTotal .Hebrew v1_138 = 2296 := ⟨rfl, rfl⟩

/-- Isaiah 29:1 (Pym 43, 2555). -/
def v1_139 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Alef, .Resh, .Yod, .Alef, .Lamed],
    [.Alef, .Resh, .Yod, .Alef, .Lamed],
    [.Qof, .Resh, .Yod, .Tav],
    [.Het, .Nun, .He],
    [.Dalet, .Vav, .Dalet],
    [.Samekh, .Pe, .Vav],
    [.Shin, .Nun, .He],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .He],
    [.Het, .Gimel, .Yod, .MemFinal],
    [.Yod, .Nun, .Qof, .Pe, .Vav]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 43 ∧ verseTotal .Hebrew v1_139 = 2555 := ⟨rfl, rfl⟩

/-- Isaiah 29:2 (Pym 42, 2591). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Yod, .Qof, .Vav, .Tav, .Yod],
    [.Lamed, .Alef, .Resh, .Yod, .Alef, .Lamed],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Tav, .Alef, .Nun, .Yod, .He],
    [.Vav, .Alef, .Nun, .Yod, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Yod],
    [.Kaf, .Alef, .Resh, .Yod, .Alef, .Lamed]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 42 ∧ verseTotal .Hebrew v1_140 = 2591 := ⟨rfl, rfl⟩

/-- Isaiah 29:3 (Pym 41, 3243). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Het, .Nun, .Yod, .Tav, .Yod],
    [.Kaf, .Dalet, .Vav, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Tsadi, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Tsadi, .Bet],
    [.Vav, .He, .Qof, .Yod, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Tav]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 41 ∧ verseTotal .Hebrew v1_141 = 3243 := ⟨rfl, rfl⟩

/-- Isaiah 29:4 (Pym 58, 5867). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Lamed, .Tav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Dalet, .Bet, .Resh, .Yod],
    [.Vav, .Mem, .Ayin, .Pe, .Resh],
    [.Tav, .Shin, .Het],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Vav, .Bet],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Vav, .Mem, .Ayin, .Pe, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Tav, .Tsadi, .Pe, .Tsadi, .PeFinal]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 58 ∧ verseTotal .Hebrew v1_142 = 5867 := ⟨rfl, rfl⟩

/-- Isaiah 29:5 (Pym 47, 2667). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Bet, .Qof],
    [.Dalet, .Qof],
    [.He, .Mem, .Vav, .NunFinal],
    [.Zayin, .Resh, .Yod, .KafFinal],
    [.Vav, .Kaf, .Mem, .TsadiFinal],
    [.Ayin, .Bet, .Resh],
    [.He, .Mem, .Vav, .NunFinal],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Pe, .Tav, .Ayin],
    [.Pe, .Tav, .Alef, .MemFinal]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 47 ∧ verseTotal .Hebrew v1_143 = 2667 := ⟨rfl, rfl⟩

/-- Isaiah 29:6 (Pym 53, 3232). -/
def v1_144 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Tav, .Pe, .Qof, .Dalet],
    [.Bet, .Resh, .Ayin, .MemFinal],
    [.Vav, .Bet, .Resh, .Ayin, .Shin],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Samekh, .Vav, .Pe, .He],
    [.Vav, .Samekh, .Ayin, .Resh, .He],
    [.Vav, .Lamed, .He, .Bet],
    [.Alef, .Shin],
    [.Alef, .Vav, .Kaf, .Lamed, .He]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 53 ∧ verseTotal .Hebrew v1_144 = 3232 := ⟨rfl, rfl⟩

/-- Isaiah 29:7 (Pym 64, 2025). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Het, .Lamed, .Vav, .MemFinal],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.He, .Mem, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Tsadi, .Bet, .Alef, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Yod, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Yod, .He],
    [.Vav, .Mem, .Tsadi, .Dalet, .Tav, .He],
    [.Vav, .He, .Mem, .Tsadi, .Yod, .Qof, .Yod, .MemFinal],
    [.Lamed, .He]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 64 ∧ verseTotal .Hebrew v1_145 = 2025 := ⟨rfl, rfl⟩

/-- Isaiah 29:8 (Pym 111, 5839). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Het, .Lamed, .MemFinal],
    [.He, .Resh, .Ayin, .Bet],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Vav, .He, .Qof, .Yod, .TsadiFinal],
    [.Vav, .Resh, .Yod, .Qof, .He],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Het, .Lamed, .MemFinal],
    [.He, .Tsadi, .Mem, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Tav, .He],
    [.Vav, .He, .Qof, .Yod, .TsadiFinal],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Yod, .PeFinal],
    [.Vav, .Nun, .Pe, .Shin, .Vav],
    [.Shin, .Vav, .Qof, .Qof, .He],
    [.Kaf, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.He, .Mem, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Tsadi, .Bet, .Alef, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 111 ∧ verseTotal .Hebrew v1_146 = 5839 := ⟨rfl, rfl⟩

/-- Isaiah 29:9 (Pym 42, 3807). -/
def v1_147 : VerseOf .Hebrew := [
    [.He, .Tav, .Mem, .He, .Mem, .He, .Vav],
    [.Vav, .Tav, .Mem, .He, .Vav],
    [.He, .Shin, .Tav, .Ayin, .Shin, .Ayin, .Vav],
    [.Vav, .Shin, .Ayin, .Vav],
    [.Shin, .Kaf, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Yod, .NunFinal],
    [.Nun, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Kaf, .Resh]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 42 ∧ verseTotal .Hebrew v1_147 = 3807 := ⟨rfl, rfl⟩

/-- Isaiah 29:10 (Pym 61, 3688). -/
def v1_148 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Samekh, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Vav, .Het],
    [.Tav, .Resh, .Dalet, .Mem, .He],
    [.Vav, .Yod, .Ayin, .Tsadi, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod, .Kaf, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .MemFinal],
    [.Kaf, .Samekh, .He]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 61 ∧ verseTotal .Hebrew v1_148 = 3688 := ⟨rfl, rfl⟩

/-- Isaiah 29:11 (Pym 78, 5333). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Het, .Zayin, .Vav, .Tav],
    [.He, .Kaf, .Lamed],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Het, .Tav, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.He, .Samekh, .Pe, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef],
    [.Nun, .Alef],
    [.Zayin, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Kaf, .Yod],
    [.Het, .Tav, .Vav, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 78 ∧ verseTotal .Hebrew v1_149 = 5333 := ⟨rfl, rfl⟩

/-- Isaiah 29:12 (Pym 46, 3654). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Samekh, .Pe, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef],
    [.Nun, .Alef],
    [.Zayin, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Samekh, .Pe, .Resh]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 46 ∧ verseTotal .Hebrew v1_150 = 3654 := ⟨rfl, rfl⟩

/-- Isaiah 29:13 (Pym 77, 4992). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Shin],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Pe, .Yod, .Vav],
    [.Vav, .Bet, .Shin, .Pe, .Tav, .Yod, .Vav],
    [.Kaf, .Bet, .Dalet, .Vav, .Nun, .Yod],
    [.Vav, .Lamed, .Bet, .Vav],
    [.Resh, .Het, .Qof],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Tav, .He, .Yod],
    [.Yod, .Resh, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Lamed, .Mem, .Dalet, .He]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 77 ∧ verseTotal .Hebrew v1_151 = 4992 := ⟨rfl, rfl⟩

/-- Isaiah 29:14 (Pym 62, 3909). -/
def v1_152 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .He, .Pe, .Lamed, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Pe, .Lamed, .Alef],
    [.Vav, .Pe, .Lamed, .Alef],
    [.Vav, .Alef, .Bet, .Dalet, .He],
    [.Het, .Kaf, .Mem, .Tav],
    [.Het, .Kaf, .Mem, .Yod, .Vav],
    [.Vav, .Bet, .Yod, .Nun, .Tav],
    [.Nun, .Bet, .Nun, .Yod, .Vav],
    [.Tav, .Samekh, .Tav, .Tav, .Resh]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 62 ∧ verseTotal .Hebrew v1_152 = 3909 := ⟨rfl, rfl⟩

/-- Isaiah 29:15 (Pym 59, 2890). -/
def v1_153 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.He, .Mem, .Ayin, .Mem, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Lamed, .Samekh, .Tav, .Resh],
    [.Ayin, .Tsadi, .He],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Mem, .Het, .Shin, .KafFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Yod],
    [.Resh, .Alef, .Nun, .Vav],
    [.Vav, .Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin, .Nun, .Vav]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 59 ∧ verseTotal .Hebrew v1_153 = 2890 := ⟨rfl, rfl⟩

/-- Isaiah 29:16 (Pym 59, 3654). -/
def v1_154 : VerseOf .Hebrew := [
    [.He, .Pe, .Kaf, .Kaf, .MemFinal],
    [.Alef, .MemFinal],
    [.Kaf, .Het, .Mem, .Resh],
    [.He, .Yod, .Tsadi, .Resh],
    [.Yod, .Het, .Shin, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Lamed, .Ayin, .Shin, .He, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Nun, .Yod],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Yod, .Vav, .Tsadi, .Resh, .Vav],
    [.Lamed, .Alef],
    [.He, .Bet, .Yod, .NunFinal]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 59 ∧ verseTotal .Hebrew v1_154 = 3654 := ⟨rfl, rfl⟩

/-- Isaiah 29:17 (Pym 41, 2255). -/
def v1_155 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Zayin, .Ayin, .Resh],
    [.Vav, .Shin, .Bet],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .He, .Kaf, .Resh, .Mem, .Lamed],
    [.Lamed, .Yod, .Ayin, .Resh],
    [.Yod, .Het, .Shin, .Bet]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 41 ∧ verseTotal .Hebrew v1_155 = 2255 := ⟨rfl, rfl⟩

/-- Isaiah 29:18 (Pym 51, 3279). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.He, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Samekh, .Pe, .Resh],
    [.Vav, .Mem, .Alef, .Pe, .Lamed],
    [.Vav, .Mem, .Het, .Shin, .KafFinal],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 51 ∧ verseTotal .Hebrew v1_156 = 3279 := ⟨rfl, rfl⟩

/-- Isaiah 29:19 (Pym 44, 1861). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Vav],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Het, .He],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Gimel, .Yod, .Lamed, .Vav]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 44 ∧ verseTotal .Hebrew v1_157 = 1861 := ⟨rfl, rfl⟩

/-- Isaiah 29:20 (Pym 30, 1925). -/
def v1_158 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Pe, .Samekh],
    [.Ayin, .Resh, .Yod, .TsadiFinal],
    [.Vav, .Kaf, .Lamed, .He],
    [.Lamed, .TsadiFinal],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Qof, .Dalet, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 30 ∧ verseTotal .Hebrew v1_158 = 1925 := ⟨rfl, rfl⟩

/-- Isaiah 29:21 (Pym 41, 2137). -/
def v1_159 : VerseOf .Hebrew := [
    [.Mem, .Het, .Tet, .Yod, .Alef, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Mem, .Vav, .Kaf, .Yod, .Het],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Yod, .Qof, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Tet, .Vav],
    [.Bet, .Tav, .He, .Vav],
    [.Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 41 ∧ verseTotal .Hebrew v1_159 = 2137 := ⟨rfl, rfl⟩

/-- Isaiah 29:22 (Pym 62, 4150). -/
def v1_160 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Tav, .He],
    [.Yod, .Bet, .Vav, .Shin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Tav, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Yod, .Het, .Vav, .Resh, .Vav]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 62 ∧ verseTotal .Hebrew v1_160 = 4150 := ⟨rfl, rfl⟩

/-- Isaiah 29:23 (Pym 68, 5032). -/
def v1_161 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Resh, .Alef, .Tav, .Vav],
    [.Yod, .Lamed, .Dalet, .Yod, .Vav],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Yod, .Qof, .Dalet, .Yod, .Shin, .Vav],
    [.Shin, .Mem, .Yod],
    [.Vav, .He, .Qof, .Dalet, .Yod, .Shin, .Vav],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Ayin, .Resh, .Yod, .Tsadi, .Vav]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 68 ∧ verseTotal .Hebrew v1_161 = 5032 := ⟨rfl, rfl⟩

/-- Isaiah 29:24 (Pym 30, 1400). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Tav, .Ayin, .Yod],
    [.Resh, .Vav, .Het],
    [.Bet, .Yod, .Nun, .He],
    [.Vav, .Resh, .Vav, .Gimel, .Nun, .Yod, .MemFinal],
    [.Yod, .Lamed, .Mem, .Dalet, .Vav],
    [.Lamed, .Qof, .Het]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 30 ∧ verseTotal .Hebrew v1_162 = 1400 := ⟨rfl, rfl⟩

/-- Isaiah 30:1 (Pym 68, 4088). -/
def v1_163 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Samekh, .Vav, .Resh, .Resh, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Nun, .Yod],
    [.Vav, .Lamed, .Nun, .Samekh, .KafFinal],
    [.Mem, .Samekh, .Kaf, .He],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Vav, .Het, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Samekh, .Pe, .Vav, .Tav],
    [.Het, .Tet, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 68 ∧ verseTotal .Hebrew v1_163 = 4088 := ⟨rfl, rfl⟩

/-- Isaiah 30:2 (Pym 51, 3193). -/
def v1_164 : VerseOf .Hebrew := [
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Pe, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Vav],
    [.Lamed, .Ayin, .Vav, .Zayin],
    [.Bet, .Mem, .Ayin, .Vav, .Zayin],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Het, .Samekh, .Vav, .Tav],
    [.Bet, .Tsadi, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 51 ∧ verseTotal .Hebrew v1_164 = 3193 := ⟨rfl, rfl⟩

/-- Isaiah 30:3 (Pym 38, 2438). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Bet, .Shin, .Tav],
    [.Vav, .He, .Het, .Samekh, .Vav, .Tav],
    [.Bet, .Tsadi, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed, .Mem, .He]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 38 ∧ verseTotal .Hebrew v1_165 = 2438 := ⟨rfl, rfl⟩

/-- Isaiah 30:4 (Pym 28, 1109). -/
def v1_166 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Yod, .Vav],
    [.Bet, .Tsadi, .Ayin, .NunFinal],
    [.Shin, .Resh, .Yod, .Vav],
    [.Vav, .Mem, .Lamed, .Alef, .Kaf, .Yod, .Vav],
    [.Het, .Nun, .Samekh],
    [.Yod, .Gimel, .Yod, .Ayin, .Vav]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 28 ∧ verseTotal .Hebrew v1_166 = 1109 := ⟨rfl, rfl⟩

/-- Isaiah 30:5 (Pym 51, 2477). -/
def v1_167 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed, .Vav],
    [.Lamed, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .He, .Vav, .Ayin, .Yod, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Bet, .Shin, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Het, .Resh, .Pe, .He]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 51 ∧ verseTotal .Hebrew v1_167 = 2477 := ⟨rfl, rfl⟩

/-- Isaiah 30:6 (Pym 96, 6521). -/
def v1_168 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Alef],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Resh, .He],
    [.Vav, .Tsadi, .Vav, .Qof, .He],
    [.Lamed, .Bet, .Yod, .Alef],
    [.Vav, .Lamed, .Yod, .Shin],
    [.Mem, .He, .MemFinal],
    [.Alef, .Pe, .Ayin, .He],
    [.Vav, .Shin, .Resh, .PeFinal],
    [.Mem, .Ayin, .Vav, .Pe, .PeFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Ayin, .Yod, .Resh, .Yod, .MemFinal],
    [.Het, .Yod, .Lamed, .He, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Bet, .Shin, .Tav],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Alef, .Vav, .Tsadi, .Resh, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed, .Vav]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 96 ∧ verseTotal .Hebrew v1_168 = 6521 := ⟨rfl, rfl⟩

/-- Isaiah 30:7 (Pym 38, 3235). -/
def v1_169 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Bet, .Lamed],
    [.Vav, .Resh, .Yod, .Qof],
    [.Yod, .Ayin, .Zayin, .Resh, .Vav],
    [.Lamed, .Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Lamed, .Zayin, .Alef, .Tav],
    [.Resh, .He, .Bet],
    [.He, .MemFinal],
    [.Shin, .Bet, .Tav]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 38 ∧ verseTotal .Hebrew v1_169 = 3235 := ⟨rfl, rfl⟩

/-- Isaiah 30:8 (Pym 49, 3151). -/
def v1_170 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Bet, .Vav, .Alef],
    [.Kaf, .Tav, .Bet, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Vav, .Het],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Het, .Qof, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Dalet],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 49 ∧ verseTotal .Hebrew v1_170 = 3151 := ⟨rfl, rfl⟩

/-- Isaiah 30:9 (Pym 40, 2472). -/
def v1_171 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Mem, .Resh, .Yod],
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Het, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Vav],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 40 ∧ verseTotal .Hebrew v1_171 = 2472 := ⟨rfl, rfl⟩

/-- Isaiah 30:10 (Pym 59, 4534). -/
def v1_172 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Resh, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Het, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Het, .Zayin, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Nun, .Kaf, .Het, .Vav, .Tav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Het, .Lamed, .Qof, .Vav, .Tav],
    [.Het, .Zayin, .Vav],
    [.Mem, .He, .Tav, .Lamed, .Vav, .Tav]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 59 ∧ verseTotal .Hebrew v1_172 = 4534 := ⟨rfl, rfl⟩

/-- Isaiah 30:11 (Pym 42, 3236). -/
def v1_173 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Resh, .Vav],
    [.Mem, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Tet, .Vav],
    [.Mem, .Nun, .Yod],
    [.Alef, .Resh, .Het],
    [.He, .Shin, .Bet, .Yod, .Tav, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 42 ∧ verseTotal .Hebrew v1_173 = 3236 := ⟨rfl, rfl⟩

/-- Isaiah 30:12 (Pym 57, 3783). -/
def v1_174 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Ayin, .NunFinal],
    [.Mem, .Alef, .Samekh, .Kaf, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Tav, .Bet, .Tet, .Het, .Vav],
    [.Bet, .Ayin, .Shin, .Qof],
    [.Vav, .Nun, .Lamed, .Vav, .Zayin],
    [.Vav, .Tav, .Shin, .Ayin, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 57 ∧ verseTotal .Hebrew v1_174 = 3783 := ⟨rfl, rfl⟩

/-- Isaiah 30:13 (Pym 57, 3594). -/
def v1_175 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Ayin, .Vav, .NunFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Pe, .Resh, .TsadiFinal],
    [.Nun, .Pe, .Lamed],
    [.Nun, .Bet, .Ayin, .He],
    [.Bet, .Het, .Vav, .Mem, .He],
    [.Nun, .Shin, .Gimel, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Lamed, .Pe, .Tav, .Ayin],
    [.Yod, .Bet, .Vav, .Alef],
    [.Shin, .Bet, .Resh, .He]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 57 ∧ verseTotal .Hebrew v1_175 = 3594 := ⟨rfl, rfl⟩

/-- Isaiah 30:14 (Pym 68, 5837). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Resh, .He],
    [.Kaf, .Shin, .Bet, .Resh],
    [.Nun, .Bet, .Lamed],
    [.Yod, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Tav, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Het, .Mem, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .Mem, .Kaf, .Tav, .Tav, .Vav],
    [.Het, .Resh, .Shin],
    [.Lamed, .Het, .Tav, .Vav, .Tav],
    [.Alef, .Shin],
    [.Mem, .Yod, .Qof, .Vav, .Dalet],
    [.Vav, .Lamed, .Het, .Shin, .PeFinal],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Gimel, .Bet, .Alef]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 68 ∧ verseTotal .Hebrew v1_176 = 5837 := ⟨rfl, rfl⟩

/-- Isaiah 30:15 (Pym 69, 4978). -/
def v1_177 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Vav, .Bet, .He],
    [.Vav, .Nun, .Het, .Tav],
    [.Tav, .Vav, .Shin, .Ayin, .Vav, .NunFinal],
    [.Bet, .He, .Shin, .Qof, .Tet],
    [.Vav, .Bet, .Bet, .Tet, .Het, .He],
    [.Tav, .He, .Yod, .He],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Yod, .Tav, .MemFinal]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 69 ∧ verseTotal .Hebrew v1_177 = 4978 := ⟨rfl, rfl⟩

/-- Isaiah 30:16 (Pym 52, 3026). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Samekh, .Vav, .Samekh],
    [.Nun, .Nun, .Vav, .Samekh],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Tav, .Nun, .Vav, .Samekh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Qof, .Lamed],
    [.Nun, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Qof, .Lamed, .Vav],
    [.Resh, .Dalet, .Pe, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 52 ∧ verseTotal .Hebrew v1_178 = 3026 := ⟨rfl, rfl⟩

/-- Isaiah 30:17 (Pym 66, 5725). -/
def v1_179 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Gimel, .Ayin, .Resh, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Gimel, .Ayin, .Resh, .Tav],
    [.Het, .Mem, .Shin, .He],
    [.Tav, .Nun, .Samekh, .Vav],
    [.Ayin, .Dalet],
    [.Alef, .MemFinal],
    [.Nun, .Vav, .Tav, .Resh, .Tav, .MemFinal],
    [.Kaf, .Tav, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Vav, .Kaf, .Nun, .Samekh],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .He]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 66 ∧ verseTotal .Hebrew v1_179 = 5725 := ⟨rfl, rfl⟩

/-- Isaiah 30:18 (Pym 58, 2245). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .NunFinal],
    [.Yod, .Het, .Kaf, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Het, .Nun, .Nun, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Kaf, .NunFinal],
    [.Yod, .Resh, .Vav, .MemFinal],
    [.Lamed, .Resh, .Het, .Mem, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Shin, .Pe, .Tet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Kaf, .Yod],
    [.Lamed, .Vav]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 58 ∧ verseTotal .Hebrew v1_180 = 2245 := ⟨rfl, rfl⟩

/-- Isaiah 30:19 (Pym 53, 3225). -/
def v1_181 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Shin, .Bet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Kaf, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Kaf, .He],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Yod, .Het, .Nun, .KafFinal],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Zayin, .Ayin, .Qof, .KafFinal],
    [.Kaf, .Shin, .Mem, .Ayin, .Tav, .Vav],
    [.Ayin, .Nun, .KafFinal]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 53 ∧ verseTotal .Hebrew v1_181 = 3225 := ⟨rfl, rfl⟩

/-- Isaiah 30:20 (Pym 58, 3277). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Tsadi, .Resh],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Het, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Nun, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Vav, .Resh, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Mem, .Vav, .Resh, .Yod, .KafFinal]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 58 ∧ verseTotal .Hebrew v1_182 = 3277 := ⟨rfl, rfl⟩

/-- Isaiah 30:21 (Pym 54, 3380). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Tav, .Shin, .Mem, .Ayin, .Nun, .He],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Kaf, .Vav],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Alef, .Yod, .Lamed, .Vav]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 54 ∧ verseTotal .Hebrew v1_183 = 3380 := ⟨rfl, rfl⟩

/-- Isaiah 30:22 (Pym 54, 4395). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Mem, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .Yod],
    [.Pe, .Samekh, .Yod, .Lamed, .Yod],
    [.Kaf, .Samekh, .Pe, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Pe, .Dalet, .Tav],
    [.Mem, .Samekh, .Kaf, .Tav],
    [.Zayin, .He, .Bet, .KafFinal],
    [.Tav, .Zayin, .Resh, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Dalet, .Vav, .He],
    [.Tsadi, .Alef],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 54 ∧ verseTotal .Hebrew v1_184 = 4395 := ⟨rfl, rfl⟩

/-- Isaiah 30:23 (Pym 73, 5470). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .Tet, .Resh],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .He, .Yod, .He],
    [.Dalet, .Shin, .NunFinal],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Yod, .Resh, .Ayin, .He],
    [.Mem, .Qof, .Nun, .Yod, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Resh],
    [.Nun, .Resh, .Het, .Bet]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 73 ∧ verseTotal .Hebrew v1_185 = 5470 := ⟨rfl, rfl⟩

/-- Isaiah 30:24 (Pym 52, 2524). -/
def v1_186 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh, .Yod, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Bet, .Lamed, .Yod, .Lamed],
    [.Het, .Mem, .Yod, .TsadiFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Resh, .He],
    [.Bet, .Resh, .Het, .Tav],
    [.Vav, .Bet, .Mem, .Zayin, .Resh, .He]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 52 ∧ verseTotal .Hebrew v1_186 = 2524 := ⟨rfl, rfl⟩

/-- Isaiah 30:25 (Pym 57, 2045). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Resh],
    [.Gimel, .Bet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Ayin, .He],
    [.Nun, .Shin, .Alef, .He],
    [.Pe, .Lamed, .Gimel, .Yod, .MemFinal],
    [.Yod, .Bet, .Lamed, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Gimel],
    [.Resh, .Bet],
    [.Bet, .Nun, .Pe, .Lamed],
    [.Mem, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 57 ∧ verseTotal .Hebrew v1_187 = 2045 := ⟨rfl, rfl⟩

/-- Isaiah 30:26 (Pym 82, 5151). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Vav, .Resh],
    [.He, .Lamed, .Bet, .Nun, .He],
    [.Kaf, .Alef, .Vav, .Resh],
    [.He, .Het, .Mem, .He],
    [.Vav, .Alef, .Vav, .Resh],
    [.He, .Het, .Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Alef, .Vav, .Resh],
    [.Shin, .Bet, .Ayin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Het, .Bet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Shin, .Bet, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Mem, .Het, .TsadiFinal],
    [.Mem, .Kaf, .Tav, .Vav],
    [.Yod, .Resh, .Pe, .Alef]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 82 ∧ verseTotal .Hebrew v1_188 = 5151 := ⟨rfl, rfl⟩

/-- Isaiah 30:27 (Pym 55, 3714). -/
def v1_189 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef],
    [.Mem, .Mem, .Resh, .Het, .Qof],
    [.Bet, .Ayin, .Resh],
    [.Alef, .Pe, .Vav],
    [.Vav, .Kaf, .Bet, .Dalet],
    [.Mem, .Shin, .Alef, .He],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Zayin, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Shin, .Vav, .Nun, .Vav],
    [.Kaf, .Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .Tav]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 55 ∧ verseTotal .Hebrew v1_189 = 3714 := ⟨rfl, rfl⟩

/-- Isaiah 30:28 (Pym 57, 3430). -/
def v1_190 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het, .Vav],
    [.Kaf, .Nun, .Het, .Lamed],
    [.Shin, .Vav, .Tet, .PeFinal],
    [.Ayin, .Dalet],
    [.Tsadi, .Vav, .Alef, .Resh],
    [.Yod, .Het, .Tsadi, .He],
    [.Lamed, .He, .Nun, .Pe, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Nun, .Pe, .Tav],
    [.Shin, .Vav, .Alef],
    [.Vav, .Resh, .Samekh, .NunFinal],
    [.Mem, .Tav, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Het, .Yod, .Yod],
    [.Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 57 ∧ verseTotal .Hebrew v1_190 = 3430 := ⟨rfl, rfl⟩

/-- Isaiah 30:29 (Pym 61, 3634). -/
def v1_191 : VerseOf .Hebrew := [
    [.He, .Shin, .Yod, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.He, .Tav, .Qof, .Dalet, .Shin],
    [.Het, .Gimel],
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Lamed, .Bet, .Bet],
    [.Kaf, .He, .Vav, .Lamed, .KafFinal],
    [.Bet, .Het, .Lamed, .Yod, .Lamed],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .He, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tsadi, .Vav, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 61 ∧ verseTotal .Hebrew v1_191 = 3634 := ⟨rfl, rfl⟩

/-- Isaiah 30:30 (Pym 63, 3368). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Mem, .Yod, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Vav, .Dalet],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Vav, .Nun, .Het, .Tav],
    [.Zayin, .Resh, .Vav, .Ayin, .Vav],
    [.Yod, .Resh, .Alef, .He],
    [.Bet, .Zayin, .Ayin, .PeFinal],
    [.Alef, .PeFinal],
    [.Vav, .Lamed, .He, .Bet],
    [.Alef, .Shin],
    [.Alef, .Vav, .Kaf, .Lamed, .He],
    [.Nun, .Pe, .TsadiFinal],
    [.Vav, .Zayin, .Resh, .MemFinal],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Bet, .Resh, .Dalet]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 63 ∧ verseTotal .Hebrew v1_192 = 3368 := ⟨rfl, rfl⟩

/-- Isaiah 30:31 (Pym 24, 1505). -/
def v1_193 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Tav],
    [.Alef, .Shin, .Vav, .Resh],
    [.Bet, .Shin, .Bet, .Tet],
    [.Yod, .Kaf, .He]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 24 ∧ verseTotal .Hebrew v1_193 = 1505 := ⟨rfl, rfl⟩

/-- Isaiah 30:32 (Pym 64, 3702). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Mem, .Tet, .He],
    [.Mem, .Vav, .Samekh, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Tav, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Bet, .He]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 64 ∧ verseTotal .Hebrew v1_194 = 3702 := ⟨rfl, rfl⟩

/-- Isaiah 30:33 (Pym 77, 5703). -/
def v1_195 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Resh, .Vav, .KafFinal],
    [.Mem, .Alef, .Tav, .Mem, .Vav, .Lamed],
    [.Tav, .Pe, .Tav, .He],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.He, .Vav, .Kaf, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .Qof],
    [.He, .Resh, .Het, .Bet],
    [.Mem, .Dalet, .Resh, .Tav, .He],
    [.Alef, .Shin],
    [.Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Nun, .Shin, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Nun, .Het, .Lamed],
    [.Gimel, .Pe, .Resh, .Yod, .Tav],
    [.Bet, .Ayin, .Resh, .He],
    [.Bet, .He]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 77 ∧ verseTotal .Hebrew v1_195 = 5703 := ⟨rfl, rfl⟩

/-- Isaiah 31:1 (Pym 93, 5744). -/
def v1_196 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.He, .Yod, .Resh, .Dalet, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Zayin, .Resh, .He],
    [.Ayin, .Lamed],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Yod, .Shin, .Ayin, .Nun, .Vav],
    [.Vav, .Yod, .Bet, .Tet, .Het, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Kaf, .Bet],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Ayin, .Vav],
    [.Ayin, .Lamed],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .Shin, .Vav]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 93 ∧ verseTotal .Hebrew v1_196 = 5744 := ⟨rfl, rfl⟩

/-- Isaiah 31:2 (Pym 56, 3401). -/
def v1_197 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Resh, .Ayin],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Samekh, .Yod, .Resh],
    [.Vav, .Qof, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Zayin, .Resh, .Tav],
    [.Pe, .Ayin, .Lamed, .Yod],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 56 ∧ verseTotal .Hebrew v1_197 = 3401 := ⟨rfl, rfl⟩

/-- Isaiah 31:3 (Pym 70, 2847). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Lamed],
    [.Vav, .Samekh, .Vav, .Samekh, .Yod, .He, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Vav, .Het],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Tet, .He],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Kaf, .Shin, .Lamed],
    [.Ayin, .Vav, .Zayin, .Resh],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Het, .Dalet, .Vav],
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Kaf, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 70 ∧ verseTotal .Hebrew v1_198 = 2847 := ⟨rfl, rfl⟩

/-- Isaiah 31:4 (Pym 114, 6160). -/
def v1_199 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .He, .Gimel, .He],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Vav, .He, .Kaf, .Pe, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Tet, .Resh, .Pe, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Alef],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Mem, .Qof, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Tav],
    [.Vav, .Mem, .He, .Mem, .Vav, .Nun, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He],
    [.Kaf, .NunFinal],
    [.Yod, .Resh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Ayin, .Tav, .He]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 114 ∧ verseTotal .Hebrew v1_199 = 6160 := ⟨rfl, rfl⟩

/-- Isaiah 31:5 (Pym 50, 2838). -/
def v1_200 : VerseOf .Hebrew := [
    [.Kaf, .Tsadi, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Pe, .Vav, .Tav],
    [.Kaf, .NunFinal],
    [.Yod, .Gimel, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Gimel, .Nun, .Vav, .NunFinal],
    [.Vav, .He, .Tsadi, .Yod, .Lamed],
    [.Pe, .Samekh, .Het],
    [.Vav, .He, .Mem, .Lamed, .Yod, .Tet]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 50 ∧ verseTotal .Hebrew v1_200 = 2838 := ⟨rfl, rfl⟩

/-- Isaiah 31:6 (Pym 25, 1944). -/
def v1_201 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Alef, .Shin, .Resh],
    [.He, .Ayin, .Mem, .Yod, .Qof, .Vav],
    [.Samekh, .Resh, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 25 ∧ verseTotal .Hebrew v1_201 = 1944 := ⟨rfl, rfl⟩

/-- Isaiah 31:7 (Pym 55, 2006). -/
def v1_202 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Mem, .Alef, .Samekh, .Vav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed, .Yod, .Lamed, .Yod],
    [.Kaf, .Samekh, .Pe, .Vav],
    [.Vav, .Alef, .Lamed, .Yod, .Lamed, .Yod],
    [.Zayin, .He, .Bet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Het, .Tet, .Alef]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 55 ∧ verseTotal .Hebrew v1_202 = 2006 := ⟨rfl, rfl⟩

/-- Isaiah 31:8 (Pym 58, 2967). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Lamed],
    [.Alef, .Shin, .Vav, .Resh],
    [.Bet, .Het, .Resh, .Bet],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Shin],
    [.Vav, .Het, .Resh, .Bet],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Vav, .Nun, .Samekh],
    [.Lamed, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Bet, .Het, .Vav, .Resh, .Yod, .Vav],
    [.Lamed, .Mem, .Samekh],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 58 ∧ verseTotal .Hebrew v1_203 = 2967 := ⟨rfl, rfl⟩

/-- Isaiah 31:9 (Pym 60, 4140). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Lamed, .Ayin, .Vav],
    [.Mem, .Mem, .Gimel, .Vav, .Resh],
    [.Yod, .Ayin, .Bet, .Vav, .Resh],
    [.Vav, .Het, .Tav, .Vav],
    [.Mem, .Nun, .Samekh],
    [.Shin, .Resh, .Yod, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Vav, .Resh],
    [.Lamed, .Vav],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Tav, .Nun, .Vav, .Resh],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 60 ∧ verseTotal .Hebrew v1_204 = 4140 := ⟨rfl, rfl⟩

/-- Isaiah 32:1 (Pym 28, 2030). -/
def v1_205 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Lamed, .Tsadi, .Dalet, .Qof],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Yod, .Shin, .Resh, .Vav]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 28 ∧ verseTotal .Hebrew v1_205 = 2030 := ⟨rfl, rfl⟩

/-- Isaiah 32:2 (Pym 52, 2710). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Mem, .Het, .Bet, .Alef],
    [.Resh, .Vav, .Het],
    [.Vav, .Samekh, .Tav, .Resh],
    [.Zayin, .Resh, .MemFinal],
    [.Kaf, .Pe, .Lamed, .Gimel, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Kaf, .Tsadi, .Lamed],
    [.Samekh, .Lamed, .Ayin],
    [.Kaf, .Bet, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Yod, .Pe, .He]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 52 ∧ verseTotal .Hebrew v1_206 = 2710 := ⟨rfl, rfl⟩

/-- Isaiah 32:3 (Pym 33, 2654). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Ayin, .Yod, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Resh, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Zayin, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Tav, .Qof, .Shin, .Bet, .Nun, .He]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 33 ∧ verseTotal .Hebrew v1_207 = 2654 := ⟨rfl, rfl⟩

/-- Isaiah 32:4 (Pym 40, 2891). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Bet],
    [.Nun, .Mem, .He, .Resh, .Yod, .MemFinal],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Vav, .Lamed, .Shin, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Gimel, .Yod, .MemFinal],
    [.Tav, .Mem, .He, .Resh],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Tsadi, .Het, .Vav, .Tav]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 40 ∧ verseTotal .Hebrew v1_208 = 2891 := ⟨rfl, rfl⟩

/-- Isaiah 32:5 (Pym 32, 1364). -/
def v1_209 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Nun, .Bet, .Lamed],
    [.Nun, .Dalet, .Yod, .Bet],
    [.Vav, .Lamed, .Kaf, .Yod, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Ayin]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 32 ∧ verseTotal .Hebrew v1_209 = 1364 := ⟨rfl, rfl⟩

/-- Isaiah 32:6 (Pym 71, 4542). -/
def v1_210 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Bet, .Lamed],
    [.Nun, .Bet, .Lamed, .He],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Bet, .Vav],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Het, .Nun, .PeFinal],
    [.Vav, .Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Vav, .Ayin, .He],
    [.Lamed, .He, .Resh, .Yod, .Qof],
    [.Nun, .Pe, .Shin],
    [.Resh, .Ayin, .Bet],
    [.Vav, .Mem, .Shin, .Qof, .He],
    [.Tsadi, .Mem, .Alef],
    [.Yod, .Het, .Samekh, .Yod, .Resh]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 71 ∧ verseTotal .Hebrew v1_210 = 4542 := ⟨rfl, rfl⟩

/-- Isaiah 32:7 (Pym 53, 2898). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Zayin, .Mem, .Vav, .Tav],
    [.Yod, .Ayin, .TsadiFinal],
    [.Lamed, .Het, .Bet, .Lamed],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .Resh, .Yod],
    [.Shin, .Qof, .Resh],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 53 ∧ verseTotal .Hebrew v1_211 = 2898 := ⟨rfl, rfl⟩

/-- Isaiah 32:8 (Pym 30, 1460). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Dalet, .Yod, .Bet],
    [.Nun, .Dalet, .Yod, .Bet, .Vav, .Tav],
    [.Yod, .Ayin, .TsadiFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Nun, .Dalet, .Yod, .Bet, .Vav, .Tav],
    [.Yod, .Qof, .Vav, .MemFinal]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 30 ∧ verseTotal .Hebrew v1_212 = 1460 := ⟨rfl, rfl⟩

/-- Isaiah 32:9 (Pym 42, 3615). -/
def v1_213 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .Alef, .Nun, .Nun, .Vav, .Tav],
    [.Qof, .Mem, .Nun, .He],
    [.Shin, .Mem, .Ayin, .Nun, .He],
    [.Qof, .Vav, .Lamed, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Bet, .Tet, .Het, .Vav, .Tav],
    [.He, .Alef, .Zayin, .Nun, .He],
    [.Alef, .Mem, .Resh, .Tav, .Yod]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 42 ∧ verseTotal .Hebrew v1_213 = 3615 := ⟨rfl, rfl⟩

/-- Isaiah 32:10 (Pym 39, 2234). -/
def v1_214 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .He],
    [.Tav, .Resh, .Gimel, .Zayin, .Nun, .He],
    [.Bet, .Tet, .Het, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .He],
    [.Bet, .Tsadi, .Yod, .Resh],
    [.Alef, .Samekh, .PeFinal],
    [.Bet, .Lamed, .Yod],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 39 ∧ verseTotal .Hebrew v1_214 = 2234 := ⟨rfl, rfl⟩

/-- Isaiah 32:11 (Pym 40, 2846). -/
def v1_215 : VerseOf .Hebrew := [
    [.Het, .Resh, .Dalet, .Vav],
    [.Shin, .Alef, .Nun, .Nun, .Vav, .Tav],
    [.Resh, .Gimel, .Zayin, .He],
    [.Bet, .Tet, .Het, .Vav, .Tav],
    [.Pe, .Shin, .Tet, .He],
    [.Vav, .Ayin, .Resh, .He],
    [.Vav, .Het, .Gimel, .Vav, .Resh, .He],
    [.Ayin, .Lamed],
    [.Het, .Lamed, .Tsadi, .Yod, .MemFinal]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 40 ∧ verseTotal .Hebrew v1_215 = 2846 := ⟨rfl, rfl⟩

/-- Isaiah 32:12 (Pym 28, 1642). -/
def v1_216 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Shin, .Dalet, .Yod, .MemFinal],
    [.Samekh, .Pe, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Het, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Gimel, .Pe, .NunFinal],
    [.Pe, .Resh, .Yod, .He]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 28 ∧ verseTotal .Hebrew v1_216 = 1642 := ⟨rfl, rfl⟩

/-- Isaiah 32:13 (Pym 42, 3591). -/
def v1_217 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Qof, .Vav, .TsadiFinal],
    [.Shin, .Mem, .Yod, .Resh],
    [.Tav, .Ayin, .Lamed, .He],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Tav, .Yod],
    [.Mem, .Shin, .Vav, .Shin],
    [.Qof, .Resh, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .Zayin, .He]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 42 ∧ verseTotal .Hebrew v1_217 = 3591 := ⟨rfl, rfl⟩

/-- Isaiah 32:14 (Pym 62, 4040). -/
def v1_218 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Resh, .Mem, .Vav, .NunFinal],
    [.Nun, .Tet, .Shin],
    [.He, .Mem, .Vav, .NunFinal],
    [.Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Bet],
    [.Ayin, .Pe, .Lamed],
    [.Vav, .Bet, .Het, .NunFinal],
    [.He, .Yod, .He],
    [.Bet, .Ayin, .Dalet],
    [.Mem, .Ayin, .Resh, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Shin, .Vav, .Shin],
    [.Pe, .Resh, .Alef, .Yod, .MemFinal],
    [.Mem, .Resh, .Ayin, .He],
    [.Ayin, .Dalet, .Resh, .Yod, .MemFinal]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 62 ∧ verseTotal .Hebrew v1_218 = 4040 := ⟨rfl, rfl⟩

/-- Isaiah 32:15 (Pym 45, 2583). -/
def v1_219 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Yod, .Ayin, .Resh, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Resh, .Vav, .Het],
    [.Mem, .Mem, .Resh, .Vav, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Kaf, .Resh, .Mem, .Lamed],
    [.Lamed, .Yod, .Ayin, .Resh],
    [.Yod, .Het, .Shin, .Bet]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 45 ∧ verseTotal .Hebrew v1_219 = 2583 := ⟨rfl, rfl⟩

/-- Isaiah 32:16 (Pym 26, 2252). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Kaf, .NunFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Bet, .Kaf, .Resh, .Mem, .Lamed],
    [.Tav, .Shin, .Bet]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 26 ∧ verseTotal .Hebrew v1_220 = 2252 := ⟨rfl, rfl⟩

/-- Isaiah 32:17 (Pym 41, 2366). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Tsadi, .Dalet, .Qof, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav],
    [.He, .Tsadi, .Dalet, .Qof, .He],
    [.He, .Shin, .Qof, .Tet],
    [.Vav, .Bet, .Tet, .Het],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 41 ∧ verseTotal .Hebrew v1_221 = 2366 := ⟨rfl, rfl⟩

/-- Isaiah 32:18 (Pym 42, 3129). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Nun, .Vav, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Bet, .Mem, .Shin, .Kaf, .Nun, .Vav, .Tav],
    [.Mem, .Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Nun, .Vav, .Het, .Tav],
    [.Shin, .Alef, .Nun, .Nun, .Vav, .Tav]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 42 ∧ verseTotal .Hebrew v1_222 = 3129 := ⟨rfl, rfl⟩

/-- Isaiah 32:19 (Pym 26, 2621). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Dalet],
    [.Bet, .Resh, .Dalet, .Tav],
    [.He, .Yod, .Ayin, .Resh],
    [.Vav, .Bet, .Shin, .Pe, .Lamed, .He],
    [.Tav, .Shin, .Pe, .Lamed],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 26 ∧ verseTotal .Hebrew v1_223 = 2621 := ⟨rfl, rfl⟩

/-- Isaiah 32:20 (Pym 35, 2495). -/
def v1_224 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Zayin, .Resh, .Ayin, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Shin, .Lamed, .Het, .Yod],
    [.Resh, .Gimel, .Lamed],
    [.He, .Shin, .Vav, .Resh],
    [.Vav, .He, .Het, .Mem, .Vav, .Resh]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 35 ∧ verseTotal .Hebrew v1_224 = 2495 := ⟨rfl, rfl⟩

/-- Isaiah 33:1 (Pym 60, 3288). -/
def v1_225 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Shin, .Vav, .Dalet, .Dalet],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Shin, .Dalet, .Vav, .Dalet],
    [.Vav, .Bet, .Vav, .Gimel, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .Vav],
    [.Kaf, .He, .Tav, .Mem, .KafFinal],
    [.Shin, .Vav, .Dalet, .Dalet],
    [.Tav, .Vav, .Shin, .Dalet],
    [.Kaf, .Nun, .Lamed, .Tav, .KafFinal],
    [.Lamed, .Bet, .Gimel, .Dalet],
    [.Yod, .Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .KafFinal]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 60 ∧ verseTotal .Hebrew v1_225 = 3288 := ⟨rfl, rfl⟩

/-- Isaiah 33:2 (Pym 43, 2771). -/
def v1_226 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Het, .Nun, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Qof, .Vav, .Yod, .Nun, .Vav],
    [.He, .Yod, .He],
    [.Zayin, .Resh, .Ayin, .MemFinal],
    [.Lamed, .Bet, .Qof, .Resh, .Yod, .MemFinal],
    [.Alef, .PeFinal],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Nun, .Vav],
    [.Bet, .Ayin, .Tav],
    [.Tsadi, .Resh, .He]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 43 ∧ verseTotal .Hebrew v1_226 = 2771 := ⟨rfl, rfl⟩

/-- Isaiah 33:3 (Pym 31, 1532). -/
def v1_227 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.Nun, .Dalet, .Dalet, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Mem, .Resh, .Vav, .Mem, .Mem, .Tav, .KafFinal],
    [.Nun, .Pe, .Tsadi, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 31 ∧ verseTotal .Hebrew v1_227 = 1532 := ⟨rfl, rfl⟩

/-- Isaiah 33:4 (Pym 31, 1850). -/
def v1_228 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Samekh, .PeFinal],
    [.Shin, .Lamed, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Samekh, .PeFinal],
    [.He, .Het, .Samekh, .Yod, .Lamed],
    [.Kaf, .Mem, .Shin, .Qof],
    [.Gimel, .Bet, .Yod, .MemFinal],
    [.Shin, .Vav, .Qof, .Qof],
    [.Bet, .Vav]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 31 ∧ verseTotal .Hebrew v1_228 = 1850 := ⟨rfl, rfl⟩

/-- Isaiah 33:5 (Pym 33, 1928). -/
def v1_229 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Gimel, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Shin, .Kaf, .NunFinal],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Mem, .Lamed, .Alef],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 33 ∧ verseTotal .Hebrew v1_229 = 1928 := ⟨rfl, rfl⟩

/-- Isaiah 33:6 (Pym 45, 3831). -/
def v1_230 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Mem, .Vav, .Nun, .Tav],
    [.Ayin, .Tav, .Yod, .KafFinal],
    [.Het, .Samekh, .NunFinal],
    [.Yod, .Shin, .Vav, .Ayin, .Tav],
    [.Het, .Kaf, .Mem, .Tav],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Yod, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Alef],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 45 ∧ verseTotal .Hebrew v1_230 = 3831 := ⟨rfl, rfl⟩

/-- Isaiah 33:7 (Pym 31, 1511). -/
def v1_231 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Resh, .Alef, .Lamed, .MemFinal],
    [.Tsadi, .Ayin, .Qof, .Vav],
    [.Het, .Tsadi, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Resh],
    [.Yod, .Bet, .Kaf, .Yod, .Vav, .NunFinal]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 31 ∧ verseTotal .Hebrew v1_231 = 1511 := ⟨rfl, rfl⟩

/-- Isaiah 33:8 (Pym 41, 4131). -/
def v1_232 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Mem, .Vav],
    [.Mem, .Samekh, .Lamed, .Vav, .Tav],
    [.Shin, .Bet, .Tav],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Resh, .Het],
    [.He, .Pe, .Resh],
    [.Bet, .Resh, .Yod, .Tav],
    [.Mem, .Alef, .Samekh],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Shin, .Bet],
    [.Alef, .Nun, .Vav, .Shin]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 41 ∧ verseTotal .Hebrew v1_232 = 4131 := ⟨rfl, rfl⟩

/-- Isaiah 33:9 (Pym 49, 2893). -/
def v1_233 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Lamed],
    [.Alef, .Mem, .Lamed, .Lamed, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Pe, .Yod, .Resh],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Qof, .Mem, .Lamed],
    [.He, .Yod, .He],
    [.He, .Shin, .Resh, .Vav, .NunFinal],
    [.Kaf, .Ayin, .Resh, .Bet, .He],
    [.Vav, .Nun, .Ayin, .Resh],
    [.Bet, .Shin, .NunFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Lamed]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 49 ∧ verseTotal .Hebrew v1_233 = 2893 := ⟨rfl, rfl⟩

/-- Isaiah 33:10 (Pym 30, 2488). -/
def v1_234 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Alef, .Qof, .Vav, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Tav, .He],
    [.Alef, .Resh, .Vav, .Mem, .MemFinal],
    [.Ayin, .Tav, .He],
    [.Alef, .Nun, .Shin, .Alef]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 30 ∧ verseTotal .Hebrew v1_234 = 2488 := ⟨rfl, rfl⟩

/-- Isaiah 33:11 (Pym 26, 3145). -/
def v1_235 : VerseOf .Hebrew := [
    [.Tav, .He, .Resh, .Vav],
    [.Het, .Shin, .Shin],
    [.Tav, .Lamed, .Dalet, .Vav],
    [.Qof, .Shin],
    [.Resh, .Vav, .Het, .Kaf, .MemFinal],
    [.Alef, .Shin],
    [.Tav, .Alef, .Kaf, .Lamed, .Kaf, .MemFinal]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 26 ∧ verseTotal .Hebrew v1_235 = 3145 := ⟨rfl, rfl⟩

/-- Isaiah 33:12 (Pym 35, 2726). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Pe, .Vav, .Tav],
    [.Shin, .Yod, .Dalet],
    [.Qof, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Kaf, .Samekh, .Vav, .Het, .Yod, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Yod, .Tsadi, .Tav, .Vav]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 35 ∧ verseTotal .Hebrew v1_236 = 2726 := ⟨rfl, rfl⟩

/-- Isaiah 33:13 (Pym 33, 3130). -/
def v1_237 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Resh, .Het, .Vav, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Dalet, .Ayin, .Vav],
    [.Qof, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Gimel, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 33 ∧ verseTotal .Hebrew v1_237 = 3130 := ⟨rfl, rfl⟩

/-- Isaiah 33:14 (Pym 61, 2191). -/
def v1_238 : VerseOf .Hebrew := [
    [.Pe, .Het, .Dalet, .Vav],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Het, .Tet, .Alef, .Yod, .MemFinal],
    [.Alef, .Het, .Zayin, .He],
    [.Resh, .Ayin, .Dalet, .He],
    [.Het, .Nun, .Pe, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Shin],
    [.Alef, .Vav, .Kaf, .Lamed, .He],
    [.Mem, .Yod],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Vav, .Qof, .Dalet, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 61 ∧ verseTotal .Hebrew v1_238 = 2191 := ⟨rfl, rfl⟩

/-- Isaiah 33:15 (Pym 78, 5827). -/
def v1_239 : VerseOf .Hebrew := [
    [.He, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Vav, .Tav],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Samekh],
    [.Bet, .Bet, .Tsadi, .Ayin],
    [.Mem, .Ayin, .Shin, .Qof, .Vav, .Tav],
    [.Nun, .Ayin, .Resh],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Mem, .Tav, .Mem, .KafFinal],
    [.Bet, .Shin, .Het, .Dalet],
    [.Alef, .Tet, .MemFinal],
    [.Alef, .Zayin, .Nun, .Vav],
    [.Mem, .Shin, .Mem, .Ayin],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Mem, .Resh, .Alef, .Vav, .Tav],
    [.Bet, .Resh, .Ayin]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 78 ∧ verseTotal .Hebrew v1_239 = 5827 := ⟨rfl, rfl⟩

/-- Isaiah 33:16 (Pym 46, 2710). -/
def v1_240 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Mem, .Resh, .Vav, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Mem, .Tsadi, .Dalet, .Vav, .Tav],
    [.Samekh, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Mem, .Shin, .Gimel, .Bet, .Vav],
    [.Lamed, .Het, .Mem, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Yod, .Mem, .Yod, .Vav],
    [.Nun, .Alef, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 46 ∧ verseTotal .Hebrew v1_240 = 2710 := ⟨rfl, rfl⟩

/-- Isaiah 33:17 (Pym 34, 2193). -/
def v1_241 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Pe, .Yod, .Vav],
    [.Tav, .Het, .Zayin, .Yod, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Het, .Qof, .Yod, .MemFinal]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 34 ∧ verseTotal .Hebrew v1_241 = 2193 := ⟨rfl, rfl⟩

/-- Isaiah 33:18 (Pym 38, 1822). -/
def v1_242 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .KafFinal],
    [.Yod, .He, .Gimel, .He],
    [.Alef, .Yod, .Mem, .He],
    [.Alef, .Yod, .He],
    [.Samekh, .Pe, .Resh],
    [.Alef, .Yod, .He],
    [.Shin, .Qof, .Lamed],
    [.Alef, .Yod, .He],
    [.Samekh, .Pe, .Resh],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 38 ∧ verseTotal .Hebrew v1_242 = 1822 := ⟨rfl, rfl⟩

/-- Isaiah 33:19 (Pym 43, 3119). -/
def v1_243 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Ayin, .MemFinal],
    [.Nun, .Vav, .Ayin, .Zayin],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .He],
    [.Ayin, .MemFinal],
    [.Ayin, .Mem, .Qof, .Yod],
    [.Shin, .Pe, .He],
    [.Mem, .Shin, .Mem, .Vav, .Ayin],
    [.Nun, .Lamed, .Ayin, .Gimel],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 43 ∧ verseTotal .Hebrew v1_243 = 3119 := ⟨rfl, rfl⟩

/-- Isaiah 33:20 (Pym 80, 5114). -/
def v1_244 : VerseOf .Hebrew := [
    [.Het, .Zayin, .He],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Qof, .Resh, .Yod, .Tav],
    [.Mem, .Vav, .Ayin, .Dalet, .Nun, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Nun, .Vav, .He],
    [.Shin, .Alef, .Nun, .NunFinal],
    [.Alef, .He, .Lamed],
    [.Bet, .Lamed],
    [.Yod, .Tsadi, .Ayin, .NunFinal],
    [.Bet, .Lamed],
    [.Yod, .Samekh, .Ayin],
    [.Yod, .Tav, .Dalet, .Tav, .Yod, .Vav],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Bet, .Lamed, .Yod, .Vav],
    [.Bet, .Lamed],
    [.Yod, .Nun, .Tav, .Qof, .Vav]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 80 ∧ verseTotal .Hebrew v1_244 = 5114 := ⟨rfl, rfl⟩

/-- Isaiah 33:21 (Pym 67, 3334). -/
def v1_245 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Dalet, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Nun, .He, .Resh, .Yod, .MemFinal],
    [.Yod, .Alef, .Resh, .Yod, .MemFinal],
    [.Resh, .Het, .Bet, .Yod],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Bet, .Lamed],
    [.Tav, .Lamed, .KafFinal],
    [.Bet, .Vav],
    [.Alef, .Nun, .Yod],
    [.Shin, .Yod, .Tet],
    [.Vav, .Tsadi, .Yod],
    [.Alef, .Dalet, .Yod, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh, .Nun, .Vav]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 67 ∧ verseTotal .Hebrew v1_245 = 3334 := ⟨rfl, rfl⟩

/-- Isaiah 33:22 (Pym 40, 1467). -/
def v1_246 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Pe, .Tet, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Qof, .Qof, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Kaf, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 40 ∧ verseTotal .Hebrew v1_246 = 1467 := ⟨rfl, rfl⟩

/-- Isaiah 33:23 (Pym 55, 3142). -/
def v1_247 : VerseOf .Hebrew := [
    [.Nun, .Tet, .Shin, .Vav],
    [.Het, .Bet, .Lamed, .Yod, .KafFinal],
    [.Bet, .Lamed],
    [.Yod, .Het, .Zayin, .Qof, .Vav],
    [.Kaf, .NunFinal],
    [.Tav, .Resh, .Nun, .MemFinal],
    [.Bet, .Lamed],
    [.Pe, .Resh, .Shin, .Vav],
    [.Nun, .Samekh],
    [.Alef, .Zayin],
    [.Het, .Lamed, .Qof],
    [.Ayin, .Dalet],
    [.Shin, .Lamed, .Lamed],
    [.Mem, .Resh, .Bet, .He],
    [.Pe, .Samekh, .Het, .Yod, .MemFinal],
    [.Bet, .Zayin, .Zayin, .Vav],
    [.Bet, .Zayin]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 55 ∧ verseTotal .Hebrew v1_247 = 3142 := ⟨rfl, rfl⟩

/-- Isaiah 33:24 (Pym 30, 2033). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Lamed],
    [.Yod, .Alef, .Mem, .Resh],
    [.Shin, .Kaf, .NunFinal],
    [.Het, .Lamed, .Yod, .Tav, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .He],
    [.Nun, .Shin, .Alef],
    [.Ayin, .Vav, .NunFinal]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 30 ∧ verseTotal .Hebrew v1_248 = 2033 := ⟨rfl, rfl⟩

/-- Isaiah 34:1 (Pym 49, 3230). -/
def v1_249 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Vav, .Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Tav, .Shin, .Mem, .Ayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Alef, .He],
    [.Tav, .Bet, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Alef, .Tsadi, .Alef, .Yod, .He]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 49 ∧ verseTotal .Hebrew v1_249 = 3230 := ⟨rfl, rfl⟩

/-- Isaiah 34:2 (Pym 45, 1804). -/
def v1_250 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Tsadi, .PeFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .MemFinal],
    [.He, .Het, .Resh, .Yod, .Mem, .MemFinal],
    [.Nun, .Tav, .Nun, .MemFinal],
    [.Lamed, .Tet, .Bet, .Het]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 45 ∧ verseTotal .Hebrew v1_250 = 1804 := ⟨rfl, rfl⟩

/-- Isaiah 34:3 (Pym 40, 1838). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Lamed, .Kaf, .Vav],
    [.Vav, .Pe, .Gimel, .Resh, .Yod, .He, .MemFinal],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .Alef, .Shin, .MemFinal],
    [.Vav, .Nun, .Mem, .Samekh, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Mem, .Dalet, .Mem, .MemFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 40 ∧ verseTotal .Hebrew v1_251 = 1838 := ⟨rfl, rfl⟩

/-- Isaiah 34:4 (Pym 62, 3211). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Mem, .Qof, .Vav],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Gimel, .Lamed, .Vav],
    [.Kaf, .Samekh, .Pe, .Resh],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .MemFinal],
    [.Yod, .Bet, .Vav, .Lamed],
    [.Kaf, .Nun, .Bet, .Lamed],
    [.Ayin, .Lamed, .He],
    [.Mem, .Gimel, .Pe, .NunFinal],
    [.Vav, .Kaf, .Nun, .Bet, .Lamed, .Tav],
    [.Mem, .Tav, .Alef, .Nun, .He]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 62 ∧ verseTotal .Hebrew v1_252 = 3211 := ⟨rfl, rfl⟩

/-- Isaiah 34:5 (Pym 41, 3001). -/
def v1_253 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Vav, .Tav, .He],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Het, .Resh, .Bet, .Yod],
    [.He, .Nun, .He],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Tav, .Resh, .Dalet],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Het, .Resh, .Mem, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 41 ∧ verseTotal .Hebrew v1_253 = 3001 := ⟨rfl, rfl⟩

/-- Isaiah 34:6 (Pym 82, 3171). -/
def v1_254 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef, .He],
    [.Dalet, .MemFinal],
    [.He, .Dalet, .Shin, .Nun, .He],
    [.Mem, .Het, .Lamed, .Bet],
    [.Mem, .Dalet, .MemFinal],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Het, .Lamed, .Bet],
    [.Kaf, .Lamed, .Yod, .Vav, .Tav],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Bet, .Tsadi, .Resh, .He],
    [.Vav, .Tet, .Bet, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 82 ∧ verseTotal .Hebrew v1_254 = 3171 := ⟨rfl, rfl⟩

/-- Isaiah 34:7 (Pym 51, 3248). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Resh, .Alef, .Mem, .Yod, .MemFinal],
    [.Ayin, .Mem, .MemFinal],
    [.Vav, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Resh, .Vav, .Tav, .He],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Mem, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Pe, .Resh, .MemFinal],
    [.Mem, .Het, .Lamed, .Bet],
    [.Yod, .Dalet, .Shin, .NunFinal]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 51 ∧ verseTotal .Hebrew v1_255 = 3248 := ⟨rfl, rfl⟩

/-- Isaiah 34:8 (Pym 30, 1906). -/
def v1_256 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Nun, .Qof, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Resh, .Yod, .Bet],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 30 ∧ verseTotal .Hebrew v1_256 = 1906 := ⟨rfl, rfl⟩

/-- Isaiah 34:9 (Pym 43, 3387). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Nun, .He, .Pe, .Kaf, .Vav],
    [.Nun, .Het, .Lamed, .Yod, .He],
    [.Lamed, .Zayin, .Pe, .Tav],
    [.Vav, .Ayin, .Pe, .Resh, .He],
    [.Lamed, .Gimel, .Pe, .Resh, .Yod, .Tav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Zayin, .Pe, .Tav],
    [.Bet, .Ayin, .Resh, .He]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 43 ∧ verseTotal .Hebrew v1_257 = 3387 := ⟨rfl, rfl⟩

/-- Isaiah 34:10 (Pym 57, 3167). -/
def v1_258 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Vav, .Mem, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Shin, .Nun, .He],
    [.Mem, .Dalet, .Vav, .Resh],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Tav, .Het, .Resh, .Bet],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Nun, .Tsadi, .Het, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Bet, .Resh],
    [.Bet, .He]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 57 ∧ verseTotal .Hebrew v1_258 = 3167 := ⟨rfl, rfl⟩

/-- Isaiah 34:11 (Pym 52, 3131). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Shin, .Vav, .He],
    [.Qof, .Alef, .Tav],
    [.Vav, .Qof, .Pe, .Vav, .Dalet],
    [.Vav, .Yod, .Nun, .Shin, .Vav, .PeFinal],
    [.Vav, .Ayin, .Resh, .Bet],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Bet, .He],
    [.Vav, .Nun, .Tet, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Qof, .Vav],
    [.Tav, .He, .Vav],
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Bet, .He, .Vav]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 52 ∧ verseTotal .Hebrew v1_259 = 3131 := ⟨rfl, rfl⟩

/-- Isaiah 34:12 (Pym 34, 1791). -/
def v1_260 : VerseOf .Hebrew := [
    [.Het, .Resh, .Yod, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Lamed, .Vav, .Kaf, .He],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Alef, .Pe, .Samekh]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 34 ∧ verseTotal .Hebrew v1_260 = 1791 := ⟨rfl, rfl⟩

/-- Isaiah 34:13 (Pym 57, 4278). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Tav, .He],
    [.Alef, .Resh, .Mem, .Nun, .Tav, .Yod, .He],
    [.Samekh, .Yod, .Resh, .Yod, .MemFinal],
    [.Qof, .Mem, .Vav, .Shin],
    [.Vav, .Het, .Vav, .Het],
    [.Bet, .Mem, .Bet, .Tsadi, .Resh, .Yod, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Nun, .Vav, .He],
    [.Tav, .Nun, .Yod, .MemFinal],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Yod, .Ayin, .Nun, .He]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 57 ∧ verseTotal .Hebrew v1_261 = 4278 := ⟨rfl, rfl⟩

/-- Isaiah 34:14 (Pym 56, 3700). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Gimel, .Shin, .Vav],
    [.Tsadi, .Yod, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .KafFinal],
    [.Shin, .MemFinal],
    [.He, .Resh, .Gimel, .Yod, .Ayin, .He],
    [.Lamed, .Yod, .Lamed, .Yod, .Tav],
    [.Vav, .Mem, .Tsadi, .Alef, .He],
    [.Lamed, .He],
    [.Mem, .Nun, .Vav, .Het]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 56 ∧ verseTotal .Hebrew v1_262 = 3700 := ⟨rfl, rfl⟩

/-- Isaiah 34:15 (Pym 51, 3772). -/
def v1_263 : VerseOf .Hebrew := [
    [.Shin, .Mem, .He],
    [.Qof, .Nun, .Nun, .He],
    [.Qof, .Pe, .Vav, .Zayin],
    [.Vav, .Tav, .Mem, .Lamed, .Tet],
    [.Vav, .Bet, .Qof, .Ayin, .He],
    [.Vav, .Dalet, .Gimel, .Resh, .He],
    [.Bet, .Tsadi, .Lamed, .He],
    [.Alef, .KafFinal],
    [.Shin, .MemFinal],
    [.Nun, .Qof, .Bet, .Tsadi, .Vav],
    [.Dalet, .Yod, .Vav, .Tav],
    [.Alef, .Shin, .He],
    [.Resh, .Ayin, .Vav, .Tav, .He]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 51 ∧ verseTotal .Hebrew v1_263 = 3772 := ⟨rfl, rfl⟩

/-- Isaiah 34:16 (Pym 69, 4119). -/
def v1_264 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Shin, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Het, .Tav],
    [.Mem, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Dalet, .Resh, .He],
    [.Alef, .Shin, .He],
    [.Resh, .Ayin, .Vav, .Tav, .He],
    [.Lamed, .Alef],
    [.Pe, .Qof, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Pe, .Yod],
    [.He, .Vav, .Alef],
    [.Tsadi, .Vav, .He],
    [.Vav, .Resh, .Vav, .Het, .Vav],
    [.He, .Vav, .Alef],
    [.Qof, .Bet, .Tsadi, .NunFinal]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 69 ∧ verseTotal .Hebrew v1_264 = 4119 := ⟨rfl, rfl⟩

/-- Isaiah 34:17 (Pym 57, 2819). -/
def v1_265 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.He, .Pe, .Yod, .Lamed],
    [.Lamed, .He, .NunFinal],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Vav, .Yod, .Dalet, .Vav],
    [.Het, .Lamed, .Qof, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Qof, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Yod, .Resh, .Shin, .Vav, .He],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Bet, .He]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 57 ∧ verseTotal .Hebrew v1_265 = 2819 := ⟨rfl, rfl⟩

/-- Isaiah 35:1 (Pym 32, 2973). -/
def v1_266 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Shin, .Vav, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Tsadi, .Yod, .He],
    [.Vav, .Tav, .Gimel, .Lamed],
    [.Ayin, .Resh, .Bet, .He],
    [.Vav, .Tav, .Pe, .Resh, .Het],
    [.Kaf, .Het, .Bet, .Tsadi, .Lamed, .Tav]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 32 ∧ verseTotal .Hebrew v1_266 = 2973 := ⟨rfl, rfl⟩

/-- Isaiah 35:2 (Pym 74, 4662). -/
def v1_267 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Het],
    [.Tav, .Pe, .Resh, .Het],
    [.Vav, .Tav, .Gimel, .Lamed],
    [.Alef, .PeFinal],
    [.Gimel, .Yod, .Lamed, .Tav],
    [.Vav, .Resh, .Nun, .NunFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He],
    [.He, .Dalet, .Resh],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .He, .Shin, .Resh, .Vav, .NunFinal],
    [.He, .Mem, .He],
    [.Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.He, .Dalet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 74 ∧ verseTotal .Hebrew v1_267 = 4662 := ⟨rfl, rfl⟩

/-- Isaiah 35:3 (Pym 27, 2042). -/
def v1_268 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Qof, .Vav],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Resh, .Pe, .Vav, .Tav],
    [.Vav, .Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Shin, .Lamed, .Vav, .Tav],
    [.Alef, .Mem, .Tsadi, .Vav]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 27 ∧ verseTotal .Hebrew v1_268 = 2042 := ⟨rfl, rfl⟩

/-- Isaiah 35:4 (Pym 61, 2400). -/
def v1_269 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Nun, .Mem, .He, .Resh, .Yod],
    [.Lamed, .Bet],
    [.Het, .Zayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.He, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Nun, .Qof, .MemFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Yod, .Shin, .Ayin, .Kaf, .MemFinal]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 61 ∧ verseTotal .Hebrew v1_269 = 2400 := ⟨rfl, rfl⟩

/-- Isaiah 35:5 (Pym 33, 2692). -/
def v1_270 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Pe, .Qof, .Het, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Zayin, .Nun, .Yod],
    [.Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Tav, .Pe, .Tav, .Het, .Nun, .He]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 33 ∧ verseTotal .Hebrew v1_270 = 2692 := ⟨rfl, rfl⟩

/-- Isaiah 35:6 (Pym 50, 2396). -/
def v1_271 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Dalet, .Lamed, .Gimel],
    [.Kaf, .Alef, .Yod, .Lamed],
    [.Pe, .Samekh, .Het],
    [.Vav, .Tav, .Resh, .NunFinal],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Alef, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Qof, .Ayin, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Bet, .He]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 50 ∧ verseTotal .Hebrew v1_271 = 2396 := ⟨rfl, rfl⟩

/-- Isaiah 35:7 (Pym 51, 2451). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Shin, .Resh, .Bet],
    [.Lamed, .Alef, .Gimel, .MemFinal],
    [.Vav, .Tsadi, .Mem, .Alef, .Vav, .NunFinal],
    [.Lamed, .Mem, .Bet, .Vav, .Ayin, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav, .He],
    [.Tav, .Nun, .Yod, .MemFinal],
    [.Resh, .Bet, .Tsadi, .He],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Lamed, .Qof, .Nun, .He],
    [.Vav, .Gimel, .Mem, .Alef]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 51 ∧ verseTotal .Hebrew v1_272 = 2451 := ⟨rfl, rfl⟩

/-- Isaiah 35:8 (Pym 66, 3159). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Mem, .Samekh, .Lamed, .Vav, .Lamed],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Tet, .Mem, .Alef],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Mem, .Vav],
    [.He, .Lamed, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Vav, .Alef, .Vav, .Yod, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Ayin, .Vav]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 66 ∧ verseTotal .Hebrew v1_273 = 3159 := ⟨rfl, rfl⟩

/-- Isaiah 35:9 (Pym 47, 2683). -/
def v1_274 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Alef, .Resh, .Yod, .He],
    [.Vav, .Pe, .Resh, .Yod, .TsadiFinal],
    [.Het, .Yod, .Vav, .Tav],
    [.Bet, .Lamed],
    [.Yod, .Ayin, .Lamed, .Nun, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Shin, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Gimel, .Alef, .Vav, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 47 ∧ verseTotal .Hebrew v1_274 = 2683 := ⟨rfl, rfl⟩

/-- Isaiah 35:10 (Pym 69, 4084). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Dalet, .Vav, .Yod, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Bet, .Resh, .Nun, .He],
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Shin, .Mem, .Het, .He],
    [.Yod, .Shin, .Yod, .Gimel, .Vav],
    [.Vav, .Nun, .Samekh, .Vav],
    [.Yod, .Gimel, .Vav, .NunFinal],
    [.Vav, .Alef, .Nun, .Het, .He]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 69 ∧ verseTotal .Hebrew v1_275 = 4084 := ⟨rfl, rfl⟩

/-- Isaiah 36:1 (Pym 66, 4523). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Lamed, .He],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Tav, .Pe, .Shin, .MemFinal]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 66 ∧ verseTotal .Hebrew v1_276 = 4523 := ⟨rfl, rfl⟩

/-- Isaiah 36:2 (Pym 84, 5657). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .Shin],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .Mem, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Het, .Yod, .Lamed],
    [.Kaf, .Bet, .Dalet],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Bet, .Tav, .Ayin, .Lamed, .Tav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .Nun, .He],
    [.Bet, .Mem, .Samekh, .Lamed, .Tav],
    [.Shin, .Dalet, .He],
    [.Kaf, .Vav, .Bet, .Samekh]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 84 ∧ verseTotal .Hebrew v1_277 = 5657 := ⟨rfl, rfl⟩

/-- Isaiah 36:3 (Pym 56, 2784). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Shin, .Bet, .Nun, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Vav, .Alef, .Het],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .PeFinal],
    [.He, .Mem, .Zayin, .Kaf, .Yod, .Resh]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 56 ∧ verseTotal .Hebrew v1_278 = 2784 := ⟨rfl, rfl⟩

/-- Isaiah 36:4 (Pym 68, 3483). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.Alef, .Mem, .Resh, .Vav],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Mem, .He],
    [.He, .Bet, .Tet, .Het, .Vav, .NunFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tet, .Het, .Tav]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 68 ∧ verseTotal .Hebrew v1_279 = 3483 := ⟨rfl, rfl⟩

/-- Isaiah 36:5 (Pym 49, 3978). -/
def v1_280 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Tav, .He],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Bet, .Tet, .Het, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Dalet, .Tav],
    [.Bet, .Yod]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 49 ∧ verseTotal .Hebrew v1_280 = 3978 := ⟨rfl, rfl⟩

/-- Isaiah 36:6 (Pym 86, 4990). -/
def v1_281 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Bet, .Tet, .Het, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Ayin, .Nun, .Tav],
    [.He, .Qof, .Nun, .He],
    [.He, .Resh, .Tsadi, .Vav, .TsadiFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Samekh, .Mem, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Alef],
    [.Bet, .Kaf, .Pe, .Vav],
    [.Vav, .Nun, .Qof, .Bet, .He],
    [.Kaf, .NunFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 86 ∧ verseTotal .Hebrew v1_281 = 4990 := ⟨rfl, rfl⟩

/-- Isaiah 36:7 (Pym 101, 5965). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Tet, .Het, .Nun, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.He, .Samekh, .Yod, .Resh],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Bet, .Mem, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.He, .Zayin, .He],
    [.Tav, .Shin, .Tav, .Het, .Vav, .Vav]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 101 ∧ verseTotal .Hebrew v1_282 = 5965 := ⟨rfl, rfl⟩

/-- Isaiah 36:8 (Pym 63, 4930). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Tav, .Ayin, .Resh, .Bet],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal],
    [.Resh, .Kaf, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 63 ∧ verseTotal .Hebrew v1_283 = 4930 := ⟨rfl, rfl⟩

/-- Isaiah 36:9 (Pym 58, 4029). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Tav, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Pe, .Het, .Tav],
    [.Alef, .Het, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Qof, .Tet, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Bet, .Tet, .Het],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Resh, .Kaf, .Bet],
    [.Vav, .Lamed, .Pe, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 58 ∧ verseTotal .Hebrew v1_284 = 4029 := ⟨rfl, rfl⟩

/-- Isaiah 36:10 (Pym 67, 4642). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .He, .Shin, .Het, .Yod, .Tav, .He]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 67 ∧ verseTotal .Hebrew v1_285 = 4642 := ⟨rfl, rfl⟩

/-- Isaiah 36:11 (Pym 93, 5151). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Nun, .Alef],
    [.Vav, .Yod, .Vav, .Alef, .Het],
    [.Alef, .Lamed],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Resh, .Mem, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Tav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Het, .Vav, .Mem, .He]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 93 ∧ verseTotal .Hebrew v1_286 = 5151 := ⟨rfl, rfl⟩

/-- Isaiah 36:12 (Pym 102, 6401). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.He, .Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed, .Yod, .KafFinal],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Lamed, .Alef],
    [.Ayin, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Het, .Resh, .Alef, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 102 ∧ verseTotal .Hebrew v1_287 = 6401 := ⟨rfl, rfl⟩

/-- Isaiah 36:13 (Pym 60, 3700). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 60 ∧ verseTotal .Hebrew v1_288 = 3700 := ⟨rfl, rfl⟩

/-- Isaiah 36:14 (Pym 40, 1682). -/
def v1_289 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 40 ∧ verseTotal .Hebrew v1_289 = 1682 := ⟨rfl, rfl⟩

/-- Isaiah 36:15 (Pym 64, 3580). -/
def v1_290 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Yod, .Bet, .Tet, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Tsadi, .Lamed],
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 64 ∧ verseTotal .Hebrew v1_290 = 3580 := ⟨rfl, rfl⟩

/-- Isaiah 36:16 (Pym 81, 6044). -/
def v1_291 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav, .Yod],
    [.Bet, .Resh, .Kaf, .He],
    [.Vav, .Tsadi, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Pe, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Tav, .Alef, .Nun, .Tav, .Vav],
    [.Vav, .Shin, .Tav, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Yod],
    [.Bet, .Vav, .Resh, .Vav]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 81 ∧ verseTotal .Hebrew v1_291 = 6044 := ⟨rfl, rfl⟩

/-- Isaiah 36:17 (Pym 50, 3750). -/
def v1_292 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Yod],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .MemFinal]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 50 ∧ verseTotal .Hebrew v1_292 = 3750 := ⟨rfl, rfl⟩

/-- Isaiah 36:18 (Pym 64, 3616). -/
def v1_293 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Samekh, .Yod, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.He, .He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 64 ∧ verseTotal .Hebrew v1_293 = 3616 := ⟨rfl, rfl⟩

/-- Isaiah 36:19 (Pym 47, 2497). -/
def v1_294 : VerseOf .Hebrew := [
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Het, .Mem, .Tav],
    [.Vav, .Alef, .Resh, .Pe, .Dalet],
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Samekh, .Pe, .Resh, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Yod],
    [.He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Mem, .Yod, .Dalet, .Yod]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 47 ∧ verseTotal .Hebrew v1_294 = 2497 := ⟨rfl, rfl⟩

/-- Isaiah 36:20 (Pym 59, 3576). -/
def v1_295 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Yod, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Yod, .Dalet, .Yod]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 59 ∧ verseTotal .Hebrew v1_295 = 3576 := ⟨rfl, rfl⟩

/-- Isaiah 36:21 (Pym 43, 2826). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh, .Yod, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Nun, .He, .Vav]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 43 ∧ verseTotal .Hebrew v1_296 = 2826 := ⟨rfl, rfl⟩

/-- Isaiah 36:22 (Pym 90, 4566). -/
def v1_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Shin, .Bet, .Nun, .Alef],
    [.He, .Samekh, .Vav, .Pe, .Resh],
    [.Vav, .Yod, .Vav, .Alef, .Het],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .PeFinal],
    [.He, .Mem, .Zayin, .Kaf, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Qof, .Resh, .Vav, .Ayin, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Bet],
    [.Shin, .Qof, .He]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 90 ∧ verseTotal .Hebrew v1_297 = 4566 := ⟨rfl, rfl⟩

/-- Isaiah 37:1 (Pym 49, 2859). -/
def v1_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Kaf, .Samekh],
    [.Bet, .Shin, .Qof],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 49 ∧ verseTotal .Hebrew v1_298 = 2859 := ⟨rfl, rfl⟩

/-- Isaiah 37:2 (Pym 77, 5490). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Nun, .Alef],
    [.He, .Samekh, .Vav, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Tav, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Bet, .Shin, .Qof, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal],
    [.He, .Nun, .Bet, .Yod, .Alef]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 77 ∧ verseTotal .Hebrew v1_299 = 5490 := ⟨rfl, rfl⟩

/-- Isaiah 37:3 (Pym 70, 2659). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Vav, .Tav, .Vav, .Kaf, .Het, .He],
    [.Vav, .Nun, .Alef, .Tsadi, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Shin, .Bet, .Resh],
    [.Vav, .Kaf, .Het],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Lamed, .Dalet, .He]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 70 ∧ verseTotal .Hebrew v1_300 = 2659 := ⟨rfl, rfl⟩

/-- Isaiah 37:4 (Pym 109, 7489). -/
def v1_301 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Lamed, .Het, .Resh, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Yod],
    [.Vav, .He, .Vav, .Kaf, .Yod, .Het],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Nun, .Shin, .Alef, .Tav],
    [.Tav, .Pe, .Lamed, .He],
    [.Bet, .Ayin, .Dalet],
    [.He, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .He]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 109 ∧ verseTotal .Hebrew v1_301 = 7489 := ⟨rfl, rfl⟩

/-- Isaiah 37:5 (Pym 27, 774). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 27 ∧ verseTotal .Hebrew v1_302 = 774 := ⟨rfl, rfl⟩

/-- Isaiah 37:6 (Pym 86, 6246). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Dalet, .Pe, .Vav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Vav, .Tav, .Yod]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 86 ∧ verseTotal .Hebrew v1_303 = 6246 := ⟨rfl, rfl⟩

/-- Isaiah 37:7 (Pym 47, 3364). -/
def v1_304 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Vav, .Tav, .NunFinal],
    [.Bet, .Vav],
    [.Resh, .Vav, .Het],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Shin, .Mem, .Vav, .Ayin, .He],
    [.Vav, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 47 ∧ verseTotal .Hebrew v1_304 = 3364 := ⟨rfl, rfl⟩

/-- Isaiah 37:8 (Pym 48, 3435). -/
def v1_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Nun, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Kaf, .Yod],
    [.Nun, .Samekh, .Ayin],
    [.Mem, .Lamed, .Kaf, .Yod, .Shin]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 48 ∧ verseTotal .Hebrew v1_305 = 3435 := ⟨rfl, rfl⟩

/-- Isaiah 37:9 (Pym 61, 3917). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Ayin, .Lamed],
    [.Tav, .Resh, .He, .Qof, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Vav, .Shin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 61 ∧ verseTotal .Hebrew v1_306 = 3917 := ⟨rfl, rfl⟩

/-- Isaiah 37:10 (Pym 77, 5049). -/
def v1_307 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Alef, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Vav, .Tet, .Het],
    [.Bet, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 77 ∧ verseTotal .Hebrew v1_307 = 5049 := ⟨rfl, rfl⟩

/-- Isaiah 37:11 (Pym 48, 4857). -/
def v1_308 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Tav, .He],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Lamed, .He, .Het, .Resh, .Yod, .Mem, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Nun, .Tsadi, .Lamed]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 48 ∧ verseTotal .Hebrew v1_308 = 4857 := ⟨rfl, rfl⟩

/-- Isaiah 37:12 (Pym 64, 5485). -/
def v1_309 : VerseOf .Hebrew := [
    [.He, .He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Gimel, .Vav, .Zayin, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Resh, .NunFinal],
    [.Vav, .Resh, .Tsadi, .PeFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Dalet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Lamed, .Shin, .Resh]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 64 ∧ verseTotal .Hebrew v1_309 = 5485 := ⟨rfl, rfl⟩

/-- Isaiah 37:13 (Pym 38, 1949). -/
def v1_310 : VerseOf .Hebrew := [
    [.Alef, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Mem, .Tav],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .Pe, .Dalet],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Samekh, .Pe, .Resh, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .Ayin],
    [.Vav, .Ayin, .Vav, .He]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 38 ∧ verseTotal .Hebrew v1_310 = 1949 := ⟨rfl, rfl⟩

/-- Isaiah 37:14 (Pym 67, 3077). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Pe, .Resh, .Shin, .He, .Vav],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 67 ∧ verseTotal .Hebrew v1_311 = 3077 := ⟨rfl, rfl⟩

/-- Isaiah 37:15 (Pym 22, 1020). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 22 ∧ verseTotal .Hebrew v1_312 = 1020 := ⟨rfl, rfl⟩

/-- Isaiah 37:16 (Pym 77, 5863). -/
def v1_313 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Bet],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 77 ∧ verseTotal .Hebrew v1_313 = 5863 := ⟨rfl, rfl⟩

/-- Isaiah 37:17 (Pym 65, 3789). -/
def v1_314 : VerseOf .Hebrew := [
    [.He, .Tet, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Pe, .Qof, .Het],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Yod, .Nun, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Het, .Resh, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Yod]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 65 ∧ verseTotal .Hebrew v1_314 = 3789 := ⟨rfl, rfl⟩

/-- Isaiah 37:18 (Pym 39, 2886). -/
def v1_315 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Het, .Resh, .Yod, .Bet, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 39 ∧ verseTotal .Hebrew v1_315 = 2886 := ⟨rfl, rfl⟩

/-- Isaiah 37:19 (Pym 54, 2341). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .TsadiFinal],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .Alef, .Bet, .Dalet, .Vav, .MemFinal]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 54 ∧ verseTotal .Hebrew v1_316 = 2341 := ⟨rfl, rfl⟩

/-- Isaiah 37:20 (Pym 55, 2612). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .KafFinal]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 55 ∧ verseTotal .Hebrew v1_317 = 2612 := ⟨rfl, rfl⟩

/-- Isaiah 37:21 (Pym 74, 4706). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Pe, .Lamed, .Lamed, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 74 ∧ verseTotal .Hebrew v1_318 = 4706 := ⟨rfl, rfl⟩

/-- Isaiah 37:22 (Pym 63, 4558). -/
def v1_319 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Zayin, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Ayin, .Gimel, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Resh, .Alef, .Shin],
    [.He, .Nun, .Yod, .Ayin, .He],
    [.Bet, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 63 ∧ verseTotal .Hebrew v1_319 = 4558 := ⟨rfl, rfl⟩

/-- Isaiah 37:23 (Pym 52, 4725). -/
def v1_320 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Het, .Resh, .Pe, .Tav],
    [.Vav, .Gimel, .Dalet, .Pe, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Yod],
    [.He, .Resh, .Yod, .Mem, .Vav, .Tav, .He],
    [.Qof, .Vav, .Lamed],
    [.Vav, .Tav, .Shin, .Alef],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 52 ∧ verseTotal .Hebrew v1_320 = 4725 := ⟨rfl, rfl⟩

/-- Isaiah 37:24 (Pym 97, 7097). -/
def v1_321 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Het, .Resh, .Pe, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Bet],
    [.Resh, .Kaf, .Bet, .Yod],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Alef, .Kaf, .Resh, .Tav],
    [.Qof, .Vav, .Mem, .Tav],
    [.Alef, .Resh, .Zayin, .Yod, .Vav],
    [.Mem, .Bet, .Het, .Resh],
    [.Bet, .Resh, .Shin, .Yod, .Vav],
    [.Vav, .Alef, .Bet, .Vav, .Alef],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Qof, .Tsadi, .Vav],
    [.Yod, .Ayin, .Resh],
    [.Kaf, .Resh, .Mem, .Lamed, .Vav]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 97 ∧ verseTotal .Hebrew v1_321 = 7097 := ⟨rfl, rfl⟩

/-- Isaiah 37:25 (Pym 38, 3113). -/
def v1_322 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Qof, .Resh, .Tav, .Yod],
    [.Vav, .Shin, .Tav, .Yod, .Tav, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Bet],
    [.Bet, .Kaf, .PeFinal],
    [.Pe, .Ayin, .Mem, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Alef, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Resh]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 38 ∧ verseTotal .Hebrew v1_322 = 3113 := ⟨rfl, rfl⟩

/-- Isaiah 37:26 (Pym 73, 6755). -/
def v1_323 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Lamed, .Mem, .Resh, .Het, .Vav, .Qof],
    [.Alef, .Vav, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Mem, .Yod, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Resh, .Tav, .Yod, .He],
    [.Ayin, .Tav, .He],
    [.He, .Bet, .Alef, .Tav, .Yod, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .He, .Shin, .Alef, .Vav, .Tav],
    [.Gimel, .Lamed, .Yod, .MemFinal],
    [.Nun, .Tsadi, .Yod, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 73 ∧ verseTotal .Hebrew v1_323 = 6755 := ⟨rfl, rfl⟩

/-- Isaiah 37:27 (Pym 56, 4238). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Yod, .He, .NunFinal],
    [.Qof, .Tsadi, .Resh, .Yod],
    [.Yod, .Dalet],
    [.Het, .Tav, .Vav],
    [.Vav, .Bet, .Shin, .Vav],
    [.He, .Yod, .Vav],
    [.Ayin, .Shin, .Bet],
    [.Shin, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Qof],
    [.Dalet, .Shin, .Alef],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Gimel, .Gimel, .Vav, .Tav],
    [.Vav, .Shin, .Dalet, .Mem, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Qof, .Mem, .He]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 56 ∧ verseTotal .Hebrew v1_324 = 4238 := ⟨rfl, rfl⟩

/-- Isaiah 37:28 (Pym 32, 2857). -/
def v1_325 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .KafFinal],
    [.Vav, .Tsadi, .Alef, .Tav, .KafFinal],
    [.Vav, .Bet, .Vav, .Alef, .KafFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Resh, .Gimel, .Zayin, .KafFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 32 ∧ verseTotal .Hebrew v1_325 = 2857 := ⟨rfl, rfl⟩

/-- Isaiah 37:29 (Pym 69, 5454). -/
def v1_326 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.He, .Tav, .Resh, .Gimel, .Zayin, .KafFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Shin, .Alef, .Nun, .Nun, .KafFinal],
    [.Ayin, .Lamed, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Het, .Het, .Yod],
    [.Bet, .Alef, .Pe, .KafFinal],
    [.Vav, .Mem, .Tav, .Gimel, .Yod],
    [.Bet, .Shin, .Pe, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Shin, .Yod, .Bet, .Tav, .Yod, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Tav],
    [.Bet, .He]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 69 ∧ verseTotal .Hebrew v1_326 = 5454 := ⟨rfl, rfl⟩

/-- Isaiah 37:30 (Pym 75, 5508). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Lamed, .KafFinal],
    [.He, .Alef, .Vav, .Tav],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.He, .Shin, .Nun, .He],
    [.Samekh, .Pe, .Yod, .Het],
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Shin, .Het, .Yod, .Samekh],
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod, .Tav],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Qof, .Tsadi, .Resh, .Vav],
    [.Vav, .Nun, .Tet, .Ayin, .Vav],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Kaf, .Vav, .Lamed],
    [.Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 75 ∧ verseTotal .Hebrew v1_327 = 5508 := ⟨rfl, rfl⟩

/-- Isaiah 37:31 (Pym 43, 3423). -/
def v1_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .He],
    [.Pe, .Lamed, .Yod, .Tet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Nun, .Shin, .Alef, .Resh, .He],
    [.Shin, .Resh, .Shin],
    [.Lamed, .Mem, .Tet, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Pe, .Resh, .Yod],
    [.Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 43 ∧ verseTotal .Hebrew v1_328 = 3423 := ⟨rfl, rfl⟩

/-- Isaiah 37:32 (Pym 50, 4858). -/
def v1_329 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .Tsadi, .Alef],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Vav, .Pe, .Lamed, .Yod, .Tet, .He],
    [.Mem, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Qof, .Nun, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Zayin, .Alef, .Tav]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 50 ∧ verseTotal .Hebrew v1_329 = 4858 := ⟨rfl, rfl⟩

/-- Isaiah 37:33 (Pym 75, 3521). -/
def v1_330 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Resh, .He],
    [.Shin, .MemFinal],
    [.Het, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Dalet, .Mem, .Nun, .He],
    [.Mem, .Gimel, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Samekh, .Lamed, .Lamed, .He]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 75 ∧ verseTotal .Hebrew v1_330 = 3521 := ⟨rfl, rfl⟩

/-- Isaiah 37:34 (Pym 39, 1957). -/
def v1_331 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Bet, .He],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 39 ∧ verseTotal .Hebrew v1_331 = 1957 := ⟨rfl, rfl⟩

/-- Isaiah 37:35 (Pym 40, 2195). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Nun, .Vav, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Lamed, .Mem, .Ayin, .Nun, .Yod],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 40 ∧ verseTotal .Hebrew v1_332 = 2195 := ⟨rfl, rfl⟩

/-- Isaiah 37:36 (Pym 69, 3514). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Kaf, .He],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Alef, .Shin, .Vav, .Resh],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Pe, .Gimel, .Resh, .Yod, .MemFinal],
    [.Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 69 ∧ verseTotal .Hebrew v1_333 = 3514 := ⟨rfl, rfl⟩

/-- Isaiah 37:37 (Pym 35, 1898). -/
def v1_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Nun, .Yod, .Nun, .Vav, .He]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 35 ∧ verseTotal .Hebrew v1_334 = 1898 := ⟨rfl, rfl⟩

/-- Isaiah 37:38 (Pym 85, 5213). -/
def v1_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Vav, .Alef],
    [.Mem, .Shin, .Tav, .Het, .Vav, .He],
    [.Bet, .Yod, .Tav],
    [.Nun, .Samekh, .Resh, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Alef, .Dalet, .Resh, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Resh, .Alef, .Tsadi, .Resh],
    [.Bet, .Nun, .Yod, .Vav],
    [.He, .Kaf, .He, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .He, .Mem, .He],
    [.Nun, .Mem, .Lamed, .Tet, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .Resh, .Tet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Resh],
    [.Het, .Dalet, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 85 ∧ verseTotal .Hebrew v1_335 = 5213 := ⟨rfl, rfl⟩

/-- Isaiah 38:1 (Pym 86, 4027). -/
def v1_336 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Het, .Lamed, .He],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav],
    [.Lamed, .Bet, .Yod, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Yod, .He]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 86 ∧ verseTotal .Hebrew v1_336 = 4027 := ⟨rfl, rfl⟩

/-- Isaiah 38:2 (Pym 32, 1319). -/
def v1_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 32 ∧ verseTotal .Hebrew v1_337 = 1319 := ⟨rfl, rfl⟩

/-- Isaiah 38:3 (Pym 78, 4661). -/
def v1_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Alef, .Mem, .Tav],
    [.Vav, .Bet, .Lamed, .Bet],
    [.Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 78 ∧ verseTotal .Hebrew v1_338 = 4661 := ⟨rfl, rfl⟩

/-- Isaiah 38:4 (Pym 23, 966). -/
def v1_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 23 ∧ verseTotal .Hebrew v1_339 = 966 := ⟨rfl, rfl⟩

/-- Isaiah 38:5 (Pym 85, 6696). -/
def v1_340 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tav, .Pe, .Lamed, .Tav, .KafFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Ayin, .Tav, .KafFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 85 ∧ verseTotal .Hebrew v1_340 = 6696 := ⟨rfl, rfl⟩

/-- Isaiah 38:6 (Pym 43, 3272). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Kaf, .PeFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Tsadi, .Yod, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Gimel, .Nun, .Vav, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 43 ∧ verseTotal .Hebrew v1_341 = 3272 := ⟨rfl, rfl⟩

/-- Isaiah 38:7 (Pym 42, 3195). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Lamed, .KafFinal],
    [.He, .Alef, .Vav, .Tav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 42 ∧ verseTotal .Hebrew v1_342 = 3195 := ⟨rfl, rfl⟩

/-- Isaiah 38:8 (Pym 81, 8987). -/
def v1_343 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Tsadi, .Lamed],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet, .He],
    [.Bet, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Het, .Zayin],
    [.Bet, .Shin, .Mem, .Shin],
    [.Alef, .Het, .Resh, .Nun, .Yod, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Tav, .Shin, .Bet],
    [.He, .Shin, .Mem, .Shin],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet, .He]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 81 ∧ verseTotal .Hebrew v1_343 = 8987 := ⟨rfl, rfl⟩

/-- Isaiah 38:9 (Pym 33, 1322). -/
def v1_344 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Tav, .Bet],
    [.Lamed, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Het, .Lamed, .Tav, .Vav],
    [.Vav, .Yod, .Het, .Yod],
    [.Mem, .Het, .Lamed, .Yod, .Vav]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 33 ∧ verseTotal .Hebrew v1_344 = 1322 := ⟨rfl, rfl⟩

/-- Isaiah 38:10 (Pym 41, 3773). -/
def v1_345 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Bet, .Dalet, .Mem, .Yod],
    [.Yod, .Mem, .Yod],
    [.Alef, .Lamed, .Kaf, .He],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Yod, .Tav, .Resh],
    [.Shin, .Nun, .Vav, .Tav, .Yod]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 41 ∧ verseTotal .Hebrew v1_345 = 3773 := ⟨rfl, rfl⟩

/-- Isaiah 38:11 (Pym 46, 1943). -/
def v1_346 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Alef, .He],
    [.Yod, .He],
    [.Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Yod, .Tet],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Het, .Dalet, .Lamed]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 46 ∧ verseTotal .Hebrew v1_346 = 1943 := ⟨rfl, rfl⟩

/-- Isaiah 38:12 (Pym 61, 3172). -/
def v1_347 : VerseOf .Hebrew := [
    [.Dalet, .Vav, .Resh, .Yod],
    [.Nun, .Samekh, .Ayin],
    [.Vav, .Nun, .Gimel, .Lamed, .He],
    [.Mem, .Nun, .Yod],
    [.Kaf, .Alef, .He, .Lamed],
    [.Resh, .Ayin, .Yod],
    [.Qof, .Pe, .Dalet, .Tav, .Yod],
    [.Kaf, .Alef, .Resh, .Gimel],
    [.Het, .Yod, .Yod],
    [.Mem, .Dalet, .Lamed, .He],
    [.Yod, .Bet, .Tsadi, .Ayin, .Nun, .Yod],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Yod, .Lamed, .He],
    [.Tav, .Shin, .Lamed, .Yod, .Mem, .Nun, .Yod]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 61 ∧ verseTotal .Hebrew v1_347 = 3172 := ⟨rfl, rfl⟩

/-- Isaiah 38:13 (Pym 45, 3666). -/
def v1_348 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Yod, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Kaf, .Alef, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Shin, .Bet, .Resh],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Yod, .Lamed, .He],
    [.Tav, .Shin, .Lamed, .Yod, .Mem, .Nun, .Yod]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 45 ∧ verseTotal .Hebrew v1_348 = 3666 := ⟨rfl, rfl⟩

/-- Isaiah 38:14 (Pym 51, 2349). -/
def v1_349 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .Vav, .Samekh],
    [.Ayin, .Gimel, .Vav, .Resh],
    [.Kaf, .NunFinal],
    [.Alef, .Tsadi, .Pe, .Tsadi, .PeFinal],
    [.Alef, .He, .Gimel, .He],
    [.Kaf, .Yod, .Vav, .Nun, .He],
    [.Dalet, .Lamed, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Mem, .Resh, .Vav, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Ayin, .Shin, .Qof, .He],
    [.Lamed, .Yod],
    [.Ayin, .Resh, .Bet, .Nun, .Yod]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 51 ∧ verseTotal .Hebrew v1_349 = 2349 := ⟨rfl, rfl⟩

/-- Isaiah 38:15 (Pym 38, 2542). -/
def v1_350 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Alef, .Dalet, .Dalet, .He],
    [.Kaf, .Lamed],
    [.Shin, .Nun, .Vav, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Resh],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 38 ∧ verseTotal .Hebrew v1_350 = 2542 := ⟨rfl, rfl⟩

/-- Isaiah 38:16 (Pym 41, 1292). -/
def v1_351 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Het, .Yod, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Bet, .He, .NunFinal],
    [.Het, .Yod, .Yod],
    [.Resh, .Vav, .Het, .Yod],
    [.Vav, .Tav, .Het, .Lamed, .Yod, .Mem, .Nun, .Yod],
    [.Vav, .He, .Het, .Yod, .Nun, .Yod]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 41 ∧ verseTotal .Hebrew v1_351 = 1292 := ⟨rfl, rfl⟩

/-- Isaiah 38:17 (Pym 53, 4547). -/
def v1_352 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Resh],
    [.Vav, .Alef, .Tav, .He],
    [.Het, .Shin, .Qof, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Shin, .Het, .Tav],
    [.Bet, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.He, .Shin, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Gimel, .Vav, .KafFinal],
    [.Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Yod]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 53 ∧ verseTotal .Hebrew v1_352 = 4547 := ⟨rfl, rfl⟩

/-- Isaiah 38:18 (Pym 41, 2848). -/
def v1_353 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Tav, .Vav, .Dalet, .KafFinal],
    [.Mem, .Vav, .Tav],
    [.Yod, .He, .Lamed, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Resh, .Vav],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 41 ∧ verseTotal .Hebrew v1_353 = 2848 := ⟨rfl, rfl⟩

/-- Isaiah 38:19 (Pym 38, 1002). -/
def v1_354 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Het, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Vav, .Dalet, .KafFinal],
    [.Kaf, .Mem, .Vav, .Nun, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Bet],
    [.Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Vav, .Dalet, .Yod, .Ayin],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 38 ∧ verseTotal .Hebrew v1_354 = 1002 := ⟨rfl, rfl⟩

/-- Isaiah 38:20 (Pym 42, 1917). -/
def v1_355 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Vav, .Nun, .Gimel, .Nun, .Vav, .Tav, .Yod],
    [.Nun, .Nun, .Gimel, .NunFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 42 ∧ verseTotal .Hebrew v1_355 = 1917 := ⟨rfl, rfl⟩

/-- Isaiah 38:21 (Pym 41, 2689). -/
def v1_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Yod, .Shin, .Alef, .Vav],
    [.Dalet, .Bet, .Lamed, .Tav],
    [.Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Resh, .Het, .Vav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Het, .Yod, .NunFinal],
    [.Vav, .Yod, .Het, .Yod]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 41 ∧ verseTotal .Hebrew v1_356 = 2689 := ⟨rfl, rfl⟩

/-- Isaiah 38:22 (Pym 29, 1419). -/
def v1_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .He],
    [.Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Ayin, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 29 ∧ verseTotal .Hebrew v1_357 = 1419 := ⟨rfl, rfl⟩

/-- Isaiah 39:1 (Pym 65, 2737). -/
def v1_358 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Shin, .Lamed, .Het],
    [.Mem, .Resh, .Dalet, .KafFinal],
    [.Bet, .Lamed, .Alef, .Dalet, .NunFinal],
    [.Bet, .NunFinal],
    [.Bet, .Lamed, .Alef, .Dalet, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Kaf, .Yod],
    [.Het, .Lamed, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 65 ∧ verseTotal .Hebrew v1_358 = 2737 := ⟨rfl, rfl⟩

/-- Isaiah 39:2 (Pym 132, 10068). -/
def v1_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Nun, .Kaf, .Tav, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Mem, .NunFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Alef, .Tsadi, .Resh, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Resh, .Alef, .MemFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Mem, .Shin, .Lamed, .Tav, .Vav]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 132 ∧ verseTotal .Hebrew v1_359 = 10068 := ⟨rfl, rfl⟩

/-- Isaiah 39:3 (Pym 95, 3147). -/
def v1_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Mem, .Bet, .Bet, .Lamed]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 95 ∧ verseTotal .Hebrew v1_360 = 3147 := ⟨rfl, rfl⟩

/-- Isaiah 39:4 (Pym 68, 5083). -/
def v1_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Resh, .Alef, .Vav],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav, .Yod],
    [.Resh, .Alef, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Resh, .Alef, .Yod, .Tav, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav, .Tsadi, .Resh, .Tav, .Yod]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 68 ∧ verseTotal .Hebrew v1_361 = 5083 := ⟨rfl, rfl⟩

/-- Isaiah 39:5 (Pym 34, 1966). -/
def v1_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 34 ∧ verseTotal .Hebrew v1_362 = 1966 := ⟨rfl, rfl⟩

/-- Isaiah 39:6 (Pym 66, 4098). -/
def v1_363 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Resh, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Tav, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 66 ∧ verseTotal .Hebrew v1_363 = 4098 := ⟨rfl, rfl⟩

/-- Isaiah 39:7 (Pym 49, 2509). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Vav, .Lamed, .Yod, .Dalet],
    [.Yod, .Qof, .Het, .Vav],
    [.Vav, .He, .Yod, .Vav],
    [.Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 49 ∧ verseTotal .Hebrew v1_364 = 2509 := ⟨rfl, rfl⟩

/-- Isaiah 39:8 (Pym 59, 3383). -/
def v1_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Tet, .Vav, .Bet],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Mem, .Tav],
    [.Bet, .Yod, .Mem, .Yod]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 59 ∧ verseTotal .Hebrew v1_365 = 3383 := ⟨rfl, rfl⟩

/-- Isaiah 40:1 (Pym 21, 685). -/
def v1_366 : VerseOf .Hebrew := [
    [.Nun, .Het, .Mem, .Vav],
    [.Nun, .Het, .Mem, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 21 ∧ verseTotal .Hebrew v1_366 = 685 := ⟨rfl, rfl⟩

/-- Isaiah 40:2 (Pym 70, 2917). -/
def v1_367 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .He],
    [.Tsadi, .Bet, .Alef, .He],
    [.Kaf, .Yod],
    [.Nun, .Resh, .Tsadi, .He],
    [.Ayin, .Vav, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Qof, .Het, .He],
    [.Mem, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .He]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 70 ∧ verseTotal .Hebrew v1_367 = 2917 := ⟨rfl, rfl⟩

/-- Isaiah 40:3 (Pym 42, 2139). -/
def v1_368 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Qof, .Vav, .Resh, .Alef],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Pe, .Nun, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Resh, .Vav],
    [.Bet, .Ayin, .Resh, .Bet, .He],
    [.Mem, .Samekh, .Lamed, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 42 ∧ verseTotal .Hebrew v1_368 = 2139 := ⟨rfl, rfl⟩

/-- Isaiah 40:4 (Pym 50, 2535). -/
def v1_369 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Gimel, .Yod, .Alef],
    [.Yod, .Nun, .Shin, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.He, .Resh],
    [.Vav, .Gimel, .Bet, .Ayin, .He],
    [.Yod, .Shin, .Pe, .Lamed, .Vav],
    [.Vav, .He, .Yod, .He],
    [.He, .Ayin, .Qof, .Bet],
    [.Lamed, .Mem, .Yod, .Shin, .Vav, .Resh],
    [.Vav, .He, .Resh, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Ayin, .He]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 50 ∧ verseTotal .Hebrew v1_369 = 2535 := ⟨rfl, rfl⟩

/-- Isaiah 40:5 (Pym 37, 1297). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .Lamed, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Yod, .Het, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 37 ∧ verseTotal .Hebrew v1_370 = 1297 := ⟨rfl, rfl⟩

/-- Isaiah 40:6 (Pym 44, 2795). -/
def v1_371 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Qof, .Resh, .Alef],
    [.Kaf, .Lamed],
    [.He, .Bet, .Shin, .Resh],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Kaf, .Tsadi, .Yod, .TsadiFinal],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 44 ∧ verseTotal .Hebrew v1_371 = 2795 := ⟨rfl, rfl⟩

/-- Isaiah 40:7 (Pym 38, 2021). -/
def v1_372 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Nun, .Bet, .Lamed],
    [.Tsadi, .Yod, .TsadiFinal],
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Shin, .Bet, .He],
    [.Bet, .Vav],
    [.Alef, .Kaf, .NunFinal],
    [.Het, .Tsadi, .Yod, .Resh],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 38 ∧ verseTotal .Hebrew v1_372 = 2021 := ⟨rfl, rfl⟩

/-- Isaiah 40:8 (Pym 32, 1538). -/
def v1_373 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Nun, .Bet, .Lamed],
    [.Tsadi, .Yod, .TsadiFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 32 ∧ verseTotal .Hebrew v1_373 = 1538 := ⟨rfl, rfl⟩

/-- Isaiah 40:9 (Pym 78, 5226). -/
def v1_374 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Gimel, .Bet, .He],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .KafFinal],
    [.Mem, .Bet, .Shin, .Resh, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Resh, .Yod, .Mem, .Yod],
    [.Bet, .Kaf, .Het],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Mem, .Bet, .Shin, .Resh, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Resh, .Yod, .Mem, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 78 ∧ verseTotal .Hebrew v1_374 = 5226 := ⟨rfl, rfl⟩

/-- Isaiah 40:10 (Pym 51, 2748). -/
def v1_375 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Het, .Zayin, .Qof],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Mem, .Shin, .Lamed, .He],
    [.Lamed, .Vav],
    [.He, .Nun, .He],
    [.Shin, .Kaf, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Pe, .Ayin, .Lamed, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 51 ∧ verseTotal .Hebrew v1_375 = 2748 := ⟨rfl, rfl⟩

/-- Isaiah 40:11 (Pym 43, 2481). -/
def v1_376 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Ayin, .He],
    [.Ayin, .Dalet, .Resh, .Vav],
    [.Yod, .Resh, .Ayin, .He],
    [.Bet, .Zayin, .Resh, .Ayin, .Vav],
    [.Yod, .Qof, .Bet, .TsadiFinal],
    [.Tet, .Lamed, .Alef, .Yod, .MemFinal],
    [.Vav, .Bet, .Het, .Yod, .Qof, .Vav],
    [.Yod, .Shin, .Alef],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Yod, .Nun, .He, .Lamed]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 43 ∧ verseTotal .Hebrew v1_376 = 2481 := ⟨rfl, rfl⟩

/-- Isaiah 40:12 (Pym 64, 4905). -/
def v1_377 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Mem, .Dalet, .Dalet],
    [.Bet, .Shin, .Ayin, .Lamed, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Zayin, .Resh, .Tav],
    [.Tav, .Kaf, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Shin, .Lamed, .Shin],
    [.Ayin, .Pe, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Qof, .Lamed],
    [.Bet, .Pe, .Lamed, .Samekh],
    [.He, .Resh, .Yod, .MemFinal],
    [.Vav, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Bet, .Mem, .Alef, .Zayin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 64 ∧ verseTotal .Hebrew v1_377 = 4905 := ⟨rfl, rfl⟩

/-- Isaiah 40:13 (Pym 29, 2200). -/
def v1_378 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Tav, .Kaf, .NunFinal],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Ayin, .Tsadi, .Tav, .Vav],
    [.Yod, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Vav]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 29 ∧ verseTotal .Hebrew v1_378 = 2200 := ⟨rfl, rfl⟩

/-- Isaiah 40:14 (Pym 57, 3322). -/
def v1_379 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Nun, .Vav, .Ayin, .TsadiFinal],
    [.Vav, .Yod, .Bet, .Yod, .Nun, .He, .Vav],
    [.Vav, .Yod, .Lamed, .Mem, .Dalet, .He, .Vav],
    [.Bet, .Alef, .Resh, .Het],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Yod, .Lamed, .Mem, .Dalet, .He, .Vav],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Tav, .Bet, .Vav, .Nun, .Vav, .Tav],
    [.Yod, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Vav]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 57 ∧ verseTotal .Hebrew v1_379 = 3322 := ⟨rfl, rfl⟩

/-- Isaiah 40:15 (Pym 42, 1701). -/
def v1_380 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Mem, .Resh],
    [.Mem, .Dalet, .Lamed, .Yod],
    [.Vav, .Kaf, .Shin, .Het, .Qof],
    [.Mem, .Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Bet, .Vav],
    [.He, .NunFinal],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Kaf, .Dalet, .Qof],
    [.Yod, .Tet, .Vav, .Lamed]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 42 ∧ verseTotal .Hebrew v1_380 = 1701 := ⟨rfl, rfl⟩

/-- Isaiah 40:16 (Pym 28, 1107). -/
def v1_381 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Alef, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Bet, .Ayin, .Resh],
    [.Vav, .Het, .Yod, .Tav, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Ayin, .Vav, .Lamed, .He]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 28 ∧ verseTotal .Hebrew v1_381 = 1107 := ⟨rfl, rfl⟩

/-- Isaiah 40:17 (Pym 30, 1258). -/
def v1_382 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Alef, .Yod, .NunFinal],
    [.Nun, .Gimel, .Dalet, .Vav],
    [.Mem, .Alef, .Pe, .Samekh],
    [.Vav, .Tav, .He, .Vav],
    [.Nun, .Het, .Shin, .Bet, .Vav],
    [.Lamed, .Vav]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 30 ∧ verseTotal .Hebrew v1_382 = 1258 := ⟨rfl, rfl⟩

/-- Isaiah 40:18 (Pym 27, 1861). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Mem, .Yod],
    [.Tav, .Dalet, .Mem, .Yod, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Vav, .Mem, .He],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Tav, .Ayin, .Resh, .Kaf, .Vav],
    [.Lamed, .Vav]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 27 ∧ verseTotal .Hebrew v1_383 = 1861 := ⟨rfl, rfl⟩

/-- Isaiah 40:19 (Pym 37, 3289). -/
def v1_384 : VerseOf .Hebrew := [
    [.He, .Pe, .Samekh, .Lamed],
    [.Nun, .Samekh, .KafFinal],
    [.Het, .Resh, .Shin],
    [.Vav, .Tsadi, .Resh, .PeFinal],
    [.Bet, .Zayin, .He, .Bet],
    [.Yod, .Resh, .Qof, .Ayin, .Nun, .Vav],
    [.Vav, .Resh, .Tav, .Qof, .Vav, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Tsadi, .Vav, .Resh, .PeFinal]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 37 ∧ verseTotal .Hebrew v1_384 = 3289 := ⟨rfl, rfl⟩

/-- Isaiah 40:20 (Pym 48, 2954). -/
def v1_385 : VerseOf .Hebrew := [
    [.He, .Mem, .Samekh, .Kaf, .NunFinal],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Ayin, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Qof, .Bet],
    [.Yod, .Bet, .Het, .Resh],
    [.Het, .Resh, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Yod, .Bet, .Qof, .Shin],
    [.Lamed, .Vav],
    [.Lamed, .He, .Kaf, .Yod, .NunFinal],
    [.Pe, .Samekh, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tet]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 48 ∧ verseTotal .Hebrew v1_385 = 2954 := ⟨rfl, rfl⟩

/-- Isaiah 40:21 (Pym 51, 3426). -/
def v1_386 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Gimel, .Dalet],
    [.Mem, .Resh, .Alef, .Shin],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Bet, .Yod, .Nun, .Tav, .MemFinal],
    [.Mem, .Vav, .Samekh, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 51 ∧ verseTotal .Hebrew v1_386 = 3426 := ⟨rfl, rfl⟩

/-- Isaiah 40:22 (Pym 51, 3027). -/
def v1_387 : VerseOf .Hebrew := [
    [.He, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Het, .Vav, .Gimel],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod, .He],
    [.Kaf, .Het, .Gimel, .Bet, .Yod, .MemFinal],
    [.He, .Nun, .Vav, .Tet, .He],
    [.Kaf, .Dalet, .Qof],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav, .Het, .MemFinal],
    [.Kaf, .Alef, .He, .Lamed],
    [.Lamed, .Shin, .Bet, .Tav]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 51 ∧ verseTotal .Hebrew v1_387 = 3027 := ⟨rfl, rfl⟩

/-- Isaiah 40:23 (Pym 29, 2411). -/
def v1_388 : VerseOf .Hebrew := [
    [.He, .Nun, .Vav, .Tav, .NunFinal],
    [.Resh, .Vav, .Zayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .NunFinal],
    [.Shin, .Pe, .Tet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Tav, .He, .Vav],
    [.Ayin, .Shin, .He]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 29 ∧ verseTotal .Hebrew v1_388 = 2411 := ⟨rfl, rfl⟩

/-- Isaiah 40:24 (Pym 57, 4322). -/
def v1_389 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Bet, .Lamed],
    [.Nun, .Tet, .Ayin, .Vav],
    [.Alef, .PeFinal],
    [.Bet, .Lamed],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Alef, .PeFinal],
    [.Bet, .Lamed],
    [.Shin, .Resh, .Shin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Zayin, .Ayin, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Shin, .PeFinal],
    [.Bet, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Vav, .Samekh, .Ayin, .Resh, .He],
    [.Kaf, .Qof, .Shin],
    [.Tav, .Shin, .Alef, .MemFinal]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 57 ∧ verseTotal .Hebrew v1_389 = 4322 := ⟨rfl, rfl⟩

/-- Isaiah 40:25 (Pym 25, 1586). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Mem, .Yod],
    [.Tav, .Dalet, .Mem, .Yod, .Vav, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Vav, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Qof, .Dalet, .Vav, .Shin]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 25 ∧ verseTotal .Hebrew v1_390 = 1586 := ⟨rfl, rfl⟩

/-- Isaiah 40:26 (Pym 75, 3925). -/
def v1_391 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Resh, .Alef, .Vav],
    [.Mem, .Yod],
    [.Bet, .Resh, .Alef],
    [.Alef, .Lamed, .He],
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Tsadi, .Bet, .Alef, .MemFinal],
    [.Lamed, .Kaf, .Lamed, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef],
    [.Mem, .Resh, .Bet],
    [.Alef, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Yod, .TsadiFinal],
    [.Kaf, .Het],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Dalet, .Resh]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 75 ∧ verseTotal .Hebrew v1_391 = 3925 := ⟨rfl, rfl⟩

/-- Isaiah 40:27 (Pym 51, 3885). -/
def v1_392 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Samekh, .Tav, .Resh, .He],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Alef, .Lamed, .He, .Yod],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Yod, .Ayin, .Bet, .Vav, .Resh]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 51 ∧ verseTotal .Hebrew v1_392 = 3885 := ⟨rfl, rfl⟩

/-- Isaiah 40:28 (Pym 66, 4321). -/
def v1_393 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Vav, .Resh, .Alef],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Ayin, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Yod, .Gimel, .Ayin],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Qof, .Resh],
    [.Lamed, .Tav, .Bet, .Vav, .Nun, .Tav, .Vav]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 66 ∧ verseTotal .Hebrew v1_393 = 4321 := ⟨rfl, rfl⟩

/-- Isaiah 40:29 (Pym 27, 1344). -/
def v1_394 : VerseOf .Hebrew := [
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod, .Ayin, .PeFinal],
    [.Kaf, .Het],
    [.Vav, .Lamed, .Alef, .Yod, .NunFinal],
    [.Alef, .Vav, .Nun, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Mem, .He],
    [.Yod, .Resh, .Bet, .He]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 27 ∧ verseTotal .Hebrew v1_394 = 1344 := ⟨rfl, rfl⟩

/-- Isaiah 40:30 (Pym 31, 1631). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Pe, .Vav],
    [.Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Ayin, .Vav],
    [.Vav, .Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Shin, .Vav, .Lamed],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 31 ∧ verseTotal .Hebrew v1_395 = 1631 := ⟨rfl, rfl⟩

/-- Isaiah 40:31 (Pym 54, 1986). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Vav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Lamed, .Yod, .Pe, .Vav],
    [.Kaf, .Het],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Bet, .Resh],
    [.Kaf, .Nun, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Vav, .Tsadi, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Yod, .Gimel, .Ayin, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Yod, .Ayin, .Pe, .Vav]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 54 ∧ verseTotal .Hebrew v1_396 = 1986 := ⟨rfl, rfl⟩

/-- Isaiah 41:1 (Pym 52, 2323). -/
def v1_397 : VerseOf .Hebrew := [
    [.He, .Het, .Resh, .Yod, .Shin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Yod, .Het, .Lamed, .Yod, .Pe, .Vav],
    [.Kaf, .Het],
    [.Yod, .Gimel, .Shin, .Vav],
    [.Alef, .Zayin],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Nun, .Qof, .Resh, .Bet, .He]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 52 ∧ verseTotal .Hebrew v1_397 = 2323 := ⟨rfl, rfl⟩

/-- Isaiah 41:2 (Pym 67, 4876). -/
def v1_398 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Tsadi, .Dalet, .Qof],
    [.Yod, .Qof, .Resh, .Alef, .He, .Vav],
    [.Lamed, .Resh, .Gimel, .Lamed, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet],
    [.Yod, .Tav, .NunFinal],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.Het, .Resh, .Bet, .Vav],
    [.Kaf, .Qof, .Shin],
    [.Nun, .Dalet, .PeFinal],
    [.Qof, .Shin, .Tav, .Vav]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 67 ∧ verseTotal .Hebrew v1_398 = 4876 := ⟨rfl, rfl⟩

/-- Isaiah 41:3 (Pym 29, 1508). -/
def v1_399 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Dalet, .Pe, .MemFinal],
    [.Yod, .Ayin, .Bet, .Vav, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Resh, .Het],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 29 ∧ verseTotal .Hebrew v1_399 = 1508 := ⟨rfl, rfl⟩
