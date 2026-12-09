/-!
# The Tapestry — Tanakh 12-Isa, part 3 of 4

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


/-- Isaiah 41:4 (Pym 48, 3501). -/
def v2_0 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Pe, .Ayin, .Lamed],
    [.Vav, .Ayin, .Shin, .He],
    [.Qof, .Resh, .Alef],
    [.He, .Dalet, .Resh, .Vav, .Tav],
    [.Mem, .Resh, .Alef, .Shin],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Alef]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 48 ∧ verseTotal .Hebrew v2_0 = 3501 := ⟨rfl, rfl⟩

/-- Isaiah 41:5 (Pym 37, 2412). -/
def v2_1 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Het, .Resh, .Dalet, .Vav],
    [.Qof, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Alef, .Tav, .Yod, .Vav, .NunFinal]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 37 ∧ verseTotal .Hebrew v2_1 = 2412 := ⟨rfl, rfl⟩

/-- Isaiah 41:6 (Pym 27, 1713). -/
def v2_2 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Yod, .Ayin, .Zayin, .Resh, .Vav],
    [.Vav, .Lamed, .Alef, .Het, .Yod, .Vav],
    [.Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .Qof]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 27 ∧ verseTotal .Hebrew v2_2 = 1713 := ⟨rfl, rfl⟩

/-- Isaiah 41:7 (Pym 64, 3705). -/
def v2_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Het, .Resh, .Shin],
    [.Alef, .Tav],
    [.Tsadi, .Resh, .PeFinal],
    [.Mem, .Het, .Lamed, .Yod, .Qof],
    [.Pe, .Tet, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Vav, .Lamed, .MemFinal],
    [.Pe, .Ayin, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Dalet, .Bet, .Qof],
    [.Tet, .Vav, .Bet],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .He, .Vav],
    [.Bet, .Mem, .Samekh, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tet]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 64 ∧ verseTotal .Hebrew v2_3 = 3705 := ⟨rfl, rfl⟩

/-- Isaiah 41:8 (Pym 38, 2905). -/
def v2_4 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod, .KafFinal],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .He, .Bet, .Yod]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 38 ∧ verseTotal .Hebrew v2_4 = 2905 := ⟨rfl, rfl⟩

/-- Isaiah 41:9 (Pym 61, 4903). -/
def v2_5 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Zayin, .Qof, .Tav, .Yod, .KafFinal],
    [.Mem, .Qof, .Tsadi, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Alef, .Tsadi, .Yod, .Lamed, .Yod, .He],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Tav, .He],
    [.Bet, .Het, .Resh, .Tav, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Alef, .Samekh, .Tav, .Yod, .KafFinal]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 61 ∧ verseTotal .Hebrew v2_5 = 4903 := ⟨rfl, rfl⟩

/-- Isaiah 41:10 (Pym 61, 4857). -/
def v2_6 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Tav, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Mem, .Tsadi, .Tav, .Yod, .KafFinal],
    [.Alef, .PeFinal],
    [.Ayin, .Zayin, .Resh, .Tav, .Yod, .KafFinal],
    [.Alef, .PeFinal],
    [.Tav, .Mem, .Kaf, .Tav, .Yod, .KafFinal],
    [.Bet, .Yod, .Mem, .Yod, .NunFinal],
    [.Tsadi, .Dalet, .Qof, .Yod]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 61 ∧ verseTotal .Hebrew v2_6 = 4857 := ⟨rfl, rfl⟩

/-- Isaiah 41:11 (Pym 44, 1604). -/
def v2_7 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Yod, .Kaf, .Lamed, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Het, .Resh, .Yod, .MemFinal],
    [.Bet, .KafFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Alef, .Yod, .NunFinal],
    [.Vav, .Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Resh, .Yod, .Bet, .KafFinal]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 44 ∧ verseTotal .Hebrew v2_7 = 1604 := ⟨rfl, rfl⟩

/-- Isaiah 41:12 (Pym 44, 3539). -/
def v2_8 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Qof, .Shin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Tsadi, .Tav, .KafFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Alef, .Yod, .NunFinal],
    [.Vav, .Kaf, .Alef, .Pe, .Samekh],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .KafFinal]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 44 ∧ verseTotal .Hebrew v2_8 = 3539 := ⟨rfl, rfl⟩

/-- Isaiah 41:13 (Pym 45, 2184). -/
def v2_9 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Het, .Zayin, .Yod, .Qof],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.He, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Zayin, .Resh, .Tav, .Yod, .KafFinal]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 45 ∧ verseTotal .Hebrew v2_9 = 2184 := ⟨rfl, rfl⟩

/-- Isaiah 41:14 (Pym 54, 4627). -/
def v2_10 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Tav, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Zayin, .Resh, .Tav, .Yod, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Gimel, .Alef, .Lamed, .KafFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 54 ∧ verseTotal .Hebrew v2_10 = 4627 := ⟨rfl, rfl⟩

/-- Isaiah 41:15 (Pym 54, 5275). -/
def v2_11 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Shin, .Mem, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Vav, .Resh, .Gimel],
    [.Het, .Resh, .Vav, .TsadiFinal],
    [.Het, .Dalet, .Shin],
    [.Bet, .Ayin, .Lamed],
    [.Pe, .Yod, .Pe, .Yod, .Vav, .Tav],
    [.Tav, .Dalet, .Vav, .Shin],
    [.He, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Dalet, .Qof],
    [.Vav, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Kaf, .Mem, .TsadiFinal],
    [.Tav, .Shin, .Yod, .MemFinal]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 54 ∧ verseTotal .Hebrew v2_11 = 5275 := ⟨rfl, rfl⟩

/-- Isaiah 41:16 (Pym 53, 5677). -/
def v2_12 : VerseOf .Hebrew := [
    [.Tav, .Zayin, .Resh, .MemFinal],
    [.Vav, .Resh, .Vav, .Het],
    [.Tav, .Shin, .Alef, .MemFinal],
    [.Vav, .Samekh, .Ayin, .Resh, .He],
    [.Tav, .Pe, .Yod, .TsadiFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Gimel, .Yod, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Tav, .He, .Lamed, .Lamed]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 53 ∧ verseTotal .Hebrew v2_12 = 5677 := ⟨rfl, rfl⟩

/-- Isaiah 41:17 (Pym 68, 3264). -/
def v2_13 : VerseOf .Hebrew := [
    [.He, .Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Bet, .Tsadi, .Mem, .Alef],
    [.Nun, .Shin, .Tav, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Ayin, .Nun, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Zayin, .Bet, .MemFinal]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 68 ∧ verseTotal .Hebrew v2_13 = 3264 := ⟨rfl, rfl⟩

/-- Isaiah 41:18 (Pym 63, 4708). -/
def v2_14 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Tav, .Het],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Yod, .Yod, .MemFinal],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Qof, .Ayin, .Vav, .Tav],
    [.Mem, .Ayin, .Yod, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Gimel, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Yod, .He],
    [.Lamed, .Mem, .Vav, .Tsadi, .Alef, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 63 ∧ verseTotal .Hebrew v2_14 = 4708 := ⟨rfl, rfl⟩

/-- Isaiah 41:19 (Pym 51, 4540). -/
def v2_15 : VerseOf .Hebrew := [
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Resh, .Zayin],
    [.Shin, .Tet, .He],
    [.Vav, .He, .Dalet, .Samekh],
    [.Vav, .Ayin, .TsadiFinal],
    [.Shin, .Mem, .NunFinal],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Bet, .He],
    [.Bet, .Resh, .Vav, .Shin],
    [.Tav, .Dalet, .He, .Resh],
    [.Vav, .Tav, .Alef, .Shin, .Vav, .Resh],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 51 ∧ verseTotal .Hebrew v2_15 = 4540 := ⟨rfl, rfl⟩

/-- Isaiah 41:20 (Pym 59, 3703). -/
def v2_16 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Resh, .Alef, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Lamed, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Resh, .Alef, .He]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 59 ∧ verseTotal .Hebrew v2_16 = 3703 := ⟨rfl, rfl⟩

/-- Isaiah 41:21 (Pym 41, 2380). -/
def v2_17 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Vav],
    [.Resh, .Yod, .Bet, .Kaf, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Gimel, .Yod, .Shin, .Vav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 41 ∧ verseTotal .Hebrew v2_17 = 2380 := ⟨rfl, rfl⟩

/-- Isaiah 41:22 (Pym 77, 5421). -/
def v2_18 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Yod, .Shin, .Vav],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Resh, .Yod, .Nun, .He],
    [.He, .Resh, .Alef, .Shin, .Nun, .Vav, .Tav],
    [.Mem, .He],
    [.He, .Nun, .He],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Vav, .Nun, .Shin, .Yod, .Mem, .He],
    [.Lamed, .Bet, .Nun, .Vav],
    [.Vav, .Nun, .Dalet, .Ayin, .He],
    [.Alef, .Het, .Resh, .Yod, .Tav, .NunFinal],
    [.Alef, .Vav],
    [.He, .Bet, .Alef, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Nun, .Vav]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 77 ∧ verseTotal .Hebrew v2_18 = 5421 := ⟨rfl, rfl⟩

/-- Isaiah 41:23 (Pym 58, 4103). -/
def v2_19 : VerseOf .Hebrew := [
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.He, .Alef, .Tav, .Yod, .Vav, .Tav],
    [.Lamed, .Alef, .Het, .Vav, .Resh],
    [.Vav, .Nun, .Dalet, .Ayin, .He],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .PeFinal],
    [.Tav, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Vav, .Tav, .Resh, .Ayin, .Vav],
    [.Vav, .Nun, .Shin, .Tav, .Ayin, .He],
    [.Vav, .Nun, .Resh, .Alef],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 58 ∧ verseTotal .Hebrew v2_19 = 4103 := ⟨rfl, rfl⟩

/-- Isaiah 41:24 (Pym 31, 1799). -/
def v2_20 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Vav, .Pe, .Ayin, .Lamed, .Kaf, .MemFinal],
    [.Mem, .Alef, .Pe, .Ayin],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Yod, .Bet, .Het, .Resh],
    [.Bet, .Kaf, .MemFinal]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 31 ∧ verseTotal .Hebrew v2_20 = 1799 := ⟨rfl, rfl⟩

/-- Isaiah 41:25 (Pym 62, 4194). -/
def v2_21 : VerseOf .Hebrew := [
    [.He, .Ayin, .Yod, .Resh, .Vav, .Tav, .Yod],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Tav],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin],
    [.Yod, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .Mem, .Yod],
    [.Vav, .Yod, .Bet, .Alef],
    [.Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Kaf, .Mem, .Vav],
    [.Het, .Mem, .Resh],
    [.Vav, .Kaf, .Mem, .Vav],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.Yod, .Resh, .Mem, .Samekh],
    [.Tet, .Yod, .Tet]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 62 ∧ verseTotal .Hebrew v2_21 = 4194 := ⟨rfl, rfl⟩

/-- Isaiah 41:26 (Pym 64, 3169). -/
def v2_22 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.He, .Gimel, .Yod, .Dalet],
    [.Mem, .Resh, .Alef, .Shin],
    [.Vav, .Nun, .Dalet, .Ayin, .He],
    [.Vav, .Mem, .Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Nun, .Alef, .Mem, .Resh],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .PeFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Gimel, .Yod, .Dalet],
    [.Alef, .PeFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Mem, .Yod, .Ayin],
    [.Alef, .PeFinal],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Mem, .Resh, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 64 ∧ verseTotal .Hebrew v2_22 = 3169 := ⟨rfl, rfl⟩

/-- Isaiah 41:27 (Pym 31, 2513). -/
def v2_23 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Nun, .He],
    [.He, .Nun, .MemFinal],
    [.Vav, .Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Bet, .Shin, .Resh],
    [.Alef, .Tav, .NunFinal]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 31 ∧ verseTotal .Hebrew v2_23 = 2513 := ⟨rfl, rfl⟩

/-- Isaiah 41:28 (Pym 39, 1829). -/
def v2_24 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Mem, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Ayin, .TsadiFinal],
    [.Vav, .Alef, .Shin, .Alef, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 39 ∧ verseTotal .Hebrew v2_24 = 1829 := ⟨rfl, rfl⟩

/-- Isaiah 41:29 (Pym 30, 1624). -/
def v2_25 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Alef, .Vav, .NunFinal],
    [.Alef, .Pe, .Samekh],
    [.Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Vav, .Tav, .He, .Vav],
    [.Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 30 ∧ verseTotal .Hebrew v2_25 = 1624 := ⟨rfl, rfl⟩

/-- Isaiah 42:1 (Pym 51, 3810). -/
def v2_26 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Tav, .Mem, .KafFinal],
    [.Bet, .Vav],
    [.Bet, .Het, .Yod, .Resh, .Yod],
    [.Resh, .Tsadi, .Tav, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Resh, .Vav, .Het, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 51 ∧ verseTotal .Hebrew v2_26 = 3810 := ⟨rfl, rfl⟩

/-- Isaiah 42:2 (Pym 28, 1364). -/
def v2_27 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Ayin, .Qof],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Yod, .Ayin],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Qof, .Vav, .Lamed, .Vav]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 28 ∧ verseTotal .Hebrew v2_27 = 1364 := ⟨rfl, rfl⟩

/-- Isaiah 42:3 (Pym 42, 3046). -/
def v2_28 : VerseOf .Hebrew := [
    [.Qof, .Nun, .He],
    [.Resh, .Tsadi, .Vav, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Vav, .Resh],
    [.Vav, .Pe, .Shin, .Tav, .He],
    [.Kaf, .He, .He],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Bet, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Tav],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 42 ∧ verseTotal .Hebrew v2_28 = 3046 := ⟨rfl, rfl⟩

/-- Isaiah 42:4 (Pym 44, 2753). -/
def v2_29 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Kaf, .He, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Vav, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Lamed, .Tav, .Vav, .Resh, .Tav, .Vav],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Yod, .Yod, .Het, .Yod, .Lamed, .Vav]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 44 ∧ verseTotal .Hebrew v2_29 = 2753 := ⟨rfl, rfl⟩

/-- Isaiah 42:5 (Pym 68, 3439). -/
def v2_30 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Vav, .Resh, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Vav, .Tet, .Yod, .He, .MemFinal],
    [.Resh, .Qof, .Ayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tsadi, .Alef, .Tsadi, .Alef, .Yod, .He],
    [.Nun, .Tav, .NunFinal],
    [.Nun, .Shin, .Mem, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Resh, .Vav, .Het],
    [.Lamed, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .He]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 68 ∧ verseTotal .Hebrew v2_30 = 3439 := ⟨rfl, rfl⟩

/-- Isaiah 42:6 (Pym 51, 3014). -/
def v2_31 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Vav, .Alef, .Het, .Zayin, .Qof],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Alef, .Tsadi, .Resh, .KafFinal],
    [.Vav, .Alef, .Tav, .Nun, .KafFinal],
    [.Lamed, .Bet, .Resh, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 51 ∧ verseTotal .Hebrew v2_31 = 3014 := ⟨rfl, rfl⟩

/-- Isaiah 42:7 (Pym 43, 2989). -/
def v2_32 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Qof, .Het],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Ayin, .Vav, .Resh, .Vav, .Tav],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Mem, .Mem, .Samekh, .Gimel, .Resh],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Mem, .Bet, .Yod, .Tav],
    [.Kaf, .Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Yod],
    [.Het, .Shin, .KafFinal]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 43 ∧ verseTotal .Hebrew v2_32 = 2989 := ⟨rfl, rfl⟩

/-- Isaiah 42:8 (Pym 41, 2329). -/
def v2_33 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Shin, .Mem, .Yod],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Lamed, .Alef, .Het, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Vav, .Tav, .He, .Lamed, .Tav, .Yod],
    [.Lamed, .Pe, .Samekh, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 41 ∧ verseTotal .Hebrew v2_33 = 2329 := ⟨rfl, rfl⟩

/-- Isaiah 42:9 (Pym 45, 3599). -/
def v2_34 : VerseOf .Hebrew := [
    [.He, .Resh, .Alef, .Shin, .Nun, .Vav, .Tav],
    [.He, .Nun, .He],
    [.Bet, .Alef, .Vav],
    [.Vav, .Het, .Dalet, .Shin, .Vav, .Tav],
    [.Alef, .Nun, .Yod],
    [.Mem, .Gimel, .Yod, .Dalet],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Tav, .Tsadi, .Mem, .Het, .Nun, .He],
    [.Alef, .Shin, .Mem, .Yod, .Ayin],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 45 ∧ verseTotal .Hebrew v2_34 = 3599 := ⟨rfl, rfl⟩

/-- Isaiah 42:10 (Pym 52, 3568). -/
def v2_35 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Yod, .Resh],
    [.Het, .Dalet, .Shin],
    [.Tav, .He, .Lamed, .Tav, .Vav],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.He, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 52 ∧ verseTotal .Hebrew v2_35 = 3568 := ⟨rfl, rfl⟩

/-- Isaiah 42:11 (Pym 48, 3873). -/
def v2_36 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Alef, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Ayin, .Resh, .Yod, .Vav],
    [.Het, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Tav, .Shin, .Bet],
    [.Qof, .Dalet, .Resh],
    [.Yod, .Resh, .Nun, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Samekh, .Lamed, .Ayin],
    [.Mem, .Resh, .Alef, .Shin],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Vav, .Het, .Vav]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 48 ∧ verseTotal .Hebrew v2_36 = 3873 := ⟨rfl, rfl⟩

/-- Isaiah 42:12 (Pym 30, 1397). -/
def v2_37 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Tav, .He, .Lamed, .Tav, .Vav],
    [.Bet, .Alef, .Yod, .Yod, .MemFinal],
    [.Yod, .Gimel, .Yod, .Dalet, .Vav]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 30 ∧ verseTotal .Hebrew v2_37 = 1397 := ⟨rfl, rfl⟩

/-- Isaiah 42:13 (Pym 53, 3092). -/
def v2_38 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Gimel, .Bet, .Vav, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Yod, .Ayin, .Yod, .Resh],
    [.Qof, .Nun, .Alef, .He],
    [.Yod, .Resh, .Yod, .Ayin],
    [.Alef, .PeFinal],
    [.Yod, .Tsadi, .Resh, .Yod, .Het],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Yod, .Tav, .Gimel, .Bet, .Resh]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 53 ∧ verseTotal .Hebrew v2_38 = 3092 := ⟨rfl, rfl⟩

/-- Isaiah 42:14 (Pym 42, 3002). -/
def v2_39 : VerseOf .Hebrew := [
    [.He, .Het, .Shin, .Yod, .Tav, .Yod],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Shin],
    [.Alef, .Tav, .Alef, .Pe, .Qof],
    [.Kaf, .Yod, .Vav, .Lamed, .Dalet, .He],
    [.Alef, .Pe, .Ayin, .He],
    [.Alef, .Shin, .MemFinal],
    [.Vav, .Alef, .Shin, .Alef, .PeFinal],
    [.Yod, .Het, .Dalet]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 42 ∧ verseTotal .Hebrew v2_39 = 3002 := ⟨rfl, rfl⟩

/-- Isaiah 42:15 (Pym 53, 3677). -/
def v2_40 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Bet],
    [.He, .Resh, .Yod, .MemFinal],
    [.Vav, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Shin, .Bet, .MemFinal],
    [.Alef, .Vav, .Bet, .Yod, .Shin],
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Lamed, .Alef, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Gimel, .Mem, .Yod, .MemFinal],
    [.Alef, .Vav, .Bet, .Yod, .Shin]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 53 ∧ verseTotal .Hebrew v2_40 = 3677 := ⟨rfl, rfl⟩

/-- Isaiah 42:16 (Pym 95, 6422). -/
def v2_41 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Lamed, .Kaf, .Tav, .Yod],
    [.Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Bet, .Nun, .Tav, .Yod, .Bet, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Dalet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Mem, .Het, .Shin, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Vav, .Mem, .Ayin, .Qof, .Shin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Yod, .Shin, .Vav, .Resh],
    [.Alef, .Lamed, .He],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Tav, .Yod, .MemFinal]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 95 ∧ verseTotal .Hebrew v2_41 = 6422 := ⟨rfl, rfl⟩

/-- Isaiah 42:17 (Pym 45, 2594). -/
def v2_42 : VerseOf .Hebrew := [
    [.Nun, .Samekh, .Gimel, .Vav],
    [.Alef, .Het, .Vav, .Resh],
    [.Yod, .Bet, .Shin, .Vav],
    [.Bet, .Shin, .Tav],
    [.He, .Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Bet, .Pe, .Samekh, .Lamed],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Samekh, .Kaf, .He],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 45 ∧ verseTotal .Hebrew v2_42 = 2594 := ⟨rfl, rfl⟩

/-- Isaiah 42:18 (Pym 27, 1985). -/
def v2_43 : VerseOf .Hebrew := [
    [.He, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .He, .Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .Tet, .Vav],
    [.Lamed, .Resh, .Alef, .Vav, .Tav]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 27 ∧ verseTotal .Hebrew v2_43 = 1985 := ⟨rfl, rfl⟩

/-- Isaiah 42:19 (Pym 49, 2617). -/
def v2_44 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Ayin, .Vav, .Resh],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Het, .Resh, .Shin],
    [.Kaf, .Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Alef, .Shin, .Lamed, .Het],
    [.Mem, .Yod],
    [.Ayin, .Vav, .Resh],
    [.Kaf, .Mem, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Vav, .Resh],
    [.Kaf, .Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 49 ∧ verseTotal .Hebrew v2_44 = 2617 := ⟨rfl, rfl⟩

/-- Isaiah 42:20 (Pym 31, 2955). -/
def v2_45 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Resh],
    [.Pe, .Qof, .Vav, .Het],
    [.Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 31 ∧ verseTotal .Hebrew v2_45 = 2955 := ⟨rfl, rfl⟩

/-- Isaiah 42:21 (Pym 30, 1493). -/
def v2_46 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Het, .Pe, .TsadiFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tsadi, .Dalet, .Qof, .Vav],
    [.Yod, .Gimel, .Dalet, .Yod, .Lamed],
    [.Tav, .Vav, .Resh, .He],
    [.Vav, .Yod, .Alef, .Dalet, .Yod, .Resh]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 30 ∧ verseTotal .Hebrew v2_46 = 1493 := ⟨rfl, rfl⟩

/-- Isaiah 42:22 (Pym 70, 2841). -/
def v2_47 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .MemFinal],
    [.Bet, .Zayin, .Vav, .Zayin],
    [.Vav, .Shin, .Samekh, .Vav, .Yod],
    [.He, .Pe, .Het],
    [.Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Bet, .Bet, .Tav, .Yod],
    [.Kaf, .Lamed, .Alef, .Yod, .MemFinal],
    [.He, .Het, .Bet, .Alef, .Vav],
    [.He, .Yod, .Vav],
    [.Lamed, .Bet, .Zayin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed],
    [.Mem, .Shin, .Samekh, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.He, .Shin, .Bet]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 70 ∧ verseTotal .Hebrew v2_47 = 2841 := ⟨rfl, rfl⟩

/-- Isaiah 42:23 (Pym 27, 1681). -/
def v2_48 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Yod, .Alef, .Zayin, .Yod, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.Yod, .Qof, .Shin, .Bet],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Lamed, .Alef, .Het, .Vav, .Resh]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 27 ∧ verseTotal .Hebrew v2_48 = 1681 := ⟨rfl, rfl⟩

/-- Isaiah 42:24 (Pym 73, 3823). -/
def v2_49 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Mem, .Shin, .Vav, .Samekh, .He],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Zayin, .Zayin, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Vav],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Vav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Tav, .Vav, .Resh, .Tav, .Vav]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 73 ∧ verseTotal .Hebrew v2_49 = 3823 := ⟨rfl, rfl⟩

/-- Isaiah 42:25 (Pym 61, 2802). -/
def v2_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Mem, .He],
    [.Alef, .Pe, .Vav],
    [.Vav, .Ayin, .Zayin, .Vav, .Zayin],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Tav, .Lamed, .He, .Tet, .He, .Vav],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Tav, .Bet, .Ayin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 61 ∧ verseTotal .Hebrew v2_50 = 2802 := ⟨rfl, rfl⟩

/-- Isaiah 43:1 (Pym 59, 4700). -/
def v2_51 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Alef, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Tsadi, .Resh, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Gimel, .Alef, .Lamed, .Tav, .Yod, .KafFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Lamed, .Yod],
    [.Alef, .Tav, .He]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 59 ∧ verseTotal .Hebrew v2_51 = 4700 := ⟨rfl, rfl⟩

/-- Isaiah 43:2 (Pym 60, 4465). -/
def v2_52 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Vav, .Bet, .Nun, .He, .Resh, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Tet, .Pe, .Vav, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .KafFinal],
    [.Bet, .Mem, .Vav],
    [.Alef, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Vav, .He],
    [.Vav, .Lamed, .He, .Bet, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Ayin, .Resh],
    [.Bet, .KafFinal]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 60 ∧ verseTotal .Hebrew v2_52 = 4465 := ⟨rfl, rfl⟩

/-- Isaiah 43:3 (Pym 54, 4373). -/
def v2_53 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Vav, .Shin, .Yod, .Ayin, .KafFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Kaf, .Pe, .Resh, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Vav, .Shin],
    [.Vav, .Samekh, .Bet, .Alef],
    [.Tav, .Het, .Tav, .Yod, .KafFinal]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 54 ∧ verseTotal .Hebrew v2_53 = 4373 := ⟨rfl, rfl⟩

/-- Isaiah 43:4 (Pym 53, 5099). -/
def v2_54 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Tav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Nun, .Kaf, .Bet, .Dalet, .Tav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .He, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 53 ∧ verseTotal .Hebrew v2_54 = 5099 := ⟨rfl, rfl⟩

/-- Isaiah 43:5 (Pym 38, 2331). -/
def v2_55 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Alef, .Bet, .Yod, .Alef],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Mem, .Mem, .Ayin, .Resh, .Bet],
    [.Alef, .Qof, .Bet, .Tsadi, .KafFinal]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 38 ∧ verseTotal .Hebrew v2_55 = 2331 := ⟨rfl, rfl⟩

/-- Isaiah 43:6 (Pym 51, 3434). -/
def v2_56 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Lamed, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Tav, .Nun, .Yod],
    [.Vav, .Lamed, .Tav, .Yod, .Mem, .NunFinal],
    [.Alef, .Lamed],
    [.Tav, .Kaf, .Lamed, .Alef, .Yod],
    [.He, .Bet, .Yod, .Alef, .Yod],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 51 ∧ verseTotal .Hebrew v2_56 = 3434 := ⟨rfl, rfl⟩

/-- Isaiah 43:7 (Pym 38, 3048). -/
def v2_57 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Nun, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .Mem, .Yod],
    [.Vav, .Lamed, .Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Bet, .Resh, .Alef, .Tav, .Yod, .Vav],
    [.Yod, .Tsadi, .Resh, .Tav, .Yod, .Vav],
    [.Alef, .PeFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod, .Vav]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 38 ∧ verseTotal .Hebrew v2_57 = 3048 := ⟨rfl, rfl⟩

/-- Isaiah 43:8 (Pym 33, 1748). -/
def v2_58 : VerseOf .Hebrew := [
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Ayin, .MemFinal],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin],
    [.Vav, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 33 ∧ verseTotal .Hebrew v2_58 = 1748 := ⟨rfl, rfl⟩

/-- Isaiah 43:9 (Pym 83, 4602). -/
def v2_59 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Qof, .Bet, .Tsadi, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Bet, .He, .MemFinal],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Resh, .Alef, .Shin, .Nun, .Vav, .Tav],
    [.Yod, .Shin, .Mem, .Yod, .Ayin, .Nun, .Vav],
    [.Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Dalet, .Qof, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Mem, .Tav]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 83 ∧ verseTotal .Hebrew v2_59 = 4602 := ⟨rfl, rfl⟩

/-- Isaiah 43:10 (Pym 80, 4519). -/
def v2_60 : VerseOf .Hebrew := [
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Tav, .Bet, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Tsadi, .Resh],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 80 ∧ verseTotal .Hebrew v2_60 = 4519 := ⟨rfl, rfl⟩

/-- Isaiah 43:11 (Pym 27, 837). -/
def v2_61 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Mem, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 27 ∧ verseTotal .Hebrew v2_61 = 837 := ⟨rfl, rfl⟩

/-- Isaiah 43:12 (Pym 52, 3213). -/
def v2_62 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Gimel, .Dalet, .Tav, .Yod],
    [.Vav, .He, .Vav, .Shin, .Ayin, .Tav, .Yod],
    [.Vav, .He, .Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .Kaf, .MemFinal],
    [.Zayin, .Resh],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Lamed]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 52 ∧ verseTotal .Hebrew v2_62 = 3213 := ⟨rfl, rfl⟩

/-- Isaiah 43:13 (Pym 37, 1127). -/
def v2_63 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Mem, .Tsadi, .Yod, .Lamed],
    [.Alef, .Pe, .Ayin, .Lamed],
    [.Vav, .Mem, .Yod],
    [.Yod, .Shin, .Yod, .Bet, .Nun, .He]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 37 ∧ verseTotal .Hebrew v2_63 = 1127 := ⟨rfl, rfl⟩

/-- Isaiah 43:14 (Pym 70, 4904). -/
def v2_64 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Alef, .Lamed, .Kaf, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Ayin, .Nun, .Kaf, .MemFinal],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Bet, .Bet, .Lamed, .He],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav, .Yod],
    [.Bet, .Resh, .Yod, .Het, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .Nun, .Yod, .Vav, .Tav],
    [.Resh, .Nun, .Tav, .MemFinal]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 70 ∧ verseTotal .Hebrew v2_64 = 4904 := ⟨rfl, rfl⟩

/-- Isaiah 43:15 (Pym 27, 1457). -/
def v2_65 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Vav, .Shin, .Kaf, .MemFinal],
    [.Bet, .Vav, .Resh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Kaf, .Kaf, .MemFinal]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 27 ∧ verseTotal .Hebrew v2_65 = 1457 := ⟨rfl, rfl⟩

/-- Isaiah 43:16 (Pym 34, 1771). -/
def v2_66 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Vav, .Tav, .NunFinal],
    [.Bet, .Yod, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Vav, .Bet, .Mem, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Nun, .Tav, .Yod, .Bet, .He]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 34 ∧ verseTotal .Hebrew v2_66 = 1771 := ⟨rfl, rfl⟩

/-- Isaiah 43:17 (Pym 49, 2143). -/
def v2_67 : VerseOf .Hebrew := [
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Het, .Yod, .Lamed],
    [.Vav, .Ayin, .Zayin, .Vav, .Zayin],
    [.Yod, .Het, .Dalet, .Vav],
    [.Yod, .Shin, .Kaf, .Bet, .Vav],
    [.Bet, .Lamed],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Dalet, .Ayin, .Kaf, .Vav],
    [.Kaf, .Pe, .Shin, .Tav, .He],
    [.Kaf, .Bet, .Vav]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 49 ∧ verseTotal .Hebrew v2_67 = 2143 := ⟨rfl, rfl⟩

/-- Isaiah 43:18 (Pym 29, 3176). -/
def v2_68 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Zayin, .Kaf, .Resh, .Vav],
    [.Resh, .Alef, .Shin, .Nun, .Vav, .Tav],
    [.Vav, .Qof, .Dalet, .Mem, .Nun, .Yod, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Bet, .Nun, .Nun, .Vav]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 29 ∧ verseTotal .Hebrew v2_68 = 3176 := ⟨rfl, rfl⟩

/-- Isaiah 43:19 (Pym 52, 4320). -/
def v2_69 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Ayin, .Tav, .He],
    [.Tav, .Tsadi, .Mem, .Het],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Dalet, .Ayin, .Vav, .He],
    [.Alef, .PeFinal],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Yod, .Shin, .Mem, .Vav, .NunFinal],
    [.Nun, .He, .Resh, .Vav, .Tav]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 52 ∧ verseTotal .Hebrew v2_69 = 4320 := ⟨rfl, rfl⟩

/-- Isaiah 43:20 (Pym 65, 5809). -/
def v2_70 : VerseOf .Hebrew := [
    [.Tav, .Kaf, .Bet, .Dalet, .Nun, .Yod],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Tav, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Yod, .Ayin, .Nun, .He],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Shin, .Yod, .Mem, .NunFinal],
    [.Lamed, .He, .Shin, .Qof, .Vav, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Het, .Yod, .Resh, .Yod]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 65 ∧ verseTotal .Hebrew v2_70 = 5809 := ⟨rfl, rfl⟩

/-- Isaiah 43:21 (Pym 21, 2074). -/
def v2_71 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Zayin, .Vav],
    [.Yod, .Tsadi, .Resh, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Tav, .He, .Lamed, .Tav, .Yod],
    [.Yod, .Samekh, .Pe, .Resh, .Vav]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 21 ∧ verseTotal .Hebrew v2_71 = 2074 := ⟨rfl, rfl⟩

/-- Isaiah 43:22 (Pym 27, 2397). -/
def v2_72 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tav, .Yod],
    [.Qof, .Resh, .Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Gimel, .Ayin, .Tav],
    [.Bet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 27 ∧ verseTotal .Hebrew v2_72 = 2397 := ⟨rfl, rfl⟩

/-- Isaiah 43:23 (Pym 60, 3187). -/
def v2_73 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Bet, .Yod, .Alef, .Tav],
    [.Lamed, .Yod],
    [.Shin, .He],
    [.Ayin, .Lamed, .Tav, .Yod, .KafFinal],
    [.Vav, .Zayin, .Bet, .Het, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Kaf, .Bet, .Dalet, .Tav, .Nun, .Yod],
    [.Lamed, .Alef],
    [.He, .Ayin, .Bet, .Dalet, .Tav, .Yod, .KafFinal],
    [.Bet, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Vav, .Gimel, .Ayin, .Tav, .Yod, .KafFinal],
    [.Bet, .Lamed, .Bet, .Vav, .Nun, .He]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 60 ∧ verseTotal .Hebrew v2_73 = 3187 := ⟨rfl, rfl⟩

/-- Isaiah 43:24 (Pym 64, 3873). -/
def v2_74 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Qof, .Nun, .Yod, .Tav],
    [.Lamed, .Yod],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Qof, .Nun, .He],
    [.Vav, .Het, .Lamed, .Bet],
    [.Zayin, .Bet, .Het, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.He, .Resh, .Vav, .Yod, .Tav, .Nun, .Yod],
    [.Alef, .KafFinal],
    [.He, .Ayin, .Bet, .Dalet, .Tav, .Nun, .Yod],
    [.Bet, .Het, .Tet, .Alef, .Vav, .Tav, .Yod, .KafFinal],
    [.He, .Vav, .Gimel, .Ayin, .Tav, .Nun, .Yod],
    [.Bet, .Ayin, .Vav, .Nun, .Tav, .Yod, .KafFinal]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 64 ∧ verseTotal .Hebrew v2_74 = 3873 := ⟨rfl, rfl⟩

/-- Isaiah 43:25 (Pym 37, 1620). -/
def v2_75 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Mem, .Het, .He],
    [.Pe, .Shin, .Ayin, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .Nun, .Yod],
    [.Vav, .Het, .Tet, .Alef, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Zayin, .Kaf, .Resh]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 37 ∧ verseTotal .Hebrew v2_75 = 1620 := ⟨rfl, rfl⟩

/-- Isaiah 43:26 (Pym 29, 2298). -/
def v2_76 : VerseOf .Hebrew := [
    [.He, .Zayin, .Kaf, .Yod, .Resh, .Nun, .Yod],
    [.Nun, .Shin, .Pe, .Tet, .He],
    [.Yod, .Het, .Dalet],
    [.Samekh, .Pe, .Resh],
    [.Alef, .Tav, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Tsadi, .Dalet, .Qof]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 29 ∧ verseTotal .Hebrew v2_76 = 2298 := ⟨rfl, rfl⟩

/-- Isaiah 43:27 (Pym 26, 1287). -/
def v2_77 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Het, .Tet, .Alef],
    [.Vav, .Mem, .Lamed, .Yod, .Tsadi, .Yod, .KafFinal],
    [.Pe, .Shin, .Ayin, .Vav],
    [.Bet, .Yod]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 26 ∧ verseTotal .Hebrew v2_77 = 1287 := ⟨rfl, rfl⟩

/-- Isaiah 43:28 (Pym 37, 2631). -/
def v2_78 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Lamed, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .Het, .Resh, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Gimel, .Dalet, .Vav, .Pe, .Yod, .MemFinal]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 37 ∧ verseTotal .Hebrew v2_78 = 2631 := ⟨rfl, rfl⟩

/-- Isaiah 44:1 (Pym 28, 2334). -/
def v2_79 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Bet, .Vav]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 28 ∧ verseTotal .Hebrew v2_79 = 2334 := ⟨rfl, rfl⟩

/-- Isaiah 44:2 (Pym 53, 3526). -/
def v2_80 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Resh, .KafFinal],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Yod, .Ayin, .Zayin, .Resh, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Shin, .Resh, .Vav, .NunFinal],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Bet, .Vav]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 53 ∧ verseTotal .Hebrew v2_80 = 3526 := ⟨rfl, rfl⟩

/-- Isaiah 44:3 (Pym 52, 2864). -/
def v2_81 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tsadi, .Qof],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Mem, .Alef],
    [.Vav, .Nun, .Zayin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Bet, .Shin, .He],
    [.Alef, .Tsadi, .Qof],
    [.Resh, .Vav, .Het, .Yod],
    [.Ayin, .Lamed],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Bet, .Resh, .Kaf, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Tsadi, .Alef, .Tsadi, .Alef, .Yod, .KafFinal]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 52 ∧ verseTotal .Hebrew v2_81 = 2864 := ⟨rfl, rfl⟩

/-- Isaiah 44:4 (Pym 28, 1106). -/
def v2_82 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Mem, .Het, .Vav],
    [.Bet, .Bet, .Yod, .NunFinal],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Kaf, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Bet, .Lamed, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 28 ∧ verseTotal .Hebrew v2_82 = 1106 := ⟨rfl, rfl⟩

/-- Isaiah 44:5 (Pym 56, 2733). -/
def v2_83 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Nun, .Yod],
    [.Vav, .Zayin, .He],
    [.Yod, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Zayin, .He],
    [.Yod, .Kaf, .Tav, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Shin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Kaf, .Nun, .He]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 56 ∧ verseTotal .Hebrew v2_83 = 2733 := ⟨rfl, rfl⟩

/-- Isaiah 44:6 (Pym 63, 2753). -/
def v2_84 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Gimel, .Alef, .Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Vav, .Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 63 ∧ verseTotal .Hebrew v2_84 = 2753 := ⟨rfl, rfl⟩

/-- Isaiah 44:7 (Pym 60, 3431). -/
def v2_85 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Yod, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .He],
    [.Lamed, .Yod],
    [.Mem, .Shin, .Vav, .Mem, .Yod],
    [.Ayin, .MemFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav, .Yod, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Tav, .Bet, .Alef, .Nun, .He],
    [.Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 60 ∧ verseTotal .Hebrew v2_85 = 3431 := ⟨rfl, rfl⟩

/-- Isaiah 44:8 (Pym 67, 4467). -/
def v2_86 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Pe, .Het, .Dalet, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Resh, .He, .Vav],
    [.He, .Lamed, .Alef],
    [.Mem, .Alef, .Zayin],
    [.He, .Shin, .Mem, .Ayin, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Gimel, .Dalet, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.He, .Yod, .Shin],
    [.Alef, .Lamed, .Vav, .He],
    [.Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Tsadi, .Vav, .Resh],
    [.Bet, .Lamed],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 67 ∧ verseTotal .Hebrew v2_86 = 4467 := ⟨rfl, rfl⟩

/-- Isaiah 44:9 (Pym 59, 2334). -/
def v2_87 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Resh, .Yod],
    [.Pe, .Samekh, .Lamed],
    [.Kaf, .Lamed, .MemFinal],
    [.Tav, .He, .Vav],
    [.Vav, .Het, .Mem, .Vav, .Dalet, .Yod, .He, .MemFinal],
    [.Bet, .Lamed],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed, .Vav],
    [.Vav, .Ayin, .Dalet, .Yod, .He, .MemFinal],
    [.He, .Mem, .He],
    [.Bet, .Lamed],
    [.Yod, .Resh, .Alef, .Vav],
    [.Vav, .Bet, .Lamed],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Bet, .Shin, .Vav]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 59 ∧ verseTotal .Hebrew v2_87 = 2334 := ⟨rfl, rfl⟩

/-- Isaiah 44:10 (Pym 24, 1280). -/
def v2_88 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tsadi, .Resh],
    [.Alef, .Lamed],
    [.Vav, .Pe, .Samekh, .Lamed],
    [.Nun, .Samekh, .KafFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Vav, .Ayin, .Yod, .Lamed]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 24 ∧ verseTotal .Hebrew v2_88 = 1280 := ⟨rfl, rfl⟩

/-- Isaiah 44:11 (Pym 52, 2624). -/
def v2_89 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Kaf, .Lamed],
    [.Het, .Bet, .Resh, .Yod, .Vav],
    [.Yod, .Bet, .Shin, .Vav],
    [.Vav, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Yod, .Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Yod, .Pe, .Het, .Dalet, .Vav],
    [.Yod, .Bet, .Shin, .Vav],
    [.Yod, .Het, .Dalet]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 52 ∧ verseTotal .Hebrew v2_89 = 2624 := ⟨rfl, rfl⟩

/-- Isaiah 44:12 (Pym 70, 4072). -/
def v2_90 : VerseOf .Hebrew := [
    [.Het, .Resh, .Shin],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Mem, .Ayin, .Tsadi, .Dalet],
    [.Vav, .Pe, .Ayin, .Lamed],
    [.Bet, .Pe, .Het, .MemFinal],
    [.Vav, .Bet, .Mem, .Qof, .Bet, .Vav, .Tav],
    [.Yod, .Tsadi, .Resh, .He, .Vav],
    [.Vav, .Yod, .Pe, .Ayin, .Lamed, .He, .Vav],
    [.Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Kaf, .Het, .Vav],
    [.Gimel, .MemFinal],
    [.Resh, .Ayin, .Bet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Het],
    [.Lamed, .Alef],
    [.Shin, .Tav, .He],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .Ayin, .PeFinal]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 70 ∧ verseTotal .Hebrew v2_90 = 4072 := ⟨rfl, rfl⟩

/-- Isaiah 44:13 (Pym 78, 7687). -/
def v2_91 : VerseOf .Hebrew := [
    [.Het, .Resh, .Shin],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Nun, .Tet, .He],
    [.Qof, .Vav],
    [.Yod, .Tav, .Alef, .Resh, .He, .Vav],
    [.Bet, .Shin, .Resh, .Dalet],
    [.Yod, .Ayin, .Shin, .He, .Vav],
    [.Bet, .Mem, .Qof, .Tsadi, .Ayin, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Het, .Vav, .Gimel, .He],
    [.Yod, .Tav, .Alef, .Resh, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .He, .Vav],
    [.Kaf, .Tav, .Bet, .Nun, .Yod, .Tav],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Yod, .Tav]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 78 ∧ verseTotal .Hebrew v2_91 = 7687 := ⟨rfl, rfl⟩

/-- Isaiah 44:14 (Pym 52, 3184). -/
def v2_92 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Resh, .Tav],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Tav, .Resh, .Zayin, .He],
    [.Vav, .Alef, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .TsadiFinal],
    [.Lamed, .Vav],
    [.Bet, .Ayin, .Tsadi, .Yod],
    [.Yod, .Ayin, .Resh],
    [.Nun, .Tet, .Ayin],
    [.Alef, .Resh, .NunFinal],
    [.Vav, .Gimel, .Shin, .MemFinal],
    [.Yod, .Gimel, .Dalet, .Lamed]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 52 ∧ verseTotal .Hebrew v2_92 = 3184 := ⟨rfl, rfl⟩

/-- Isaiah 44:15 (Pym 65, 3089). -/
def v2_93 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Bet, .Ayin, .Resh],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .He, .MemFinal],
    [.Vav, .Yod, .Het, .MemFinal],
    [.Alef, .PeFinal],
    [.Yod, .Shin, .Yod, .Qof],
    [.Vav, .Alef, .Pe, .He],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .PeFinal],
    [.Yod, .Pe, .Ayin, .Lamed],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Ayin, .Shin, .He, .Vav],
    [.Pe, .Samekh, .Lamed],
    [.Vav, .Yod, .Samekh, .Gimel, .Dalet],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 65 ∧ verseTotal .Hebrew v2_93 = 3089 := ⟨rfl, rfl⟩

/-- Isaiah 44:16 (Pym 63, 4175). -/
def v2_94 : VerseOf .Hebrew := [
    [.Het, .Tsadi, .Yod, .Vav],
    [.Shin, .Resh, .PeFinal],
    [.Bet, .Mem, .Vav],
    [.Alef, .Shin],
    [.Ayin, .Lamed],
    [.Het, .Tsadi, .Yod, .Vav],
    [.Bet, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Yod, .Tsadi, .Lamed, .He],
    [.Tsadi, .Lamed, .Yod],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Alef, .PeFinal],
    [.Yod, .Het, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Het],
    [.Het, .Mem, .Vav, .Tav, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Resh]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 63 ∧ verseTotal .Hebrew v2_94 = 4175 := ⟨rfl, rfl⟩

/-- Isaiah 44:17 (Pym 60, 3946). -/
def v2_95 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh, .Yod, .Tav, .Vav],
    [.Lamed, .Alef, .Lamed],
    [.Ayin, .Shin, .He],
    [.Lamed, .Pe, .Samekh, .Lamed, .Vav],
    [.Yod, .Samekh, .Gimel, .Vav, .Dalet],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav, .He]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 60 ∧ verseTotal .Hebrew v2_95 = 3946 := ⟨rfl, rfl⟩

/-- Isaiah 44:18 (Pym 39, 1992). -/
def v2_96 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Tet, .Het],
    [.Mem, .Resh, .Alef, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .He, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Bet, .Tav, .MemFinal]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 39 ∧ verseTotal .Hebrew v2_96 = 1992 := ⟨rfl, rfl⟩

/-- Isaiah 44:19 (Pym 99, 6484). -/
def v2_97 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Bet],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Tsadi, .Yod, .Vav],
    [.Shin, .Resh, .Pe, .Tav, .Yod],
    [.Bet, .Mem, .Vav],
    [.Alef, .Shin],
    [.Vav, .Alef, .PeFinal],
    [.Alef, .Pe, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Gimel, .Het, .Lamed, .Yod, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Tsadi, .Lamed, .He],
    [.Bet, .Shin, .Resh],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Tav, .Resh, .Vav],
    [.Lamed, .Tav, .Vav, .Ayin, .Bet, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Bet, .Vav, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Alef, .Samekh, .Gimel, .Vav, .Dalet]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 99 ∧ verseTotal .Hebrew v2_97 = 6484 := ⟨rfl, rfl⟩

/-- Isaiah 44:20 (Pym 49, 3120). -/
def v2_98 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .He],
    [.Alef, .Pe, .Resh],
    [.Lamed, .Bet],
    [.He, .Vav, .Tav, .Lamed],
    [.He, .Tet, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Shin, .Qof, .Resh],
    [.Bet, .Yod, .Mem, .Yod, .Nun, .Yod]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 49 ∧ verseTotal .Hebrew v2_98 = 3120 := ⟨rfl, rfl⟩

/-- Isaiah 44:21 (Pym 51, 4148). -/
def v2_99 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Lamed, .He],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Tsadi, .Resh, .Tav, .Yod, .KafFinal],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Shin, .Nun, .Yod]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 51 ∧ verseTotal .Hebrew v2_99 = 4148 := ⟨rfl, rfl⟩

/-- Isaiah 44:22 (Pym 40, 2538). -/
def v2_100 : VerseOf .Hebrew := [
    [.Mem, .Het, .Yod, .Tav, .Yod],
    [.Kaf, .Ayin, .Bet],
    [.Pe, .Shin, .Ayin, .Yod, .KafFinal],
    [.Vav, .Kaf, .Ayin, .Nun, .NunFinal],
    [.Het, .Tet, .Alef, .Vav, .Tav, .Yod, .KafFinal],
    [.Shin, .Vav, .Bet, .He],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Gimel, .Alef, .Lamed, .Tav, .Yod, .KafFinal]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 40 ∧ verseTotal .Hebrew v2_100 = 2538 := ⟨rfl, rfl⟩

/-- Isaiah 44:23 (Pym 76, 5593). -/
def v2_101 : VerseOf .Hebrew := [
    [.Resh, .Nun, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Tsadi, .Het, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Resh, .Nun, .He],
    [.Yod, .Ayin, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Tav, .Pe, .Alef, .Resh]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 76 ∧ verseTotal .Hebrew v2_101 = 5593 := ⟨rfl, rfl⟩

/-- Isaiah 44:24 (Pym 58, 2932). -/
def v2_102 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Alef, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Resh, .KafFinal],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Kaf, .Lamed],
    [.Nun, .Tet, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Resh, .Qof, .Ayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Yod],
    [.Alef, .Tav, .Yod]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 58 ∧ verseTotal .Hebrew v2_102 = 2932 := ⟨rfl, rfl⟩

/-- Isaiah 44:25 (Pym 44, 3085). -/
def v2_103 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Resh],
    [.Alef, .Tav, .Vav, .Tav],
    [.Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Qof, .Samekh, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Lamed, .Lamed],
    [.Mem, .Shin, .Yod, .Bet],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Vav, .Resh],
    [.Vav, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Yod, .Shin, .Kaf, .Lamed]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 44 ∧ verseTotal .Hebrew v2_103 = 3085 := ⟨rfl, rfl⟩

/-- Isaiah 44:26 (Pym 70, 4798). -/
def v2_104 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Ayin, .Tsadi, .Tav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .Vav],
    [.Yod, .Shin, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .Vav, .Shin, .Bet],
    [.Vav, .Lamed, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Tav, .Bet, .Nun, .Yod, .Nun, .He],
    [.Vav, .Het, .Resh, .Bet, .Vav, .Tav, .Yod, .He],
    [.Alef, .Qof, .Vav, .Mem, .MemFinal]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 70 ∧ verseTotal .Hebrew v2_104 = 4798 := ⟨rfl, rfl⟩

/-- Isaiah 44:27 (Pym 25, 1637). -/
def v2_105 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh],
    [.Lamed, .Tsadi, .Vav, .Lamed, .He],
    [.Het, .Resh, .Bet, .Yod],
    [.Vav, .Nun, .He, .Resh, .Tav, .Yod, .KafFinal],
    [.Alef, .Vav, .Bet, .Yod, .Shin]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 25 ∧ verseTotal .Hebrew v2_105 = 1637 := ⟨rfl, rfl⟩

/-- Isaiah 44:28 (Pym 48, 3597). -/
def v2_106 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav, .Resh, .Shin],
    [.Resh, .Ayin, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .Yod],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .Bet, .Nun, .He],
    [.Vav, .He, .Yod, .Kaf, .Lamed],
    [.Tav, .Vav, .Samekh, .Dalet]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 48 ∧ verseTotal .Hebrew v2_106 = 3597 := ⟨rfl, rfl⟩

/-- Isaiah 45:1 (Pym 88, 6109). -/
def v2_107 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Shin, .Yod, .Het, .Vav],
    [.Lamed, .Kaf, .Vav, .Resh, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Zayin, .Qof, .Tav, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Resh, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Pe, .Tav, .Het],
    [.Lamed, .Pe, .Tav, .Het],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Gimel, .Resh, .Vav]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 88 ∧ verseTotal .Hebrew v2_107 = 6109 := ⟨rfl, rfl⟩

/-- Isaiah 45:2 (Pym 50, 3345). -/
def v2_108 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed, .KafFinal],
    [.Vav, .He, .Dalet, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav, .Shin, .Resh],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Nun, .Het, .Vav, .Shin, .He],
    [.Alef, .Shin, .Bet, .Resh],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Alef, .Gimel, .Dalet, .Ayin]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 50 ∧ verseTotal .Hebrew v2_108 = 3345 := ⟨rfl, rfl⟩

/-- Isaiah 45:3 (Pym 62, 4894). -/
def v2_109 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Mem, .Tet, .Mem, .Nun, .Yod],
    [.Mem, .Samekh, .Tav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Qof, .Vav, .Resh, .Alef],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 62 ∧ verseTotal .Hebrew v2_109 = 4894 := ⟨rfl, rfl⟩

/-- Isaiah 45:4 (Pym 47, 2627). -/
def v2_110 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Het, .Yod, .Resh, .Yod],
    [.Vav, .Alef, .Qof, .Resh, .Alef],
    [.Lamed, .KafFinal],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Alef, .Kaf, .Nun, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Nun, .Yod]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 47 ∧ verseTotal .Hebrew v2_110 = 2627 := ⟨rfl, rfl⟩

/-- Isaiah 45:5 (Pym 41, 1644). -/
def v2_111 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Zayin, .Vav, .Lamed, .Tav, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Alef, .Zayin, .Resh, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Nun, .Yod]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 41 ∧ verseTotal .Hebrew v2_111 = 1644 := ⟨rfl, rfl⟩

/-- Isaiah 45:6 (Pym 47, 2099). -/
def v2_112 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin],
    [.Vav, .Mem, .Mem, .Ayin, .Resh, .Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .Pe, .Samekh],
    [.Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 47 ∧ verseTotal .Hebrew v2_112 = 2099 := ⟨rfl, rfl⟩

/-- Isaiah 45:7 (Pym 44, 2840). -/
def v2_113 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Tsadi, .Resh],
    [.Alef, .Vav, .Resh],
    [.Vav, .Bet, .Vav, .Resh, .Alef],
    [.Het, .Shin, .KafFinal],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Bet, .Vav, .Resh, .Alef],
    [.Resh, .Ayin],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 44 ∧ verseTotal .Hebrew v2_113 = 2840 := ⟨rfl, rfl⟩

/-- Isaiah 45:8 (Pym 68, 4994). -/
def v2_114 : VerseOf .Hebrew := [
    [.He, .Resh, .Ayin, .Yod, .Pe, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Yod, .Zayin, .Lamed, .Vav],
    [.Tsadi, .Dalet, .Qof],
    [.Tav, .Pe, .Tav, .Het],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Pe, .Resh, .Vav],
    [.Yod, .Shin, .Ayin],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Tav, .Tsadi, .Mem, .Yod, .Het],
    [.Yod, .Het, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Alef, .Tav, .Yod, .Vav]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 68 ∧ verseTotal .Hebrew v2_114 = 4994 := ⟨rfl, rfl⟩

/-- Isaiah 45:9 (Pym 57, 4434). -/
def v2_115 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Resh, .Bet],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Resh, .Vav],
    [.Het, .Resh, .Shin],
    [.Alef, .Tav],
    [.Het, .Resh, .Shin, .Yod],
    [.Alef, .Dalet, .Mem, .He],
    [.He, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Mem, .Resh],
    [.Lamed, .Yod, .Tsadi, .Resh, .Vav],
    [.Mem, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Vav, .Pe, .Ayin, .Lamed, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v2_115_pair : verseCount .Hebrew v2_115 = 57 ∧ verseTotal .Hebrew v2_115 = 4434 := ⟨rfl, rfl⟩

/-- Isaiah 45:10 (Pym 29, 1685). -/
def v2_116 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Bet],
    [.Mem, .He],
    [.Tav, .Vav, .Lamed, .Yod, .Dalet],
    [.Vav, .Lamed, .Alef, .Shin, .He],
    [.Mem, .He],
    [.Tav, .Het, .Yod, .Lamed, .Yod, .NunFinal]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 29 ∧ verseTotal .Hebrew v2_116 = 1685 := ⟨rfl, rfl⟩

/-- Isaiah 45:11 (Pym 54, 3802). -/
def v2_117 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tsadi, .Resh, .Vav],
    [.He, .Alef, .Tav, .Yod, .Vav, .Tav],
    [.Shin, .Alef, .Lamed, .Vav, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Tav, .Tsadi, .Vav, .Nun, .Yod]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 54 ∧ verseTotal .Hebrew v2_117 = 3802 := ⟨rfl, rfl⟩

/-- Isaiah 45:12 (Pym 50, 3186). -/
def v2_118 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Dalet, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Bet, .Resh, .Alef, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Nun, .Tet, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .MemFinal],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 50 ∧ verseTotal .Hebrew v2_118 = 3186 := ⟨rfl, rfl⟩

/-- Isaiah 45:13 (Pym 74, 4360). -/
def v2_119 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Ayin, .Yod, .Resh, .Tav, .He, .Vav],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Alef, .Yod, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.Ayin, .Yod, .Resh, .Yod],
    [.Vav, .Gimel, .Lamed, .Vav, .Tav, .Yod],
    [.Yod, .Shin, .Lamed, .Het],
    [.Lamed, .Alef],
    [.Bet, .Mem, .Het, .Yod, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Shin, .Het, .Dalet],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 74 ∧ verseTotal .Hebrew v2_119 = 4360 := ⟨rfl, rfl⟩

/-- Isaiah 45:14 (Pym 115, 5013). -/
def v2_120 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Gimel, .Yod, .Ayin],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Samekh, .Het, .Resh],
    [.Kaf, .Vav, .Shin],
    [.Vav, .Samekh, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Dalet, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Lamed, .KafFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Zayin, .Qof, .Yod, .MemFinal],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .KafFinal],
    [.Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Pe, .Samekh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 115 ∧ verseTotal .Hebrew v2_120 = 5013 := ⟨rfl, rfl⟩

/-- Isaiah 45:15 (Pym 27, 2621). -/
def v2_121 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .NunFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Mem, .Samekh, .Tav, .Tav, .Resh],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 27 ∧ verseTotal .Hebrew v2_121 = 2621 := ⟨rfl, rfl⟩

/-- Isaiah 45:16 (Pym 37, 1653). -/
def v2_122 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Shin, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Kaf, .Lamed, .Mem, .Vav],
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Kaf, .Lamed, .Mem, .He],
    [.Het, .Resh, .Shin, .Yod],
    [.Tsadi, .Yod, .Resh, .Yod, .MemFinal]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 37 ∧ verseTotal .Hebrew v2_122 = 1653 := ⟨rfl, rfl⟩

/-- Isaiah 45:17 (Pym 48, 3943). -/
def v2_123 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Vav, .Shin, .Ayin],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Vav, .Ayin, .Tav],
    [.Ayin, .Vav, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Lamed, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .Mem, .Yod],
    [.Ayin, .Dalet]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 48 ∧ verseTotal .Hebrew v2_123 = 3943 := ⟨rfl, rfl⟩

/-- Isaiah 45:18 (Pym 79, 4070). -/
def v2_124 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Vav, .Resh, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.He, .Vav, .Alef],
    [.Kaf, .Vav, .Nun, .Nun, .He],
    [.Lamed, .Alef],
    [.Tav, .He, .Vav],
    [.Bet, .Resh, .Alef, .He],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Yod, .Tsadi, .Resh, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 79 ∧ verseTotal .Hebrew v2_124 = 4070 := ⟨rfl, rfl⟩

/-- Isaiah 45:19 (Pym 69, 5310). -/
def v2_125 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Het, .Shin, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Zayin, .Resh, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Tav, .He, .Vav],
    [.Bet, .Qof, .Shin, .Vav, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Tsadi, .Dalet, .Qof],
    [.Mem, .Gimel, .Yod, .Dalet],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 69 ∧ verseTotal .Hebrew v2_125 = 5310 := ⟨rfl, rfl⟩

/-- Isaiah 45:20 (Pym 68, 3636). -/
def v2_126 : VerseOf .Hebrew := [
    [.He, .Qof, .Bet, .Tsadi, .Vav],
    [.Vav, .Bet, .Alef, .Vav],
    [.He, .Tav, .Nun, .Gimel, .Shin, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .TsadiFinal],
    [.Pe, .Samekh, .Lamed, .MemFinal],
    [.Vav, .Mem, .Tav, .Pe, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 68 ∧ verseTotal .Hebrew v2_126 = 3636 := ⟨rfl, rfl⟩

/-- Isaiah 45:21 (Pym 93, 3490). -/
def v2_127 : VerseOf .Hebrew := [
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Vav, .He, .Gimel, .Yod, .Shin, .Vav],
    [.Alef, .PeFinal],
    [.Yod, .Vav, .Ayin, .Tsadi, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Mem, .Yod],
    [.He, .Shin, .Mem, .Yod, .Ayin],
    [.Zayin, .Alef, .Tav],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Mem, .Alef, .Zayin],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .Vav, .Lamed, .Tav, .Yod]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 93 ∧ verseTotal .Hebrew v2_127 = 3490 := ⟨rfl, rfl⟩

/-- Isaiah 45:22 (Pym 35, 1331). -/
def v2_128 : VerseOf .Hebrew := [
    [.Pe, .Nun, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .He, .Vav, .Shin, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 35 ∧ verseTotal .Hebrew v2_128 = 1331 := ⟨rfl, rfl⟩

/-- Isaiah 45:23 (Pym 51, 4075). -/
def v2_129 : VerseOf .Hebrew := [
    [.Bet, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Pe, .Yod],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.Tav, .Kaf, .Resh, .Ayin],
    [.Kaf, .Lamed],
    [.Bet, .Resh, .KafFinal],
    [.Tav, .Shin, .Bet, .Ayin],
    [.Kaf, .Lamed],
    [.Lamed, .Shin, .Vav, .NunFinal]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 51 ∧ verseTotal .Hebrew v2_129 = 4075 := ⟨rfl, rfl⟩

/-- Isaiah 45:24 (Pym 43, 1817). -/
def v2_130 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Alef, .Mem, .Resh],
    [.Tsadi, .Dalet, .Qof, .Vav, .Tav],
    [.Vav, .Ayin, .Zayin],
    [.Ayin, .Dalet, .Yod, .Vav],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Het, .Resh, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 43 ∧ verseTotal .Hebrew v2_130 = 1817 := ⟨rfl, rfl⟩

/-- Isaiah 45:25 (Pym 27, 1593). -/
def v2_131 : VerseOf .Hebrew := [
    [.Bet, .Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Dalet, .Qof, .Vav],
    [.Vav, .Yod, .Tav, .He, .Lamed, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 27 ∧ verseTotal .Hebrew v2_131 = 1593 := ⟨rfl, rfl⟩

/-- Isaiah 46:1 (Pym 51, 3058). -/
def v2_132 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Ayin],
    [.Bet, .Lamed],
    [.Qof, .Resh, .Samekh],
    [.Nun, .Bet, .Vav],
    [.He, .Yod, .Vav],
    [.Ayin, .Tsadi, .Bet, .Yod, .He, .MemFinal],
    [.Lamed, .Het, .Yod, .He],
    [.Vav, .Lamed, .Bet, .He, .Mem, .He],
    [.Nun, .Shin, .Alef, .Tav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Mem, .Vav, .Samekh, .Vav, .Tav],
    [.Mem, .Shin, .Alef],
    [.Lamed, .Ayin, .Yod, .Pe, .He]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 51 ∧ verseTotal .Hebrew v2_132 = 3058 := ⟨rfl, rfl⟩

/-- Isaiah 46:2 (Pym 37, 2057). -/
def v2_133 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Samekh, .Vav],
    [.Kaf, .Resh, .Ayin, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Mem, .Lamed, .Tet],
    [.Mem, .Shin, .Alef],
    [.Vav, .Nun, .Pe, .Shin, .MemFinal],
    [.Bet, .Shin, .Bet, .Yod],
    [.He, .Lamed, .Kaf, .He]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 37 ∧ verseTotal .Hebrew v2_133 = 2057 := ⟨rfl, rfl⟩

/-- Isaiah 46:3 (Pym 54, 4111). -/
def v2_134 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Ayin, .Mem, .Samekh, .Yod, .MemFinal],
    [.Mem, .Nun, .Yod],
    [.Bet, .Tet, .NunFinal],
    [.He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Mem, .Nun, .Yod],
    [.Resh, .Het, .MemFinal]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 54 ∧ verseTotal .Hebrew v2_134 = 4111 := ⟨rfl, rfl⟩

/-- Isaiah 46:4 (Pym 55, 2332). -/
def v2_135 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Dalet],
    [.Zayin, .Qof, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Yod, .Bet, .He],
    [.Alef, .Nun, .Yod],
    [.Alef, .Samekh, .Bet, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Shin, .Alef],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Samekh, .Bet, .Lamed],
    [.Vav, .Alef, .Mem, .Lamed, .Tet]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 55 ∧ verseTotal .Hebrew v2_135 = 2332 := ⟨rfl, rfl⟩

/-- Isaiah 46:5 (Pym 28, 2265). -/
def v2_136 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Yod],
    [.Tav, .Dalet, .Mem, .Yod, .Vav, .Nun, .Yod],
    [.Vav, .Tav, .Shin, .Vav, .Vav],
    [.Vav, .Tav, .Mem, .Shin, .Lamed, .Vav, .Nun, .Yod],
    [.Vav, .Nun, .Dalet, .Mem, .He]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 28 ∧ verseTotal .Hebrew v2_136 = 2265 := ⟨rfl, rfl⟩

/-- Isaiah 46:6 (Pym 55, 3239). -/
def v2_137 : VerseOf .Hebrew := [
    [.He, .Zayin, .Lamed, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Mem, .Kaf, .Yod, .Samekh],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Qof, .Nun, .He],
    [.Yod, .Shin, .Qof, .Lamed, .Vav],
    [.Yod, .Shin, .Kaf, .Resh, .Vav],
    [.Tsadi, .Vav, .Resh, .PeFinal],
    [.Vav, .Yod, .Ayin, .Shin, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .Gimel, .Dalet, .Vav],
    [.Alef, .PeFinal],
    [.Yod, .Shin, .Tav, .Het, .Vav, .Vav]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 55 ∧ verseTotal .Hebrew v2_137 = 3239 := ⟨rfl, rfl⟩

/-- Isaiah 46:7 (Pym 76, 4496). -/
def v2_138 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Alef, .He, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Yod, .Samekh, .Bet, .Lamed, .He, .Vav],
    [.Vav, .Yod, .Nun, .Yod, .Het, .He, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Shin],
    [.Alef, .PeFinal],
    [.Yod, .Tsadi, .Ayin, .Qof],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He],
    [.Mem, .Tsadi, .Resh, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 76 ∧ verseTotal .Hebrew v2_138 = 4496 := ⟨rfl, rfl⟩

/-- Isaiah 46:8 (Pym 29, 2620). -/
def v2_139 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Vav, .He, .Tav, .Alef, .Shin, .Shin, .Vav],
    [.He, .Shin, .Yod, .Bet, .Vav],
    [.Pe, .Vav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 29 ∧ verseTotal .Hebrew v2_139 = 2620 := ⟨rfl, rfl⟩

/-- Isaiah 46:9 (Pym 44, 2024). -/
def v2_140 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Resh, .Alef, .Shin, .Nun, .Vav, .Tav],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Pe, .Samekh],
    [.Kaf, .Mem, .Vav, .Nun, .Yod]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 44 ∧ verseTotal .Hebrew v2_140 = 2024 := ⟨rfl, rfl⟩

/-- Isaiah 46:10 (Pym 51, 4752). -/
def v2_141 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Yod, .Dalet],
    [.Mem, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Vav, .Mem, .Qof, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Shin, .Vav],
    [.Alef, .Mem, .Resh],
    [.Ayin, .Tsadi, .Tav, .Yod],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .Yod],
    [.Alef, .Ayin, .Shin, .He]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 51 ∧ verseTotal .Hebrew v2_141 = 4752 := ⟨rfl, rfl⟩

/-- Isaiah 46:11 (Pym 53, 4305). -/
def v2_142 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Ayin, .Yod, .Tet],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Het, .Qof],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Tsadi, .Tav, .Vav],
    [.Alef, .PeFinal],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .PeFinal],
    [.Alef, .Bet, .Yod, .Alef, .Nun, .He],
    [.Yod, .Tsadi, .Resh, .Tav, .Yod],
    [.Alef, .PeFinal],
    [.Alef, .Ayin, .Shin, .Nun, .He]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 53 ∧ verseTotal .Hebrew v2_142 = 4305 := ⟨rfl, rfl⟩

/-- Isaiah 46:12 (Pym 26, 1320). -/
def v2_143 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Bet, .Yod, .Resh, .Yod],
    [.Lamed, .Bet],
    [.He, .Resh, .Het, .Vav, .Qof, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v2_143_pair : verseCount .Hebrew v2_143 = 26 ∧ verseTotal .Hebrew v2_143 = 1320 := ⟨rfl, rfl⟩

/-- Isaiah 46:13 (Pym 56, 7354). -/
def v2_144 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Tav, .Yod],
    [.Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Het, .Qof],
    [.Vav, .Tav, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Het, .Resh],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .Yod]
  ]
theorem v2_144_pair : verseCount .Hebrew v2_144 = 56 ∧ verseTotal .Hebrew v2_144 = 7354 := ⟨rfl, rfl⟩

/-- Isaiah 47:1 (Pym 67, 5160). -/
def v2_145 : VerseOf .Hebrew := [
    [.Resh, .Dalet, .Yod],
    [.Vav, .Shin, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Bet, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Shin, .Bet, .Yod],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Samekh, .Alef],
    [.Bet, .Tav],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Yod, .Pe, .Yod],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Resh, .Kaf, .He],
    [.Vav, .Ayin, .Nun, .Gimel, .He]
  ]
theorem v2_145_pair : verseCount .Hebrew v2_145 = 67 ∧ verseTotal .Hebrew v2_145 = 5160 := ⟨rfl, rfl⟩

/-- Isaiah 47:2 (Pym 44, 3322). -/
def v2_146 : VerseOf .Hebrew := [
    [.Qof, .Het, .Yod],
    [.Resh, .Het, .Yod, .MemFinal],
    [.Vav, .Tet, .Het, .Nun, .Yod],
    [.Qof, .Mem, .Het],
    [.Gimel, .Lamed, .Yod],
    [.Tsadi, .Mem, .Tav, .KafFinal],
    [.Het, .Shin, .Pe, .Yod],
    [.Shin, .Bet, .Lamed],
    [.Gimel, .Lamed, .Yod],
    [.Shin, .Vav, .Qof],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Nun, .He, .Resh, .Vav, .Tav]
  ]
theorem v2_146_pair : verseCount .Hebrew v2_146 = 44 ∧ verseTotal .Hebrew v2_146 = 3322 := ⟨rfl, rfl⟩

/-- Isaiah 47:3 (Pym 35, 3021). -/
def v2_147 : VerseOf .Hebrew := [
    [.Tav, .Gimel, .Lamed],
    [.Ayin, .Resh, .Vav, .Tav, .KafFinal],
    [.Gimel, .MemFinal],
    [.Tav, .Resh, .Alef, .He],
    [.Het, .Resh, .Pe, .Tav, .KafFinal],
    [.Nun, .Qof, .MemFinal],
    [.Alef, .Qof, .Het],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Pe, .Gimel, .Ayin],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v2_147_pair : verseCount .Hebrew v2_147 = 35 ∧ verseTotal .Hebrew v2_147 = 3021 := ⟨rfl, rfl⟩

/-- Isaiah 47:4 (Pym 26, 1912). -/
def v2_148 : VerseOf .Hebrew := [
    [.Gimel, .Alef, .Lamed, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_148_pair : verseCount .Hebrew v2_148 = 26 ∧ verseTotal .Hebrew v2_148 = 1912 := ⟨rfl, rfl⟩

/-- Isaiah 47:5 (Pym 49, 3662). -/
def v2_149 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Yod],
    [.Dalet, .Vav, .Mem, .MemFinal],
    [.Vav, .Bet, .Alef, .Yod],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Bet, .Tav],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Yod, .Pe, .Yod],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Gimel, .Bet, .Resh, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav]
  ]
theorem v2_149_pair : verseCount .Hebrew v2_149 = 49 ∧ verseTotal .Hebrew v2_149 = 3662 := ⟨rfl, rfl⟩

/-- Isaiah 47:6 (Pym 58, 4406). -/
def v2_150 : VerseOf .Hebrew := [
    [.Qof, .Tsadi, .Pe, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Het, .Lamed, .Lamed, .Tav, .Yod],
    [.Nun, .Het, .Lamed, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Zayin, .Qof, .NunFinal],
    [.He, .Kaf, .Bet, .Dalet, .Tav],
    [.Ayin, .Lamed, .KafFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v2_150_pair : verseCount .Hebrew v2_150 = 58 ∧ verseTotal .Hebrew v2_150 = 4406 := ⟨rfl, rfl⟩

/-- Isaiah 47:7 (Pym 46, 3774). -/
def v2_151 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .He, .Yod, .He],
    [.Gimel, .Bet, .Resh, .Tav],
    [.Ayin, .Dalet],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Tav],
    [.Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Tav],
    [.Alef, .Het, .Resh, .Yod, .Tav, .He]
  ]
theorem v2_151_pair : verseCount .Hebrew v2_151 = 46 ∧ verseTotal .Hebrew v2_151 = 3774 := ⟨rfl, rfl⟩

/-- Isaiah 47:8 (Pym 67, 3738). -/
def v2_152 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Dalet, .Yod, .Nun, .He],
    [.He, .Yod, .Vav, .Shin, .Bet, .Tav],
    [.Lamed, .Bet, .Tet, .Het],
    [.He, .Alef, .Mem, .Resh, .He],
    [.Bet, .Lamed, .Bet, .Bet, .He],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Pe, .Samekh, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Bet],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Dalet, .Ayin],
    [.Shin, .Kaf, .Vav, .Lamed]
  ]
theorem v2_152_pair : verseCount .Hebrew v2_152 = 67 ∧ verseTotal .Hebrew v2_152 = 3738 := ⟨rfl, rfl⟩

/-- Isaiah 47:9 (Pym 65, 4247). -/
def v2_153 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Shin, .Tav, .Yod],
    [.Alef, .Lamed, .He],
    [.Resh, .Gimel, .Ayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Shin, .Kaf, .Vav, .Lamed],
    [.Vav, .Alef, .Lamed, .Mem, .NunFinal],
    [.Kaf, .Tav, .Mem, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Resh, .Bet],
    [.Kaf, .Shin, .Pe, .Yod, .KafFinal],
    [.Bet, .Ayin, .Tsadi, .Mem, .Tav],
    [.Het, .Bet, .Resh, .Yod, .KafFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v2_153_pair : verseCount .Hebrew v2_153 = 65 ∧ verseTotal .Hebrew v2_153 = 4247 := ⟨rfl, rfl⟩

/-- Isaiah 47:10 (Pym 62, 4833). -/
def v2_154 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Tet, .Het, .Yod],
    [.Bet, .Resh, .Ayin, .Tav, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav],
    [.Alef, .Yod, .NunFinal],
    [.Resh, .Alef, .Nun, .Yod],
    [.Het, .Kaf, .Mem, .Tav, .KafFinal],
    [.Vav, .Dalet, .Ayin, .Tav, .KafFinal],
    [.He, .Yod, .Alef],
    [.Shin, .Vav, .Bet, .Bet, .Tav, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Yod],
    [.Bet, .Lamed, .Bet, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Pe, .Samekh, .Yod],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_154_pair : verseCount .Hebrew v2_154 = 62 ∧ verseTotal .Hebrew v2_154 = 4833 := ⟨rfl, rfl⟩

/-- Isaiah 47:11 (Pym 64, 4793). -/
def v2_155 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Resh, .Ayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin, .Yod],
    [.Shin, .Het, .Resh, .He],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed, .Yod],
    [.Kaf, .Pe, .Resh, .He],
    [.Vav, .Tav, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Shin, .Vav, .Alef, .He],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin, .Yod]
  ]
theorem v2_155_pair : verseCount .Hebrew v2_155 = 64 ∧ verseTotal .Hebrew v2_155 = 4793 := ⟨rfl, rfl⟩

/-- Isaiah 47:12 (Pym 60, 3896). -/
def v2_156 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Nun, .Alef],
    [.Bet, .Het, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Bet, .Resh, .Bet],
    [.Kaf, .Shin, .Pe, .Yod, .KafFinal],
    [.Bet, .Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin, .Tav],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Tav, .Vav, .Kaf, .Lamed, .Yod],
    [.He, .Vav, .Ayin, .Yod, .Lamed],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Tav, .Ayin, .Resh, .Vav, .Tsadi, .Yod]
  ]
theorem v2_156_pair : verseCount .Hebrew v2_156 = 60 ∧ verseTotal .Hebrew v2_156 = 3896 := ⟨rfl, rfl⟩

/-- Isaiah 47:13 (Pym 71, 3913). -/
def v2_157 : VerseOf .Hebrew := [
    [.Nun, .Lamed, .Alef, .Yod, .Tav],
    [.Bet, .Resh, .Bet],
    [.Ayin, .Tsadi, .Tav, .Yod, .KafFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Nun, .Alef],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .KafFinal],
    [.He, .Bet, .Resh, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .MemFinal],
    [.Bet, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Mem, .Vav, .Dalet, .Yod, .Ayin, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Mem, .Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v2_157_pair : verseCount .Hebrew v2_157 = 71 ∧ verseTotal .Hebrew v2_157 = 3913 := ⟨rfl, rfl⟩

/-- Isaiah 47:14 (Pym 58, 4588). -/
def v2_158 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.He, .Yod, .Vav],
    [.Kaf, .Qof, .Shin],
    [.Alef, .Shin],
    [.Shin, .Resh, .Pe, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Lamed, .He, .Bet, .He],
    [.Alef, .Yod, .NunFinal],
    [.Gimel, .Het, .Lamed, .Tav],
    [.Lamed, .Het, .Mem, .MemFinal],
    [.Alef, .Vav, .Resh],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Nun, .Gimel, .Dalet, .Vav]
  ]
theorem v2_158_pair : verseCount .Hebrew v2_158 = 58 ∧ verseTotal .Hebrew v2_158 = 4588 := ⟨rfl, rfl⟩

/-- Isaiah 47:15 (Pym 46, 3421). -/
def v2_159 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin, .Tav],
    [.Samekh, .Het, .Resh, .Yod, .KafFinal],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Ayin, .Bet, .Resh, .Vav],
    [.Tav, .Ayin, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin, .KafFinal]
  ]
theorem v2_159_pair : verseCount .Hebrew v2_159 = 46 ∧ verseTotal .Hebrew v2_159 = 3421 := ⟨rfl, rfl⟩

/-- Isaiah 48:1 (Pym 87, 5345). -/
def v2_160 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.He, .Nun, .Qof, .Resh, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Mem, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.He, .Nun, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Zayin, .Kaf, .Yod, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Bet, .Alef, .Mem, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v2_160_pair : verseCount .Hebrew v2_160 = 87 ∧ verseTotal .Hebrew v2_160 = 5345 := ⟨rfl, rfl⟩

/-- Isaiah 48:2 (Pym 44, 2856). -/
def v2_161 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Yod, .Resh],
    [.He, .Qof, .Dalet, .Shin],
    [.Nun, .Qof, .Resh, .Alef, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Samekh, .Mem, .Kaf, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v2_161_pair : verseCount .Hebrew v2_161 = 44 ∧ verseTotal .Hebrew v2_161 = 2856 := ⟨rfl, rfl⟩

/-- Isaiah 48:3 (Pym 45, 3917). -/
def v2_162 : VerseOf .Hebrew := [
    [.He, .Resh, .Alef, .Shin, .Nun, .Vav, .Tav],
    [.Mem, .Alef, .Zayin],
    [.He, .Gimel, .Dalet, .Tav, .Yod],
    [.Vav, .Mem, .Pe, .Yod],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .Alef, .Shin, .Mem, .Yod, .Ayin, .MemFinal],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Tav, .Bet, .Alef, .Nun, .He]
  ]
theorem v2_162_pair : verseCount .Hebrew v2_162 = 45 ∧ verseTotal .Hebrew v2_162 = 3917 := ⟨rfl, rfl⟩

/-- Isaiah 48:4 (Pym 35, 2530). -/
def v2_163 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Qof, .Shin, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Gimel, .Yod, .Dalet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Ayin, .Resh, .Pe, .KafFinal],
    [.Vav, .Mem, .Tsadi, .Het, .KafFinal],
    [.Nun, .Het, .Vav, .Shin, .He]
  ]
theorem v2_163_pair : verseCount .Hebrew v2_163 = 35 ∧ verseTotal .Hebrew v2_163 = 2530 := ⟨rfl, rfl⟩

/-- Isaiah 48:5 (Pym 51, 3448). -/
def v2_164 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Zayin],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Ayin, .Tav, .Yod, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Alef, .Mem, .Resh],
    [.Ayin, .Tsadi, .Bet, .Yod],
    [.Ayin, .Shin, .MemFinal],
    [.Vav, .Pe, .Samekh, .Lamed, .Yod],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod],
    [.Tsadi, .Vav, .MemFinal]
  ]
theorem v2_164_pair : verseCount .Hebrew v2_164 = 51 ∧ verseTotal .Hebrew v2_164 = 3448 := ⟨rfl, rfl⟩

/-- Isaiah 48:6 (Pym 53, 5188). -/
def v2_165 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Tav],
    [.Het, .Zayin, .He],
    [.Kaf, .Lamed, .He],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Gimel, .Yod, .Dalet, .Vav],
    [.He, .Shin, .Mem, .Ayin, .Tav, .Yod, .KafFinal],
    [.Het, .Dalet, .Shin, .Vav, .Tav],
    [.Mem, .Ayin, .Tav, .He],
    [.Vav, .Nun, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal]
  ]
theorem v2_165_pair : verseCount .Hebrew v2_165 = 53 ∧ verseTotal .Hebrew v2_165 = 5188 := ⟨rfl, rfl⟩

/-- Isaiah 48:7 (Pym 45, 3313). -/
def v2_166 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Nun, .Bet, .Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Alef, .Zayin],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod, .NunFinal]
  ]
theorem v2_166_pair : verseCount .Hebrew v2_166 = 45 ∧ verseTotal .Hebrew v2_166 = 3313 := ⟨rfl, rfl⟩

/-- Isaiah 48:8 (Pym 60, 3997). -/
def v2_167 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Gimel, .MemFinal],
    [.Mem, .Alef, .Zayin],
    [.Lamed, .Alef],
    [.Pe, .Tav, .Het, .He],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Bet, .Gimel, .Vav, .Dalet],
    [.Tav, .Bet, .Gimel, .Vav, .Dalet],
    [.Vav, .Pe, .Shin, .Ayin],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Lamed, .KafFinal]
  ]
theorem v2_167_pair : verseCount .Hebrew v2_167 = 60 ∧ verseTotal .Hebrew v2_167 = 3997 := ⟨rfl, rfl⟩

/-- Isaiah 48:9 (Pym 38, 2949). -/
def v2_168 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .Yod],
    [.Alef, .Alef, .Resh, .Yod, .KafFinal],
    [.Alef, .Pe, .Yod],
    [.Vav, .Tav, .He, .Lamed, .Tav, .Yod],
    [.Alef, .Het, .Tet, .MemFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Kaf, .Resh, .Yod, .Tav, .KafFinal]
  ]
theorem v2_168_pair : verseCount .Hebrew v2_168 = 38 ∧ verseTotal .Hebrew v2_168 = 2949 := ⟨rfl, rfl⟩

/-- Isaiah 48:10 (Pym 29, 2057). -/
def v2_169 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Tsadi, .Resh, .Pe, .Tav, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Het, .Resh, .Tav, .Yod, .KafFinal],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Ayin, .Nun, .Yod]
  ]
theorem v2_169_pair : verseCount .Hebrew v2_169 = 29 ∧ verseTotal .Hebrew v2_169 = 2057 := ⟨rfl, rfl⟩

/-- Isaiah 48:11 (Pym 37, 1654). -/
def v2_170 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .Nun, .Yod],
    [.Lamed, .Mem, .Ayin, .Nun, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .KafFinal],
    [.Yod, .Het, .Lamed],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Lamed, .Alef, .Het, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Tav, .NunFinal]
  ]
theorem v2_170_pair : verseCount .Hebrew v2_170 = 37 ∧ verseTotal .Hebrew v2_170 = 1654 := ⟨rfl, rfl⟩

/-- Isaiah 48:12 (Pym 45, 2629). -/
def v2_171 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Qof, .Resh, .Alef, .Yod],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Vav, .NunFinal]
  ]
theorem v2_171_pair : verseCount .Hebrew v2_171 = 45 ∧ verseTotal .Hebrew v2_171 = 2629 := ⟨rfl, rfl⟩

/-- Isaiah 48:13 (Pym 46, 1699). -/
def v2_172 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Yod, .Dalet, .Yod],
    [.Yod, .Samekh, .Dalet, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Tet, .Pe, .Het, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Qof, .Resh, .Alef],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v2_172_pair : verseCount .Hebrew v2_172 = 46 ∧ verseTotal .Hebrew v2_172 = 1699 := ⟨rfl, rfl⟩

/-- Isaiah 48:14 (Pym 58, 2599). -/
def v2_173 : VerseOf .Hebrew := [
    [.He, .Qof, .Bet, .Tsadi, .Vav],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Mem, .Yod],
    [.Bet, .He, .MemFinal],
    [.He, .Gimel, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .He, .Bet, .Vav],
    [.Yod, .Ayin, .Shin, .He],
    [.Het, .Pe, .Tsadi, .Vav],
    [.Bet, .Bet, .Bet, .Lamed],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_173_pair : verseCount .Hebrew v2_173 = 58 ∧ verseTotal .Hebrew v2_173 = 2599 := ⟨rfl, rfl⟩

/-- Isaiah 48:15 (Pym 36, 2349). -/
def v2_174 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .PeFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .Vav],
    [.He, .Bet, .Yod, .Alef, .Tav, .Yod, .Vav],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het],
    [.Dalet, .Resh, .Kaf, .Vav]
  ]
theorem v2_174_pair : verseCount .Hebrew v2_174 = 36 ∧ verseTotal .Hebrew v2_174 = 2349 := ⟨rfl, rfl⟩

/-- Isaiah 48:16 (Pym 64, 5556). -/
def v2_175 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Mem, .Resh, .Alef, .Shin],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Mem, .Ayin, .Tav],
    [.He, .Yod, .Vav, .Tav, .He],
    [.Shin, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Vav, .Resh, .Vav, .Het, .Vav]
  ]
theorem v2_175_pair : verseCount .Hebrew v2_175 = 64 ∧ verseTotal .Hebrew v2_175 = 5556 := ⟨rfl, rfl⟩

/-- Isaiah 48:17 (Pym 58, 2705). -/
def v2_176 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Alef, .Lamed, .KafFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Lamed, .Mem, .Dalet, .KafFinal],
    [.Lamed, .He, .Vav, .Ayin, .Yod, .Lamed],
    [.Mem, .Dalet, .Resh, .Yod, .Kaf, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Tav, .Lamed, .KafFinal]
  ]
theorem v2_176_pair : verseCount .Hebrew v2_176 = 58 ∧ verseTotal .Hebrew v2_176 = 2705 := ⟨rfl, rfl⟩

/-- Isaiah 48:18 (Pym 40, 2860). -/
def v2_177 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .Alef],
    [.He, .Qof, .Shin, .Bet, .Tav],
    [.Lamed, .Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Nun, .He, .Resh],
    [.Shin, .Lamed, .Vav, .Mem, .KafFinal],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Kaf, .Gimel, .Lamed, .Yod],
    [.He, .Yod, .MemFinal]
  ]
theorem v2_177_pair : verseCount .Hebrew v2_177 = 40 ∧ verseTotal .Hebrew v2_177 = 2860 := ⟨rfl, rfl⟩

/-- Isaiah 48:19 (Pym 49, 2884). -/
def v2_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Het, .Vav, .Lamed],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Tsadi, .Alef, .Tsadi, .Alef, .Yod],
    [.Mem, .Ayin, .Yod, .KafFinal],
    [.Kaf, .Mem, .Ayin, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Dalet],
    [.Shin, .Mem, .Vav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod]
  ]
theorem v2_178_pair : verseCount .Hebrew v2_178 = 49 ∧ verseTotal .Hebrew v2_178 = 2884 := ⟨rfl, rfl⟩

/-- Isaiah 48:20 (Pym 73, 3320). -/
def v2_179 : VerseOf .Hebrew := [
    [.Tsadi, .Alef, .Vav],
    [.Mem, .Bet, .Bet, .Lamed],
    [.Bet, .Resh, .Het, .Vav],
    [.Mem, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Resh, .Nun, .He],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Zayin, .Alef, .Tav],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Vav, .He],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.Gimel, .Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_179_pair : verseCount .Hebrew v2_179 = 73 ∧ verseTotal .Hebrew v2_179 = 3320 := ⟨rfl, rfl⟩

/-- Isaiah 48:21 (Pym 49, 2062). -/
def v2_180 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tsadi, .Mem, .Alef, .Vav],
    [.Bet, .Het, .Resh, .Bet, .Vav, .Tav],
    [.He, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.He, .Zayin, .Yod, .Lamed],
    [.Lamed, .Mem, .Vav],
    [.Vav, .Yod, .Bet, .Qof, .Ayin],
    [.Tsadi, .Vav, .Resh],
    [.Vav, .Yod, .Zayin, .Bet, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v2_180_pair : verseCount .Hebrew v2_180 = 49 ∧ verseTotal .Hebrew v2_180 = 2062 := ⟨rfl, rfl⟩

/-- Isaiah 48:22 (Pym 20, 1354). -/
def v2_181 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_181_pair : verseCount .Hebrew v2_181 = 20 ∧ verseTotal .Hebrew v2_181 = 1354 := ⟨rfl, rfl⟩

/-- Isaiah 49:1 (Pym 56, 2713). -/
def v2_182 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Qof, .Resh, .Alef, .Nun, .Yod],
    [.Mem, .Mem, .Ayin, .Yod],
    [.Alef, .Mem, .Yod],
    [.He, .Zayin, .Kaf, .Yod, .Resh],
    [.Shin, .Mem, .Yod]
  ]
theorem v2_182_pair : verseCount .Hebrew v2_182 = 56 ∧ verseTotal .Hebrew v2_182 = 2713 := ⟨rfl, rfl⟩

/-- Isaiah 49:2 (Pym 53, 3407). -/
def v2_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Pe, .Yod],
    [.Kaf, .Het, .Resh, .Bet],
    [.Het, .Dalet, .He],
    [.Bet, .Tsadi, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.He, .Het, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Nun, .Yod],
    [.Lamed, .Het, .TsadiFinal],
    [.Bet, .Resh, .Vav, .Resh],
    [.Bet, .Alef, .Shin, .Pe, .Tav, .Vav],
    [.He, .Samekh, .Tav, .Yod, .Resh, .Nun, .Yod]
  ]
theorem v2_183_pair : verseCount .Hebrew v2_183 = 53 ∧ verseTotal .Hebrew v2_183 = 3407 := ⟨rfl, rfl⟩

/-- Isaiah 49:3 (Pym 29, 2535). -/
def v2_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .KafFinal],
    [.Alef, .Tav, .Pe, .Alef, .Resh]
  ]
theorem v2_184_pair : verseCount .Hebrew v2_184 = 29 ∧ verseTotal .Hebrew v2_184 = 2535 := ⟨rfl, rfl⟩

/-- Isaiah 49:4 (Pym 60, 4523). -/
def v2_185 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Resh, .Yod, .Qof],
    [.Yod, .Gimel, .Ayin, .Tav, .Yod],
    [.Lamed, .Tav, .He, .Vav],
    [.Vav, .He, .Bet, .Lamed],
    [.Kaf, .Het, .Yod],
    [.Kaf, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Kaf, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Ayin, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v2_185_pair : verseCount .Hebrew v2_185 = 60 ∧ verseTotal .Hebrew v2_185 = 4523 := ⟨rfl, rfl⟩

/-- Isaiah 49:5 (Pym 75, 2959). -/
def v2_186 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Resh, .Yod],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Lamed, .Vav],
    [.Lamed, .Shin, .Vav, .Bet, .Bet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.Vav, .Alef, .Kaf, .Bet, .Dalet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.He, .Yod, .He],
    [.Ayin, .Zayin, .Yod]
  ]
theorem v2_186_pair : verseCount .Hebrew v2_186 = 75 ∧ verseTotal .Hebrew v2_186 = 2959 := ⟨rfl, rfl⟩

/-- Isaiah 49:6 (Pym 84, 6371). -/
def v2_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Qof, .Lamed],
    [.Mem, .He, .Yod, .Vav, .Tav, .KafFinal],
    [.Lamed, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Nun, .Tsadi, .Yod, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_187_pair : verseCount .Hebrew v2_187 = 84 ∧ verseTotal .Hebrew v2_187 = 6371 := ⟨rfl, rfl⟩

/-- Isaiah 49:7 (Pym 99, 6688). -/
def v2_188 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Dalet, .Vav, .Shin, .Vav],
    [.Lamed, .Bet, .Zayin, .He],
    [.Nun, .Pe, .Shin],
    [.Lamed, .Mem, .Tav, .Ayin, .Bet],
    [.Gimel, .Vav, .Yod],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Yod, .Resh, .Alef, .Vav],
    [.Vav, .Qof, .Mem, .Vav],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Qof, .Dalet, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Het, .Resh, .KafFinal]
  ]
theorem v2_188_pair : verseCount .Hebrew v2_188 = 99 ∧ verseTotal .Hebrew v2_188 = 6688 := ⟨rfl, rfl⟩

/-- Isaiah 49:8 (Pym 79, 6267). -/
def v2_189 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Tav],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Ayin, .Nun, .Yod, .Tav, .Yod, .KafFinal],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Yod, .Shin, .Vav, .Ayin, .He],
    [.Ayin, .Zayin, .Resh, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Tsadi, .Resh, .KafFinal],
    [.Vav, .Alef, .Tav, .Nun, .KafFinal],
    [.Lamed, .Bet, .Resh, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .He, .Nun, .Het, .Yod, .Lamed],
    [.Nun, .Het, .Lamed, .Vav, .Tav],
    [.Shin, .Mem, .Mem, .Vav, .Tav]
  ]
theorem v2_189_pair : verseCount .Hebrew v2_189 = 79 ∧ verseTotal .Hebrew v2_189 = 6267 := ⟨rfl, rfl⟩

/-- Isaiah 49:9 (Pym 52, 3538). -/
def v2_190 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Samekh, .Vav, .Resh, .Yod, .MemFinal],
    [.Tsadi, .Alef, .Vav],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Het, .Shin, .KafFinal],
    [.He, .Gimel, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Shin, .Pe, .Yod, .Yod, .MemFinal],
    [.Mem, .Resh, .Ayin, .Yod, .Tav, .MemFinal]
  ]
theorem v2_190_pair : verseCount .Hebrew v2_190 = 52 ∧ verseTotal .Hebrew v2_190 = 3538 := ⟨rfl, rfl⟩

/-- Isaiah 49:10 (Pym 56, 2683). -/
def v2_191 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tsadi, .Mem, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .MemFinal],
    [.Shin, .Resh, .Bet],
    [.Vav, .Shin, .Mem, .Shin],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Het, .Mem, .MemFinal],
    [.Yod, .Nun, .He, .Gimel, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Bet, .Vav, .Ayin, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Nun, .He, .Lamed, .MemFinal]
  ]
theorem v2_191_pair : verseCount .Hebrew v2_191 = 56 ∧ verseTotal .Hebrew v2_191 = 2683 := ⟨rfl, rfl⟩

/-- Isaiah 49:11 (Pym 25, 2127). -/
def v2_192 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.He, .Resh, .Yod],
    [.Lamed, .Dalet, .Resh, .KafFinal],
    [.Vav, .Mem, .Samekh, .Lamed, .Tav, .Yod],
    [.Yod, .Resh, .Mem, .Vav, .NunFinal]
  ]
theorem v2_192_pair : verseCount .Hebrew v2_192 = 25 ∧ verseTotal .Hebrew v2_192 = 2127 := ⟨rfl, rfl⟩

/-- Isaiah 49:12 (Pym 44, 1476). -/
def v2_193 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Lamed, .He],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Yod, .Bet, .Alef, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Lamed, .He],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Samekh, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v2_193_pair : verseCount .Hebrew v2_193 = 44 ∧ verseTotal .Hebrew v2_193 = 1476 := ⟨rfl, rfl⟩

/-- Isaiah 49:13 (Pym 48, 2370). -/
def v2_194 : VerseOf .Hebrew := [
    [.Resh, .Nun, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Gimel, .Yod, .Lamed, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Pe, .Tsadi, .Het, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.Resh, .Nun, .He],
    [.Kaf, .Yod],
    [.Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Ayin, .Nun, .Yod, .Vav],
    [.Yod, .Resh, .Het, .MemFinal]
  ]
theorem v2_194_pair : verseCount .Hebrew v2_194 = 48 ∧ verseTotal .Hebrew v2_194 = 2370 := ⟨rfl, rfl⟩

/-- Isaiah 49:14 (Pym 28, 1427). -/
def v2_195 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Kaf, .Het, .Nun, .Yod]
  ]
theorem v2_195_pair : verseCount .Hebrew v2_195 = 28 ∧ verseTotal .Hebrew v2_195 = 1427 := ⟨rfl, rfl⟩

/-- Isaiah 49:15 (Pym 45, 2885). -/
def v2_196 : VerseOf .Hebrew := [
    [.He, .Tav, .Shin, .Kaf, .Het],
    [.Alef, .Shin, .He],
    [.Ayin, .Vav, .Lamed, .He],
    [.Mem, .Resh, .Het, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Tet, .Nun, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Tav, .Shin, .Kaf, .Het, .Nun, .He],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Kaf, .Het, .KafFinal]
  ]
theorem v2_196_pair : verseCount .Hebrew v2_196 = 45 ∧ verseTotal .Hebrew v2_196 = 2885 := ⟨rfl, rfl⟩

/-- Isaiah 49:16 (Pym 27, 1848). -/
def v2_197 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Yod, .MemFinal],
    [.Het, .Qof, .Tav, .Yod, .KafFinal],
    [.Het, .Vav, .Mem, .Tav, .Yod, .KafFinal],
    [.Nun, .Gimel, .Dalet, .Yod],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v2_197_pair : verseCount .Hebrew v2_197 = 27 ∧ verseTotal .Hebrew v2_197 = 1848 := ⟨rfl, rfl⟩

/-- Isaiah 49:17 (Pym 28, 1161). -/
def v2_198 : VerseOf .Hebrew := [
    [.Mem, .He, .Resh, .Vav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Mem, .He, .Resh, .Samekh, .Yod, .KafFinal],
    [.Vav, .Mem, .Het, .Resh, .Bet, .Yod, .KafFinal],
    [.Mem, .Mem, .KafFinal],
    [.Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v2_198_pair : verseCount .Hebrew v2_198 = 28 ∧ verseTotal .Hebrew v2_198 = 1161 := ⟨rfl, rfl⟩

/-- Isaiah 49:18 (Pym 66, 3452). -/
def v2_199 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Yod],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Alef, .Yod],
    [.Kaf, .Lamed, .MemFinal],
    [.Nun, .Qof, .Bet, .Tsadi, .Vav],
    [.Bet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .MemFinal],
    [.Kaf, .Ayin, .Dalet, .Yod],
    [.Tav, .Lamed, .Bet, .Shin, .Yod],
    [.Vav, .Tav, .Qof, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Lamed, .He]
  ]
theorem v2_199_pair : verseCount .Hebrew v2_199 = 66 ∧ verseTotal .Hebrew v2_199 = 3452 := ⟨rfl, rfl⟩

/-- Isaiah 49:19 (Pym 50, 4533). -/
def v2_200 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Resh, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Mem, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.He, .Resh, .Samekh, .Tav, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Tav, .Tsadi, .Resh, .Yod],
    [.Mem, .Yod, .Vav, .Shin, .Bet],
    [.Vav, .Resh, .Het, .Qof, .Vav],
    [.Mem, .Bet, .Lamed, .Ayin, .Yod, .KafFinal]
  ]
theorem v2_200_pair : verseCount .Hebrew v2_200 = 50 ∧ verseTotal .Hebrew v2_200 = 4533 := ⟨rfl, rfl⟩

/-- Isaiah 49:20 (Pym 41, 2052). -/
def v2_201 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Kaf, .Lamed, .Yod, .KafFinal],
    [.Tsadi, .Resh],
    [.Lamed, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Gimel, .Shin, .He],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Bet, .He]
  ]
theorem v2_201_pair : verseCount .Hebrew v2_201 = 41 ∧ verseTotal .Hebrew v2_201 = 2052 := ⟨rfl, rfl⟩

/-- Isaiah 49:21 (Pym 79, 3540). -/
def v2_202 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Mem, .Yod],
    [.Yod, .Lamed, .Dalet],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Shin, .Kaf, .Vav, .Lamed, .He],
    [.Vav, .Gimel, .Lamed, .Mem, .Vav, .Dalet, .He],
    [.Gimel, .Lamed, .He],
    [.Vav, .Samekh, .Vav, .Resh, .He],
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Yod],
    [.Gimel, .Dalet, .Lamed],
    [.He, .NunFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Shin, .Alef, .Resh, .Tav, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Alef, .Lamed, .He],
    [.Alef, .Yod, .Pe, .He],
    [.He, .MemFinal]
  ]
theorem v2_202_pair : verseCount .Hebrew v2_202 = 79 ∧ verseTotal .Hebrew v2_202 = 3540 := ⟨rfl, rfl⟩

/-- Isaiah 49:22 (Pym 73, 3557). -/
def v2_203 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Shin, .Alef],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Resh, .Yod, .MemFinal],
    [.Nun, .Samekh, .Yod],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Bet, .Het, .Tsadi, .NunFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Tav, .Nun, .Shin, .Alef, .Nun, .He]
  ]
theorem v2_203_pair : verseCount .Hebrew v2_203 = 73 ∧ verseTotal .Hebrew v2_203 = 3557 := ⟨rfl, rfl⟩

/-- Isaiah 49:23 (Pym 85, 5363). -/
def v2_204 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Mem, .Nun, .Yod, .KafFinal],
    [.Vav, .Shin, .Resh, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Mem, .Yod, .Nun, .Yod, .Qof, .Tav, .Yod, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Ayin, .Pe, .Resh],
    [.Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Yod, .Lamed, .Het, .Kaf, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Shin, .Vav],
    [.Qof, .Vav, .Yod]
  ]
theorem v2_204_pair : verseCount .Hebrew v2_204 = 85 ∧ verseTotal .Hebrew v2_204 = 5363 := ⟨rfl, rfl⟩

/-- Isaiah 49:24 (Pym 28, 1210). -/
def v2_205 : VerseOf .Hebrew := [
    [.He, .Yod, .Qof, .Het],
    [.Mem, .Gimel, .Bet, .Vav, .Resh],
    [.Mem, .Lamed, .Qof, .Vav, .Het],
    [.Vav, .Alef, .MemFinal],
    [.Shin, .Bet, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .Mem, .Lamed, .Tet]
  ]
theorem v2_205_pair : verseCount .Hebrew v2_205 = 28 ∧ verseTotal .Hebrew v2_205 = 1210 := ⟨rfl, rfl⟩

/-- Isaiah 49:25 (Pym 69, 3555). -/
def v2_206 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Shin, .Bet, .Yod],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Yod, .Qof, .Het],
    [.Vav, .Mem, .Lamed, .Qof, .Vav, .Het],
    [.Ayin, .Resh, .Yod, .TsadiFinal],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Yod, .Bet, .KafFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Resh, .Yod, .Bet],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v2_206_pair : verseCount .Hebrew v2_206 = 69 ∧ verseTotal .Hebrew v2_206 = 3555 := ⟨rfl, rfl⟩

/-- Isaiah 49:26 (Pym 73, 4504). -/
def v2_207 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Vav, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .MemFinal],
    [.Vav, .Kaf, .Ayin, .Samekh, .Yod, .Samekh],
    [.Dalet, .Mem, .MemFinal],
    [.Yod, .Shin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Shin, .Yod, .Ayin, .KafFinal],
    [.Vav, .Gimel, .Alef, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .Resh],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_207_pair : verseCount .Hebrew v2_207 = 73 ∧ verseTotal .Hebrew v2_207 = 4504 := ⟨rfl, rfl⟩

/-- Isaiah 50:1 (Pym 90, 7552). -/
def v2_208 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.Samekh, .Pe, .Resh],
    [.Kaf, .Resh, .Yod, .Tav, .Vav, .Tav],
    [.Alef, .Mem, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .He],
    [.Alef, .Vav],
    [.Mem, .Yod],
    [.Mem, .Nun, .Vav, .Shin, .Yod],
    [.Alef, .Shin, .Resh],
    [.Mem, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Vav],
    [.He, .NunFinal],
    [.Bet, .Ayin, .Vav, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Nun, .Mem, .Kaf, .Resh, .Tav, .MemFinal],
    [.Vav, .Bet, .Pe, .Shin, .Ayin, .Yod, .Kaf, .MemFinal],
    [.Shin, .Lamed, .Het, .He],
    [.Alef, .Mem, .Kaf, .MemFinal]
  ]
theorem v2_208_pair : verseCount .Hebrew v2_208 = 90 ∧ verseTotal .Hebrew v2_208 = 7552 := ⟨rfl, rfl⟩

/-- Isaiah 50:2 (Pym 111, 8072). -/
def v2_209 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Bet, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Nun, .He],
    [.He, .Qof, .Tsadi, .Vav, .Resh],
    [.Qof, .Tsadi, .Resh, .He],
    [.Yod, .Dalet, .Yod],
    [.Mem, .Pe, .Dalet, .Vav, .Tav],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Yod],
    [.Kaf, .Het],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.He, .NunFinal],
    [.Bet, .Gimel, .Ayin, .Resh, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Bet],
    [.Yod, .MemFinal],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Tav, .Bet, .Alef, .Shin],
    [.Dalet, .Gimel, .Tav, .MemFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Tav],
    [.Bet, .Tsadi, .Mem, .Alef]
  ]
theorem v2_209_pair : verseCount .Hebrew v2_209 = 111 ∧ verseTotal .Hebrew v2_209 = 8072 := ⟨rfl, rfl⟩

/-- Isaiah 50:3 (Pym 26, 2726). -/
def v2_210 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Bet, .Yod, .Shin],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Qof, .Dalet, .Resh, .Vav, .Tav],
    [.Vav, .Shin, .Qof],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Kaf, .Samekh, .Vav, .Tav, .MemFinal]
  ]
theorem v2_210_pair : verseCount .Hebrew v2_210 = 26 ∧ verseTotal .Hebrew v2_210 = 2726 := ⟨rfl, rfl⟩

/-- Isaiah 50:4 (Pym 71, 4800). -/
def v2_211 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Lamed, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Lamed, .Ayin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Yod, .Ayin, .PeFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Ayin, .Yod, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Yod, .Ayin, .Yod, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Zayin, .NunFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Kaf, .Lamed, .Mem, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_211_pair : verseCount .Hebrew v2_211 = 71 ∧ verseTotal .Hebrew v2_211 = 4800 := ⟨rfl, rfl⟩

/-- Isaiah 50:5 (Pym 40, 2230). -/
def v2_212 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Tav, .Het],
    [.Lamed, .Yod],
    [.Alef, .Zayin, .NunFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Het, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Vav, .Gimel, .Tav, .Yod]
  ]
theorem v2_212_pair : verseCount .Hebrew v2_212 = 40 ∧ verseTotal .Hebrew v2_212 = 2230 := ⟨rfl, rfl⟩

/-- Isaiah 50:6 (Pym 43, 3500). -/
def v2_213 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Mem, .Kaf, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Yod, .Yod],
    [.Lamed, .Mem, .Resh, .Tet, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod],
    [.Lamed, .Alef],
    [.He, .Samekh, .Tav, .Resh, .Tav, .Yod],
    [.Mem, .Kaf, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Resh, .Qof]
  ]
theorem v2_213_pair : verseCount .Hebrew v2_213 = 43 ∧ verseTotal .Hebrew v2_213 = 3500 := ⟨rfl, rfl⟩

/-- Isaiah 50:7 (Pym 56, 3094). -/
def v2_214 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Lamed, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Lamed, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Shin, .Mem, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Het, .Lamed, .Mem, .Yod, .Shin],
    [.Vav, .Alef, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Vav, .Shin]
  ]
theorem v2_214_pair : verseCount .Hebrew v2_214 = 56 ∧ verseTotal .Hebrew v2_214 = 3094 := ⟨rfl, rfl⟩

/-- Isaiah 50:8 (Pym 43, 2381). -/
def v2_215 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Vav, .Bet],
    [.Mem, .Tsadi, .Dalet, .Yod, .Qof, .Yod],
    [.Mem, .Yod],
    [.Yod, .Resh, .Yod, .Bet],
    [.Alef, .Tav, .Yod],
    [.Nun, .Ayin, .Mem, .Dalet, .He],
    [.Yod, .Het, .Dalet],
    [.Mem, .Yod],
    [.Bet, .Ayin, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Yod, .Gimel, .Shin],
    [.Alef, .Lamed, .Yod]
  ]
theorem v2_215_pair : verseCount .Hebrew v2_215 = 43 ∧ verseTotal .Hebrew v2_215 = 2381 := ⟨rfl, rfl⟩

/-- Isaiah 50:9 (Pym 48, 1878). -/
def v2_216 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Resh, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.He, .NunFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Kaf, .Bet, .Gimel, .Dalet],
    [.Yod, .Bet, .Lamed, .Vav],
    [.Ayin, .Shin],
    [.Yod, .Alef, .Kaf, .Lamed, .MemFinal]
  ]
theorem v2_216_pair : verseCount .Hebrew v2_216 = 48 ∧ verseTotal .Hebrew v2_216 = 1878 := ⟨rfl, rfl⟩

/-- Isaiah 50:10 (Pym 65, 2961). -/
def v2_217 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Het, .Shin, .Kaf, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Nun, .Gimel, .He],
    [.Lamed, .Vav],
    [.Yod, .Bet, .Tet, .Het],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Ayin, .NunFinal],
    [.Bet, .Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v2_217_pair : verseCount .Hebrew v2_217 = 65 ∧ verseTotal .Hebrew v2_217 = 2961 := ⟨rfl, rfl⟩

/-- Isaiah 50:11 (Pym 71, 5235). -/
def v2_218 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Qof, .Dalet, .Het, .Yod],
    [.Alef, .Shin],
    [.Mem, .Alef, .Zayin, .Resh, .Yod],
    [.Zayin, .Yod, .Qof, .Vav, .Tav],
    [.Lamed, .Kaf, .Vav],
    [.Bet, .Alef, .Vav, .Resh],
    [.Alef, .Shin, .Kaf, .MemFinal],
    [.Vav, .Bet, .Zayin, .Yod, .Qof, .Vav, .Tav],
    [.Bet, .Ayin, .Resh, .Tav, .MemFinal],
    [.Mem, .Yod, .Dalet, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Ayin, .Tsadi, .Bet, .He],
    [.Tav, .Shin, .Kaf, .Bet, .Vav, .NunFinal]
  ]
theorem v2_218_pair : verseCount .Hebrew v2_218 = 71 ∧ verseTotal .Hebrew v2_218 = 5235 := ⟨rfl, rfl⟩

/-- Isaiah 51:1 (Pym 53, 3899). -/
def v2_219 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Resh, .Dalet, .Pe, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Bet, .Yod, .Tet, .Vav],
    [.Alef, .Lamed],
    [.Tsadi, .Vav, .Resh],
    [.Het, .Tsadi, .Bet, .Tav, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Qof, .Bet, .Tav],
    [.Bet, .Vav, .Resh],
    [.Nun, .Qof, .Resh, .Tav, .MemFinal]
  ]
theorem v2_219_pair : verseCount .Hebrew v2_219 = 53 ∧ verseTotal .Hebrew v2_219 = 3899 := ⟨rfl, rfl⟩

/-- Isaiah 51:2 (Pym 54, 2680). -/
def v2_220 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Tet, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Resh, .He],
    [.Tav, .Het, .Vav, .Lamed, .Lamed, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Het, .Dalet],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Bet, .Resh, .Kaf, .He, .Vav],
    [.Vav, .Alef, .Resh, .Bet, .He, .Vav]
  ]
theorem v2_220_pair : verseCount .Hebrew v2_220 = 54 ∧ verseTotal .Hebrew v2_220 = 2680 := ⟨rfl, rfl⟩

/-- Isaiah 51:3 (Pym 77, 4588). -/
def v2_221 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Nun, .Het, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Resh, .Bet, .Tav, .Yod, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh, .He],
    [.Kaf, .Ayin, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Resh, .Bet, .Tav, .He],
    [.Kaf, .Gimel, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Shin, .Mem, .Het, .He],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .He],
    [.Tav, .Vav, .Dalet, .He],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Zayin, .Mem, .Resh, .He]
  ]
theorem v2_221_pair : verseCount .Hebrew v2_221 = 77 ∧ verseTotal .Hebrew v2_221 = 4588 := ⟨rfl, rfl⟩

/-- Isaiah 51:4 (Pym 59, 3506). -/
def v2_222 : VerseOf .Hebrew := [
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Lamed, .Alef, .Vav, .Mem, .Yod],
    [.Alef, .Lamed, .Yod],
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Resh, .He],
    [.Mem, .Alef, .Tav, .Yod],
    [.Tav, .Tsadi, .Alef],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Resh, .Gimel, .Yod, .Ayin]
  ]
theorem v2_222_pair : verseCount .Hebrew v2_222 = 59 ∧ verseTotal .Hebrew v2_222 = 3506 := ⟨rfl, rfl⟩

/-- Isaiah 51:5 (Pym 53, 2523). -/
def v2_223 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Vav, .Bet],
    [.Tsadi, .Dalet, .Qof, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Yod, .Shin, .Ayin, .Yod],
    [.Vav, .Zayin, .Resh, .Ayin, .Yod],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Pe, .Tet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Yod, .Qof, .Vav, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Zayin, .Resh, .Ayin, .Yod],
    [.Yod, .Yod, .Het, .Lamed, .Vav, .NunFinal]
  ]
theorem v2_223_pair : verseCount .Hebrew v2_223 = 53 ∧ verseTotal .Hebrew v2_223 = 2523 := ⟨rfl, rfl⟩

/-- Isaiah 51:6 (Pym 102, 7730). -/
def v2_224 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Lamed, .Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Tet, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Ayin, .Shin, .NunFinal],
    [.Nun, .Mem, .Lamed, .Het, .Vav],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Bet, .Gimel, .Dalet],
    [.Tav, .Bet, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod, .He],
    [.Kaf, .Mem, .Vav],
    [.Kaf, .NunFinal],
    [.Yod, .Mem, .Vav, .Tav, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Het, .Tav]
  ]
theorem v2_224_pair : verseCount .Hebrew v2_224 = 102 ∧ verseTotal .Hebrew v2_224 = 7730 := ⟨rfl, rfl⟩

/-- Isaiah 51:7 (Pym 53, 5056). -/
def v2_225 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Yod, .Dalet, .Ayin, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Ayin, .MemFinal],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Bet, .Lamed, .Bet, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Het, .Resh, .Pe, .Tav],
    [.Alef, .Nun, .Vav, .Shin],
    [.Vav, .Mem, .Gimel, .Dalet, .Pe, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav, .Vav]
  ]
theorem v2_225_pair : verseCount .Hebrew v2_225 = 53 ∧ verseTotal .Hebrew v2_225 = 5056 := ⟨rfl, rfl⟩

/-- Isaiah 51:8 (Pym 56, 3615). -/
def v2_226 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Gimel, .Dalet],
    [.Yod, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Ayin, .Shin],
    [.Vav, .Kaf, .Tsadi, .Mem, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Samekh, .Samekh],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Dalet, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v2_226_pair : verseCount .Hebrew v2_226 = 56 ∧ verseTotal .Hebrew v2_226 = 3615 := ⟨rfl, rfl⟩

/-- Isaiah 51:9 (Pym 71, 4851). -/
def v2_227 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .Yod],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Lamed, .Bet, .Shin, .Yod],
    [.Ayin, .Zayin],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Dalet, .Resh, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .Mem, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Yod, .Alef],
    [.He, .Mem, .Het, .Tsadi, .Bet, .Tav],
    [.Resh, .He, .Bet],
    [.Mem, .Het, .Vav, .Lamed, .Lamed, .Tav],
    [.Tav, .Nun, .Yod, .NunFinal]
  ]
theorem v2_227_pair : verseCount .Hebrew v2_227 = 71 ∧ verseTotal .Hebrew v2_227 = 4851 := ⟨rfl, rfl⟩

/-- Isaiah 51:10 (Pym 50, 3148). -/
def v2_228 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Yod, .Alef],
    [.He, .Mem, .Het, .Resh, .Bet, .Tav],
    [.Yod, .MemFinal],
    [.Mem, .Yod],
    [.Tav, .He, .Vav, .MemFinal],
    [.Resh, .Bet, .He],
    [.He, .Shin, .Mem, .He],
    [.Mem, .Ayin, .Mem, .Qof, .Yod],
    [.Yod, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Gimel, .Alef, .Vav, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_228_pair : verseCount .Hebrew v2_228 = 50 ∧ verseTotal .Hebrew v2_228 = 3148 := ⟨rfl, rfl⟩

/-- Isaiah 51:11 (Pym 70, 4134). -/
def v2_229 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Dalet, .Vav, .Yod, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Vav, .Bet, .Vav, .NunFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Bet, .Resh, .Nun, .He],
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Shin, .Mem, .Het, .He],
    [.Yod, .Shin, .Yod, .Gimel, .Vav, .NunFinal],
    [.Nun, .Samekh, .Vav],
    [.Yod, .Gimel, .Vav, .NunFinal],
    [.Vav, .Alef, .Nun, .Het, .He]
  ]
theorem v2_229_pair : verseCount .Hebrew v2_229 = 70 ∧ verseTotal .Hebrew v2_229 = 4134 := ⟨rfl, rfl⟩

/-- Isaiah 51:12 (Pym 51, 3264). -/
def v2_230 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Mem, .Nun, .Het, .Mem, .Kaf, .MemFinal],
    [.Mem, .Yod],
    [.Alef, .Tav],
    [.Vav, .Tav, .Yod, .Resh, .Alef, .Yod],
    [.Mem, .Alef, .Nun, .Vav, .Shin],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Mem, .Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Yod, .Nun, .Tav, .NunFinal]
  ]
theorem v2_230_pair : verseCount .Hebrew v2_230 = 51 ∧ verseTotal .Hebrew v2_230 = 3264 := ⟨rfl, rfl⟩

/-- Isaiah 51:13 (Pym 80, 6032). -/
def v2_231 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Kaf, .Het],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .KafFinal],
    [.Nun, .Vav, .Tet, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Pe, .Het, .Dalet],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Mem, .Tav],
    [.He, .Mem, .Tsadi, .Yod, .Qof],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Vav, .Nun, .NunFinal],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav],
    [.Vav, .Alef, .Yod, .He],
    [.Het, .Mem, .Tav],
    [.He, .Mem, .Tsadi, .Yod, .Qof]
  ]
theorem v2_231_pair : verseCount .Hebrew v2_231 = 80 ∧ verseTotal .Hebrew v2_231 = 6032 := ⟨rfl, rfl⟩

/-- Isaiah 51:14 (Pym 33, 2563). -/
def v2_232 : VerseOf .Hebrew := [
    [.Mem, .He, .Resh],
    [.Tsadi, .Ayin, .He],
    [.Lamed, .He, .Pe, .Tav, .Het],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav],
    [.Lamed, .Shin, .Het, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Samekh, .Resh],
    [.Lamed, .Het, .Mem, .Vav]
  ]
theorem v2_232_pair : verseCount .Hebrew v2_232 = 33 ∧ verseTotal .Hebrew v2_232 = 2563 := ⟨rfl, rfl⟩

/-- Isaiah 51:15 (Pym 41, 1494). -/
def v2_233 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Resh, .Gimel, .Ayin],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Mem, .Vav],
    [.Gimel, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v2_233_pair : verseCount .Hebrew v2_233 = 41 ∧ verseTotal .Hebrew v2_233 = 1494 := ⟨rfl, rfl⟩

/-- Isaiah 51:16 (Pym 58, 3296). -/
def v2_234 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Pe, .Yod, .KafFinal],
    [.Vav, .Bet, .Tsadi, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Kaf, .Samekh, .Yod, .Tav, .Yod, .KafFinal],
    [.Lamed, .Nun, .Tet, .Ayin],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Yod, .Samekh, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav, .He]
  ]
theorem v2_234_pair : verseCount .Hebrew v2_234 = 58 ∧ verseTotal .Hebrew v2_234 = 3296 := ⟨rfl, rfl⟩

/-- Isaiah 51:17 (Pym 70, 8575). -/
def v2_235 : VerseOf .Hebrew := [
    [.He, .Tav, .Ayin, .Vav, .Resh, .Resh, .Yod],
    [.He, .Tav, .Ayin, .Vav, .Resh, .Resh, .Yod],
    [.Qof, .Vav, .Mem, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Tav, .Yod, .Tav],
    [.Mem, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Vav, .Samekh],
    [.Het, .Mem, .Tav, .Vav],
    [.Alef, .Tav],
    [.Qof, .Bet, .Ayin, .Tav],
    [.Kaf, .Vav, .Samekh],
    [.He, .Tav, .Resh, .Ayin, .Lamed, .He],
    [.Shin, .Tav, .Yod, .Tav],
    [.Mem, .Tsadi, .Yod, .Tav]
  ]
theorem v2_235_pair : verseCount .Hebrew v2_235 = 70 ∧ verseTotal .Hebrew v2_235 = 8575 := ⟨rfl, rfl⟩

/-- Isaiah 51:18 (Pym 44, 949). -/
def v2_236 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Nun, .He, .Lamed],
    [.Lamed, .He],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Lamed, .Dalet, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Yod, .Dalet, .He],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .He]
  ]
theorem v2_236_pair : verseCount .Hebrew v2_236 = 44 ∧ verseTotal .Hebrew v2_236 = 949 := ⟨rfl, rfl⟩

/-- Isaiah 51:19 (Pym 46, 3206). -/
def v2_237 : VerseOf .Hebrew := [
    [.Shin, .Tav, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Qof, .Resh, .Alef, .Tav, .Yod, .KafFinal],
    [.Mem, .Yod],
    [.Yod, .Nun, .Vav, .Dalet],
    [.Lamed, .KafFinal],
    [.He, .Shin, .Dalet],
    [.Vav, .He, .Shin, .Bet, .Resh],
    [.Vav, .He, .Resh, .Ayin, .Bet],
    [.Vav, .He, .Het, .Resh, .Bet],
    [.Mem, .Yod],
    [.Alef, .Nun, .Het, .Mem, .KafFinal]
  ]
theorem v2_237_pair : verseCount .Hebrew v2_237 = 46 ∧ verseTotal .Hebrew v2_237 = 3206 := ⟨rfl, rfl⟩

/-- Isaiah 51:20 (Pym 53, 3725). -/
def v2_238 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Pe, .Vav],
    [.Shin, .Kaf, .Bet, .Vav],
    [.Bet, .Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Kaf, .Tav, .Vav, .Alef],
    [.Mem, .Kaf, .Mem, .Resh],
    [.He, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Het, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Ayin, .Resh, .Tav],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v2_238_pair : verseCount .Hebrew v2_238 = 53 ∧ verseTotal .Hebrew v2_238 = 3725 := ⟨rfl, rfl⟩

/-- Isaiah 51:21 (Pym 28, 2187). -/
def v2_239 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Nun, .Alef],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Nun, .Yod, .He],
    [.Vav, .Shin, .Kaf, .Resh, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Yod, .Yod, .NunFinal]
  ]
theorem v2_239_pair : verseCount .Hebrew v2_239 = 28 ∧ verseTotal .Hebrew v2_239 = 2187 := ⟨rfl, rfl⟩

/-- Isaiah 51:22 (Pym 80, 6001). -/
def v2_240 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Yod, .Resh, .Yod, .Bet],
    [.Ayin, .Mem, .Vav],
    [.He, .Nun, .He],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Vav, .Samekh],
    [.He, .Tav, .Resh, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.Qof, .Bet, .Ayin, .Tav],
    [.Kaf, .Vav, .Samekh],
    [.Het, .Mem, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .Yod, .Pe, .Yod],
    [.Lamed, .Shin, .Tav, .Vav, .Tav, .He],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_240_pair : verseCount .Hebrew v2_240 = 80 ∧ verseTotal .Hebrew v2_240 = 6001 := ⟨rfl, rfl⟩

/-- Isaiah 51:23 (Pym 59, 4323). -/
def v2_241 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Vav, .Gimel, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Nun, .Pe, .Shin, .KafFinal],
    [.Shin, .Het, .Yod],
    [.Vav, .Nun, .Ayin, .Bet, .Resh, .He],
    [.Vav, .Tav, .Shin, .Yod, .Mem, .Yod],
    [.Kaf, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Vav, .KafFinal],
    [.Vav, .Kaf, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v2_241_pair : verseCount .Hebrew v2_241 = 59 ∧ verseTotal .Hebrew v2_241 = 4323 := ⟨rfl, rfl⟩

/-- Isaiah 52:1 (Pym 70, 4602). -/
def v2_242 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .Yod],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Lamed, .Bet, .Shin, .Yod],
    [.Ayin, .Zayin, .KafFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Lamed, .Bet, .Shin, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.He, .Qof, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Yod, .Bet, .Alef],
    [.Bet, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Resh, .Lamed],
    [.Vav, .Tet, .Mem, .Alef]
  ]
theorem v2_242_pair : verseCount .Hebrew v2_242 = 70 ∧ verseTotal .Hebrew v2_242 = 4602 := ⟨rfl, rfl⟩

/-- Isaiah 52:2 (Pym 49, 4586). -/
def v2_243 : VerseOf .Hebrew := [
    [.He, .Tav, .Nun, .Ayin, .Resh, .Yod],
    [.Mem, .Ayin, .Pe, .Resh],
    [.Qof, .Vav, .Mem, .Yod],
    [.Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Tav, .Pe, .Tav, .Het, .Vav],
    [.Mem, .Vav, .Samekh, .Resh, .Yod],
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal],
    [.Shin, .Bet, .Yod, .He],
    [.Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v2_243_pair : verseCount .Hebrew v2_243 = 49 ∧ verseTotal .Hebrew v2_243 = 4586 := ⟨rfl, rfl⟩

/-- Isaiah 52:3 (Pym 32, 1809). -/
def v2_244 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Het, .Nun, .MemFinal],
    [.Nun, .Mem, .Kaf, .Resh, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Tav, .Gimel, .Alef, .Lamed, .Vav]
  ]
theorem v2_244_pair : verseCount .Hebrew v2_244 = 32 ∧ verseTotal .Hebrew v2_244 = 1809 := ⟨rfl, rfl⟩

/-- Isaiah 52:4 (Pym 51, 3370). -/
def v2_245 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Shin, .Vav, .Resh],
    [.Bet, .Alef, .Pe, .Samekh],
    [.Ayin, .Shin, .Qof, .Vav]
  ]
theorem v2_245_pair : verseCount .Hebrew v2_245 = 51 ∧ verseTotal .Hebrew v2_245 = 3370 := ⟨rfl, rfl⟩

/-- Isaiah 52:5 (Pym 64, 2855). -/
def v2_246 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .Yod],
    [.Lamed, .Yod],
    [.Pe, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Qof, .Het],
    [.Ayin, .Mem, .Yod],
    [.Het, .Nun, .MemFinal],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Yod, .He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Shin, .Mem, .Yod],
    [.Mem, .Nun, .Alef, .TsadiFinal]
  ]
theorem v2_246_pair : verseCount .Hebrew v2_246 = 64 ∧ verseTotal .Hebrew v2_246 = 2855 := ⟨rfl, rfl⟩

/-- Isaiah 52:6 (Pym 40, 1298). -/
def v2_247 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Dalet, .Ayin],
    [.Ayin, .Mem, .Yod],
    [.Shin, .Mem, .Yod],
    [.Lamed, .Kaf, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v2_247_pair : verseCount .Hebrew v2_247 = 40 ∧ verseTotal .Hebrew v2_247 = 1298 := ⟨rfl, rfl⟩

/-- Isaiah 52:7 (Pym 63, 4082). -/
def v2_248 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Nun, .Alef, .Vav, .Vav],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Mem, .Bet, .Shin, .Resh],
    [.Mem, .Shin, .Mem, .Yod, .Ayin],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Bet, .Shin, .Resh],
    [.Tet, .Vav, .Bet],
    [.Mem, .Shin, .Mem, .Yod, .Ayin],
    [.Yod, .Shin, .Vav, .Ayin, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v2_248_pair : verseCount .Hebrew v2_248 = 63 ∧ verseTotal .Hebrew v2_248 = 4082 := ⟨rfl, rfl⟩

/-- Isaiah 52:8 (Pym 48, 2174). -/
def v2_249 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Tsadi, .Pe, .Yod, .KafFinal],
    [.Nun, .Shin, .Alef, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Yod, .Het, .Dalet, .Vav],
    [.Yod, .Resh, .Nun, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.Bet, .Ayin, .Yod, .NunFinal],
    [.Yod, .Resh, .Alef, .Vav],
    [.Bet, .Shin, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v2_249_pair : verseCount .Hebrew v2_249 = 48 ∧ verseTotal .Hebrew v2_249 = 2174 := ⟨rfl, rfl⟩

/-- Isaiah 52:9 (Pym 44, 2610). -/
def v2_250 : VerseOf .Hebrew := [
    [.Pe, .Tsadi, .Het, .Vav],
    [.Resh, .Nun, .Nun, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav],
    [.Gimel, .Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_250_pair : verseCount .Hebrew v2_250 = 44 ∧ verseTotal .Hebrew v2_250 = 2610 := ⟨rfl, rfl⟩

/-- Isaiah 52:10 (Pym 55, 3786). -/
def v2_251 : VerseOf .Hebrew := [
    [.Het, .Shin, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Vav, .Ayin, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v2_251_pair : verseCount .Hebrew v2_251 = 55 ∧ verseTotal .Hebrew v2_251 = 3786 := ⟨rfl, rfl⟩

/-- Isaiah 52:11 (Pym 46, 2809). -/
def v2_252 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Resh, .Vav],
    [.Samekh, .Vav, .Resh, .Vav],
    [.Tsadi, .Alef, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Tet, .Mem, .Alef],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Ayin, .Vav],
    [.Tsadi, .Alef, .Vav],
    [.Mem, .Tav, .Vav, .Kaf, .He],
    [.He, .Bet, .Resh, .Vav],
    [.Nun, .Shin, .Alef, .Yod],
    [.Kaf, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_252_pair : verseCount .Hebrew v2_252 = 46 ∧ verseTotal .Hebrew v2_252 = 2809 := ⟨rfl, rfl⟩

/-- Isaiah 52:12 (Pym 59, 2592). -/
def v2_253 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Het, .Pe, .Zayin, .Vav, .NunFinal],
    [.Tav, .Tsadi, .Alef, .Vav],
    [.Vav, .Bet, .Mem, .Nun, .Vav, .Samekh, .He],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Kaf, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Alef, .Samekh, .Pe, .Kaf, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_253_pair : verseCount .Hebrew v2_253 = 59 ∧ verseTotal .Hebrew v2_253 = 2592 := ⟨rfl, rfl⟩

/-- Isaiah 52:13 (Pym 27, 1190). -/
def v2_254 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Shin, .Kaf, .Yod, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Resh, .Vav, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Vav, .Gimel, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v2_254_pair : verseCount .Hebrew v2_254 = 27 ∧ verseTotal .Hebrew v2_254 = 1190 := ⟨rfl, rfl⟩

/-- Isaiah 52:14 (Pym 43, 3470). -/
def v2_255 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Mem, .Shin, .Het, .Tav],
    [.Mem, .Alef, .Yod, .Shin],
    [.Mem, .Resh, .Alef, .He, .Vav],
    [.Vav, .Tav, .Alef, .Resh, .Vav],
    [.Mem, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v2_255_pair : verseCount .Hebrew v2_255 = 43 ∧ verseTotal .Hebrew v2_255 = 3470 := ⟨rfl, rfl⟩

/-- Isaiah 52:15 (Pym 64, 3737). -/
def v2_256 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Yod, .Zayin, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Qof, .Pe, .Tsadi, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Pe, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Samekh, .Pe, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Resh, .Alef, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.He, .Tav, .Bet, .Vav, .Nun, .Nun, .Vav]
  ]
theorem v2_256_pair : verseCount .Hebrew v2_256 = 64 ∧ verseTotal .Hebrew v2_256 = 3737 := ⟨rfl, rfl⟩

/-- Isaiah 53:1 (Pym 32, 2005). -/
def v2_257 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.He, .Alef, .Mem, .Yod, .NunFinal],
    [.Lamed, .Shin, .Mem, .Ayin, .Tav, .Nun, .Vav],
    [.Vav, .Zayin, .Resh, .Vav, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Nun, .Gimel, .Lamed, .Tav, .He]
  ]
theorem v2_257_pair : verseCount .Hebrew v2_257 = 32 ∧ verseTotal .Hebrew v2_257 = 2005 := ⟨rfl, rfl⟩

/-- Isaiah 53:2 (Pym 59, 3324). -/
def v2_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Kaf, .Yod, .Vav, .Nun, .Qof],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Kaf, .Shin, .Resh, .Shin],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Yod, .He],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Dalet, .Resh],
    [.Vav, .Nun, .Resh, .Alef, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Resh, .Alef, .He],
    [.Vav, .Nun, .Het, .Mem, .Dalet, .He, .Vav]
  ]
theorem v2_258_pair : verseCount .Hebrew v2_258 = 59 ∧ verseTotal .Hebrew v2_258 = 3324 := ⟨rfl, rfl⟩

/-- Isaiah 53:3 (Pym 57, 2911). -/
def v2_259 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Zayin, .He],
    [.Vav, .Het, .Dalet, .Lamed],
    [.Alef, .Yod, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Kaf, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Dalet, .Vav, .Ayin],
    [.Het, .Lamed, .Yod],
    [.Vav, .Kaf, .Mem, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Nun, .Bet, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Het, .Shin, .Bet, .Nun, .He, .Vav]
  ]
theorem v2_259_pair : verseCount .Hebrew v2_259 = 57 ∧ verseTotal .Hebrew v2_259 = 2911 := ⟨rfl, rfl⟩

/-- Isaiah 53:4 (Pym 55, 1748). -/
def v2_260 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .NunFinal],
    [.Het, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Nun, .Shin, .Alef],
    [.Vav, .Mem, .Kaf, .Alef, .Bet, .Yod, .Nun, .Vav],
    [.Samekh, .Bet, .Lamed, .MemFinal],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Het, .Shin, .Bet, .Nun, .He, .Vav],
    [.Nun, .Gimel, .Vav, .Ayin],
    [.Mem, .Kaf, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Nun, .He]
  ]
theorem v2_260_pair : verseCount .Hebrew v2_260 = 55 ∧ verseTotal .Hebrew v2_260 = 1748 := ⟨rfl, rfl⟩

/-- Isaiah 53:5 (Pym 54, 3264). -/
def v2_261 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Het, .Lamed, .Lamed],
    [.Mem, .Pe, .Shin, .Ayin, .Nun, .Vav],
    [.Mem, .Dalet, .Kaf, .Alef],
    [.Mem, .Ayin, .Vav, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Shin, .Lamed, .Vav, .Mem, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Het, .Bet, .Resh, .Tav, .Vav],
    [.Nun, .Resh, .Pe, .Alef],
    [.Lamed, .Nun, .Vav]
  ]
theorem v2_261_pair : verseCount .Hebrew v2_261 = 54 ∧ verseTotal .Hebrew v2_261 = 3264 := ⟨rfl, rfl⟩

/-- Isaiah 53:6 (Pym 47, 2411). -/
def v2_262 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Tav, .Ayin, .Yod, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Dalet, .Resh, .Kaf, .Vav],
    [.Pe, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Pe, .Gimel, .Yod, .Ayin],
    [.Bet, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Kaf, .Lamed, .Nun, .Vav]
  ]
theorem v2_262_pair : verseCount .Hebrew v2_262 = 47 ∧ verseTotal .Hebrew v2_262 = 2411 := ⟨rfl, rfl⟩

/-- Isaiah 53:7 (Pym 61, 2822). -/
def v2_263 : VerseOf .Hebrew := [
    [.Nun, .Gimel, .Shin],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Ayin, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Pe, .Tav, .Het],
    [.Pe, .Yod, .Vav],
    [.Kaf, .Shin, .He],
    [.Lamed, .Tet, .Bet, .Het],
    [.Yod, .Vav, .Bet, .Lamed],
    [.Vav, .Kaf, .Resh, .Het, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Gimel, .Zayin, .Zayin, .Yod, .He],
    [.Nun, .Alef, .Lamed, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Pe, .Tav, .Het],
    [.Pe, .Yod, .Vav]
  ]
theorem v2_263_pair : verseCount .Hebrew v2_263 = 61 ∧ verseTotal .Hebrew v2_263 = 2822 := ⟨rfl, rfl⟩

/-- Isaiah 53:8 (Pym 54, 3516). -/
def v2_264 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Tsadi, .Resh],
    [.Vav, .Mem, .Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Qof, .Het],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Vav, .Resh, .Vav],
    [.Mem, .Yod],
    [.Yod, .Shin, .Vav, .Het, .Het],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Zayin, .Resh],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Mem, .Pe, .Shin, .Ayin],
    [.Ayin, .Mem, .Yod],
    [.Nun, .Gimel, .Ayin],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_264_pair : verseCount .Hebrew v2_264 = 54 ∧ verseTotal .Hebrew v2_264 = 3516 := ⟨rfl, rfl⟩

/-- Isaiah 53:9 (Pym 48, 4274). -/
def v2_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Qof, .Bet, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Resh],
    [.Bet, .Mem, .Tav, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Lamed, .Alef],
    [.Het, .Mem, .Samekh],
    [.Ayin, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Resh, .Mem, .He],
    [.Bet, .Pe, .Yod, .Vav]
  ]
theorem v2_265_pair : verseCount .Hebrew v2_265 = 48 ∧ verseTotal .Hebrew v2_265 = 4274 := ⟨rfl, rfl⟩

/-- Isaiah 53:10 (Pym 61, 3066). -/
def v2_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Het, .Pe, .TsadiFinal],
    [.Dalet, .Kaf, .Alef, .Vav],
    [.He, .Het, .Lamed, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .MemFinal],
    [.Nun, .Pe, .Shin, .Vav],
    [.Yod, .Resh, .Alef, .He],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Pe, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Yod, .Tsadi, .Lamed, .Het]
  ]
theorem v2_266_pair : verseCount .Hebrew v2_266 = 61 ∧ verseTotal .Hebrew v2_266 = 3066 := ⟨rfl, rfl⟩

/-- Isaiah 53:11 (Pym 52, 3168). -/
def v2_267 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Mem, .Lamed],
    [.Nun, .Pe, .Shin, .Vav],
    [.Yod, .Resh, .Alef, .He],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Bet, .Dalet, .Ayin, .Tav, .Vav],
    [.Yod, .Tsadi, .Dalet, .Yod, .Qof],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Lamed, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Vav, .Nun, .Tav, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Samekh, .Bet, .Lamed]
  ]
theorem v2_267_pair : verseCount .Hebrew v2_267 = 52 ∧ verseTotal .Hebrew v2_267 = 3168 := ⟨rfl, rfl⟩

/-- Isaiah 53:12 (Pym 86, 6601). -/
def v2_268 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Het, .Lamed, .Qof],
    [.Lamed, .Vav],
    [.Bet, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Vav, .Mem, .Yod, .MemFinal],
    [.Yod, .Het, .Lamed, .Qof],
    [.Shin, .Lamed, .Lamed],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Resh, .He],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Alef, .Tav],
    [.Pe, .Shin, .Ayin, .Yod, .MemFinal],
    [.Nun, .Mem, .Nun, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Het, .Tet, .Alef],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef],
    [.Vav, .Lamed, .Pe, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Pe, .Gimel, .Yod, .Ayin]
  ]
theorem v2_268_pair : verseCount .Hebrew v2_268 = 86 ∧ verseTotal .Hebrew v2_268 = 6601 := ⟨rfl, rfl⟩

/-- Isaiah 54:1 (Pym 60, 2590). -/
def v2_269 : VerseOf .Hebrew := [
    [.Resh, .Nun, .Yod],
    [.Ayin, .Qof, .Resh, .He],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .Dalet, .He],
    [.Pe, .Tsadi, .Het, .Yod],
    [.Resh, .Nun, .He],
    [.Vav, .Tsadi, .He, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.Het, .Lamed, .He],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Vav, .Mem, .Mem, .He],
    [.Mem, .Bet, .Nun, .Yod],
    [.Bet, .Ayin, .Vav, .Lamed, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_269_pair : verseCount .Hebrew v2_269 = 60 ∧ verseTotal .Hebrew v2_269 = 2590 := ⟨rfl, rfl⟩

/-- Isaiah 54:2 (Pym 62, 4720). -/
def v2_270 : VerseOf .Hebrew := [
    [.He, .Resh, .Het, .Yod, .Bet, .Yod],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .He, .Lamed, .KafFinal],
    [.Vav, .Yod, .Resh, .Yod, .Ayin, .Vav, .Tav],
    [.Mem, .Shin, .Kaf, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Yod, .Tet, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Shin, .Kaf, .Yod],
    [.He, .Alef, .Resh, .Yod, .Kaf, .Yod],
    [.Mem, .Yod, .Tav, .Resh, .Yod, .KafFinal],
    [.Vav, .Yod, .Tav, .Dalet, .Tav, .Yod, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod]
  ]
theorem v2_270_pair : verseCount .Hebrew v2_270 = 62 ∧ verseTotal .Hebrew v2_270 = 4720 := ⟨rfl, rfl⟩

/-- Isaiah 54:3 (Pym 46, 3641). -/
def v2_271 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Tav, .Pe, .Resh, .Tsadi, .Yod],
    [.Vav, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Yod, .Resh, .Shin],
    [.Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Nun, .Shin, .Mem, .Vav, .Tav],
    [.Yod, .Vav, .Shin, .Yod, .Bet, .Vav]
  ]
theorem v2_271_pair : verseCount .Hebrew v2_271 = 46 ∧ verseTotal .Hebrew v2_271 = 3641 := ⟨rfl, rfl⟩

/-- Isaiah 54:4 (Pym 73, 6382). -/
def v2_272 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Shin, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Kaf, .Lamed, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Het, .Pe, .Yod, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Tav],
    [.Ayin, .Lamed, .Vav, .Mem, .Yod, .KafFinal],
    [.Tav, .Shin, .Kaf, .Het, .Yod],
    [.Vav, .Het, .Resh, .Pe, .Tav],
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh, .Yod],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_272_pair : verseCount .Hebrew v2_272 = 73 ∧ verseTotal .Hebrew v2_272 = 6382 := ⟨rfl, rfl⟩

/-- Isaiah 54:5 (Pym 51, 3147). -/
def v2_273 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Shin, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav],
    [.Vav, .Gimel, .Alef, .Lamed, .KafFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Qof, .Resh, .Alef]
  ]
theorem v2_273_pair : verseCount .Hebrew v2_273 = 51 ∧ verseTotal .Hebrew v2_273 = 3147 := ⟨rfl, rfl⟩

/-- Isaiah 54:6 (Pym 52, 3502). -/
def v2_274 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .He],
    [.Ayin, .Zayin, .Vav, .Bet, .He],
    [.Vav, .Ayin, .Tsadi, .Vav, .Bet, .Tav],
    [.Resh, .Vav, .Het],
    [.Qof, .Resh, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Shin, .Tav],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Mem, .Alef, .Samekh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v2_274_pair : verseCount .Hebrew v2_274 = 52 ∧ verseTotal .Hebrew v2_274 = 3502 := ⟨rfl, rfl⟩

/-- Isaiah 54:7 (Pym 30, 1549). -/
def v2_275 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Gimel, .Ayin],
    [.Qof, .Tet, .NunFinal],
    [.Ayin, .Zayin, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Bet, .Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Qof, .Bet, .Tsadi, .KafFinal]
  ]
theorem v2_275_pair : verseCount .Hebrew v2_275 = 30 ∧ verseTotal .Hebrew v2_275 = 1549 := ⟨rfl, rfl⟩

/-- Isaiah 54:8 (Pym 48, 3555). -/
def v2_276 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Tsadi, .PeFinal],
    [.Qof, .Tsadi, .PeFinal],
    [.He, .Samekh, .Tav, .Resh, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Resh, .Gimel, .Ayin],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Bet, .Het, .Samekh, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Resh, .Het, .Mem, .Tav, .Yod, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Gimel, .Alef, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_276_pair : verseCount .Hebrew v2_276 = 48 ∧ verseTotal .Hebrew v2_276 = 3555 := ⟨rfl, rfl⟩

/-- Isaiah 54:9 (Pym 60, 4498). -/
def v2_277 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Nun, .Het],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Mem, .Yod],
    [.Nun, .Het],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .NunFinal],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Mem, .Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Mem, .Gimel, .Ayin, .Resh],
    [.Bet, .KafFinal]
  ]
theorem v2_277_pair : verseCount .Hebrew v2_277 = 60 ∧ verseTotal .Hebrew v2_277 = 4498 := ⟨rfl, rfl⟩

/-- Isaiah 54:10 (Pym 68, 4655). -/
def v2_278 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Yod, .Mem, .Vav, .Shin, .Vav],
    [.Vav, .He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tet, .Nun, .He],
    [.Vav, .Het, .Samekh, .Dalet, .Yod],
    [.Mem, .Alef, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Shin],
    [.Vav, .Bet, .Resh, .Yod, .Tav],
    [.Shin, .Lamed, .Vav, .Mem, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tet],
    [.Alef, .Mem, .Resh],
    [.Mem, .Resh, .Het, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_278_pair : verseCount .Hebrew v2_278 = 68 ∧ verseTotal .Hebrew v2_278 = 4655 := ⟨rfl, rfl⟩

/-- Isaiah 54:11 (Pym 49, 2190). -/
def v2_279 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Yod, .He],
    [.Samekh, .Ayin, .Resh, .He],
    [.Lamed, .Alef],
    [.Nun, .Het, .Mem, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Resh, .Bet, .Yod, .TsadiFinal],
    [.Bet, .Pe, .Vav, .KafFinal],
    [.Alef, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Samekh, .Dalet, .Tav, .Yod, .KafFinal],
    [.Bet, .Samekh, .Pe, .Yod, .Resh, .Yod, .MemFinal]
  ]
theorem v2_279_pair : verseCount .Hebrew v2_279 = 49 ∧ verseTotal .Hebrew v2_279 = 2190 := ⟨rfl, rfl⟩

/-- Isaiah 54:12 (Pym 46, 3074). -/
def v2_280 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Kaf, .Dalet, .Kaf, .Dalet],
    [.Shin, .Mem, .Shin, .Tav, .Yod, .KafFinal],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef, .Bet, .Nun, .Yod],
    [.Alef, .Qof, .Dalet, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Bet, .Nun, .Yod],
    [.Het, .Pe, .TsadiFinal]
  ]
theorem v2_280_pair : verseCount .Hebrew v2_280 = 46 ∧ verseTotal .Hebrew v2_280 = 3074 := ⟨rfl, rfl⟩

/-- Isaiah 54:13 (Pym 27, 920). -/
def v2_281 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Lamed, .Mem, .Vav, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Resh, .Bet],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod, .KafFinal]
  ]
theorem v2_281_pair : verseCount .Hebrew v2_281 = 27 ∧ verseTotal .Hebrew v2_281 = 920 := ⟨rfl, rfl⟩

/-- Isaiah 54:14 (Pym 46, 3570). -/
def v2_282 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Dalet, .Qof, .He],
    [.Tav, .Kaf, .Vav, .Nun, .Nun, .Yod],
    [.Resh, .Het, .Qof, .Yod],
    [.Mem, .Ayin, .Shin, .Qof],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Vav, .Mem, .Mem, .Het, .Tav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v2_282_pair : verseCount .Hebrew v2_282 = 46 ∧ verseTotal .Hebrew v2_282 = 3570 := ⟨rfl, rfl⟩

/-- Isaiah 54:15 (Pym 32, 2011). -/
def v2_283 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Gimel, .Vav, .Resh],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Alef, .Pe, .Samekh],
    [.Mem, .Alef, .Vav, .Tav, .Yod],
    [.Mem, .Yod],
    [.Gimel, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .Pe, .Vav, .Lamed]
  ]
theorem v2_283_pair : verseCount .Hebrew v2_283 = 32 ∧ verseTotal .Hebrew v2_283 = 2011 := ⟨rfl, rfl⟩

/-- Isaiah 54:16 (Pym 57, 4018). -/
def v2_284 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Resh, .Alef, .Tav, .Yod],
    [.Het, .Resh, .Shin],
    [.Nun, .Pe, .Het],
    [.Bet, .Alef, .Shin],
    [.Pe, .Het, .MemFinal],
    [.Vav, .Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Kaf, .Lamed, .Yod],
    [.Lamed, .Mem, .Ayin, .Shin, .He, .Vav],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Resh, .Alef, .Tav, .Yod],
    [.Mem, .Shin, .Het, .Yod, .Tav],
    [.Lamed, .Het, .Bet, .Lamed]
  ]
theorem v2_284_pair : verseCount .Hebrew v2_284 = 57 ∧ verseTotal .Hebrew v2_284 = 4018 := ⟨rfl, rfl⟩

/-- Isaiah 54:17 (Pym 76, 5789). -/
def v2_285 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Lamed, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Tav, .Resh, .Shin, .Yod, .Ayin, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_285_pair : verseCount .Hebrew v2_285 = 76 ∧ verseTotal .Hebrew v2_285 = 5789 := ⟨rfl, rfl⟩

/-- Isaiah 55:1 (Pym 70, 2957). -/
def v2_286 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Kaf, .Lamed],
    [.Tsadi, .Mem, .Alef],
    [.Lamed, .Kaf, .Vav],
    [.Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Kaf, .Vav],
    [.Shin, .Bet, .Resh, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Shin, .Bet, .Resh, .Vav],
    [.Bet, .Lamed, .Vav, .Alef],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Lamed, .Vav, .Alef],
    [.Mem, .Het, .Yod, .Resh],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Het, .Lamed, .Bet]
  ]
theorem v2_286_pair : verseCount .Hebrew v2_286 = 70 ∧ verseTotal .Hebrew v2_286 = 2957 := ⟨rfl, rfl⟩

/-- Isaiah 55:2 (Pym 68, 4521). -/
def v2_287 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Shin, .Qof, .Lamed, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Bet, .Lamed, .Vav, .Alef],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Ayin, .Kaf, .MemFinal],
    [.Bet, .Lamed, .Vav, .Alef],
    [.Lamed, .Shin, .Bet, .Ayin, .He],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Tet, .Vav, .Bet],
    [.Vav, .Tav, .Tav, .Ayin, .Nun, .Gimel],
    [.Bet, .Dalet, .Shin, .NunFinal],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal]
  ]
theorem v2_287_pair : verseCount .Hebrew v2_287 = 68 ∧ verseTotal .Hebrew v2_287 = 4521 := ⟨rfl, rfl⟩

/-- Isaiah 55:3 (Pym 59, 3343). -/
def v2_288 : VerseOf .Hebrew := [
    [.He, .Tet, .Vav],
    [.Alef, .Zayin, .Nun, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Tav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Vav, .Alef, .Kaf, .Resh, .Tav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.He, .Nun, .Alef, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v2_288_pair : verseCount .Hebrew v2_288 = 59 ∧ verseTotal .Hebrew v2_288 = 3343 := ⟨rfl, rfl⟩

/-- Isaiah 55:4 (Pym 29, 1457). -/
def v2_289 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Alef, .Vav, .Mem, .Yod, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod, .Vav],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Vav, .Mem, .Tsadi, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v2_289_pair : verseCount .Hebrew v2_289 = 29 ∧ verseTotal .Hebrew v2_289 = 1457 := ⟨rfl, rfl⟩

/-- Isaiah 55:5 (Pym 64, 3419). -/
def v2_290 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Gimel, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Ayin],
    [.Tav, .Qof, .Resh, .Alef],
    [.Vav, .Gimel, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .KafFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Resh, .Vav, .Tsadi, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Lamed, .Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Pe, .Alef, .Resh, .KafFinal]
  ]
theorem v2_290_pair : verseCount .Hebrew v2_290 = 64 ∧ verseTotal .Hebrew v2_290 = 3419 := ⟨rfl, rfl⟩

/-- Isaiah 55:6 (Pym 29, 1729). -/
def v2_291 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Shin, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Mem, .Tsadi, .Alef, .Vav],
    [.Qof, .Resh, .Alef, .He, .Vav],
    [.Bet, .He, .Yod, .Vav, .Tav, .Vav],
    [.Qof, .Resh, .Vav, .Bet]
  ]
theorem v2_291_pair : verseCount .Hebrew v2_291 = 29 ∧ verseTotal .Hebrew v2_291 = 1729 := ⟨rfl, rfl⟩

/-- Isaiah 55:7 (Pym 62, 3199). -/
def v2_292 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Zayin, .Bet],
    [.Resh, .Shin, .Ayin],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Vav, .NunFinal],
    [.Mem, .Het, .Shin, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Het, .Mem, .He, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Bet, .He],
    [.Lamed, .Samekh, .Lamed, .Vav, .Het]
  ]
theorem v2_292_pair : verseCount .Hebrew v2_292 = 62 ∧ verseTotal .Hebrew v2_292 = 3199 := ⟨rfl, rfl⟩

/-- Isaiah 55:8 (Pym 40, 2335). -/
def v2_293 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav, .Yod],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_293_pair : verseCount .Hebrew v2_293 = 40 ∧ verseTotal .Hebrew v2_293 = 2335 := ⟨rfl, rfl⟩

/-- Isaiah 55:9 (Pym 47, 3047). -/
def v2_294 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Bet, .He, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .NunFinal],
    [.Gimel, .Bet, .He, .Vav],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Het, .Shin, .Bet, .Tav, .Yod],
    [.Mem, .Mem, .Het, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_294_pair : verseCount .Hebrew v2_294 = 47 ∧ verseTotal .Hebrew v2_294 = 3047 := ⟨rfl, rfl⟩

/-- Isaiah 55:10 (Pym 82, 5111). -/
def v2_295 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet],
    [.He, .Gimel, .Shin, .MemFinal],
    [.Vav, .He, .Shin, .Lamed, .Gimel],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Resh, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Vav, .Lamed, .Yod, .Dalet, .He],
    [.Vav, .He, .Tsadi, .Mem, .Yod, .Het, .He],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Zayin, .Resh, .Ayin],
    [.Lamed, .Zayin, .Resh, .Ayin],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed]
  ]
theorem v2_295_pair : verseCount .Hebrew v2_295 = 82 ∧ verseTotal .Hebrew v2_295 = 5111 := ⟨rfl, rfl⟩

/-- Isaiah 55:11 (Pym 64, 5128). -/
def v2_296 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Pe, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod],
    [.Resh, .Yod, .Qof, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .Vav]
  ]
theorem v2_296_pair : verseCount .Hebrew v2_296 = 64 ∧ verseTotal .Hebrew v2_296 = 5128 := ⟨rfl, rfl⟩

/-- Isaiah 55:12 (Pym 66, 3896). -/
def v2_297 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Tav, .Tsadi, .Alef, .Vav],
    [.Vav, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Tav, .Vav, .Bet, .Lamed, .Vav, .NunFinal],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Yod, .Pe, .Tsadi, .Het, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Resh, .Nun, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Yod, .Mem, .Het, .Alef, .Vav],
    [.Kaf, .PeFinal]
  ]
theorem v2_297_pair : verseCount .Hebrew v2_297 = 66 ∧ verseTotal .Hebrew v2_297 = 3896 := ⟨rfl, rfl⟩

/-- Isaiah 55:13 (Pym 58, 4779). -/
def v2_298 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.He, .Nun, .Ayin, .Tsadi, .Vav, .TsadiFinal],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .Resh, .Vav, .Shin],
    [.Tav, .Het, .Tav],
    [.He, .Samekh, .Resh, .Pe, .Dalet],
    [.Yod, .Ayin, .Lamed, .He],
    [.He, .Dalet, .Samekh],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .MemFinal],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav]
  ]
theorem v2_298_pair : verseCount .Hebrew v2_298 = 58 ∧ verseTotal .Hebrew v2_298 = 4779 := ⟨rfl, rfl⟩

/-- Isaiah 56:1 (Pym 54, 4110). -/
def v2_299 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Resh, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet, .He],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Yod],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Lamed, .He, .Gimel, .Lamed, .Vav, .Tav]
  ]
theorem v2_299_pair : verseCount .Hebrew v2_299 = 54 ∧ verseTotal .Hebrew v2_299 = 4110 := ⟨rfl, rfl⟩

/-- Isaiah 56:2 (Pym 55, 4964). -/
def v2_300 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Nun, .Vav, .Shin],
    [.Yod, .Ayin, .Shin, .He],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .He],
    [.Shin, .Mem, .Resh],
    [.Shin, .Bet, .Tav],
    [.Mem, .Het, .Lamed, .Lamed, .Vav],
    [.Vav, .Shin, .Mem, .Resh],
    [.Yod, .Dalet, .Vav],
    [.Mem, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Ayin]
  ]
theorem v2_300_pair : verseCount .Hebrew v2_300 = 55 ∧ verseTotal .Hebrew v2_300 = 4964 := ⟨rfl, rfl⟩

/-- Isaiah 56:3 (Pym 71, 2689). -/
def v2_301 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Yod, .Alef, .Mem, .Resh],
    [.Bet, .NunFinal],
    [.He, .Nun, .Kaf, .Resh],
    [.He, .Nun, .Lamed, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Bet, .Dalet, .Lamed],
    [.Yod, .Bet, .Dalet, .Yod, .Lamed, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Samekh, .Resh, .Yod, .Samekh],
    [.He, .NunFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .TsadiFinal],
    [.Yod, .Bet, .Shin]
  ]
theorem v2_301_pair : verseCount .Hebrew v2_301 = 71 ∧ verseTotal .Hebrew v2_301 = 2689 := ⟨rfl, rfl⟩

/-- Isaiah 56:4 (Pym 62, 5466). -/
def v2_302 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .Tav, .Yod],
    [.Vav, .Bet, .Het, .Resh, .Vav],
    [.Bet, .Alef, .Shin, .Resh],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Vav, .Mem, .Het, .Zayin, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Bet, .Resh, .Yod, .Tav, .Yod]
  ]
theorem v2_302_pair : verseCount .Hebrew v2_302 = 62 ∧ verseTotal .Hebrew v2_302 = 5466 := ⟨rfl, rfl⟩

/-- Isaiah 56:5 (Pym 59, 4995). -/
def v2_303 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav, .Yod],
    [.Vav, .Bet, .Het, .Vav, .Mem, .Tav, .Yod],
    [.Yod, .Dalet],
    [.Vav, .Shin, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Mem, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Bet, .Nun, .Vav, .Tav],
    [.Shin, .MemFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav]
  ]
theorem v2_303_pair : verseCount .Hebrew v2_303 = 59 ∧ verseTotal .Hebrew v2_303 = 4995 := ⟨rfl, rfl⟩

/-- Isaiah 56:6 (Pym 79, 5256). -/
def v2_304 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.He, .Nun, .Kaf, .Resh],
    [.He, .Nun, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Resh, .Tav, .Vav],
    [.Vav, .Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .Resh],
    [.Shin, .Bet, .Tav],
    [.Mem, .Het, .Lamed, .Lamed, .Vav],
    [.Vav, .Mem, .Het, .Zayin, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Bet, .Resh, .Yod, .Tav, .Yod]
  ]
theorem v2_304_pair : verseCount .Hebrew v2_304 = 79 ∧ verseTotal .Hebrew v2_304 = 5256 := ⟨rfl, rfl⟩

/-- Isaiah 56:7 (Pym 84, 6385). -/
def v2_305 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Vav, .Shin, .Mem, .Het, .Tav, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Ayin, .Vav, .Lamed, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Zayin, .Bet, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Tav],
    [.Tav, .Pe, .Lamed, .He],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v2_305_pair : verseCount .Hebrew v2_305 = 84 ∧ verseTotal .Hebrew v2_305 = 6385 := ⟨rfl, rfl⟩

/-- Isaiah 56:8 (Pym 42, 1704). -/
def v2_306 : VerseOf .Hebrew := [
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Bet, .TsadiFinal],
    [.Nun, .Dalet, .Het, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Qof, .Bet, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Nun, .Qof, .Bet, .Tsadi, .Yod, .Vav]
  ]
theorem v2_306_pair : verseCount .Hebrew v2_306 = 42 ∧ verseTotal .Hebrew v2_306 = 1704 := ⟨rfl, rfl⟩

/-- Isaiah 56:9 (Pym 27, 2042). -/
def v2_307 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav, .Vav],
    [.Shin, .Dalet, .Yod],
    [.Alef, .Tav, .Yod, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav, .Vav],
    [.Bet, .Yod, .Ayin, .Resh]
  ]
theorem v2_307_pair : verseCount .Hebrew v2_307 = 27 ∧ verseTotal .Hebrew v2_307 = 2042 := ⟨rfl, rfl⟩

/-- Isaiah 56:10 (Pym 58, 1797). -/
def v2_308 : VerseOf .Hebrew := [
    [.Tsadi, .Pe, .Vav],
    [.Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed, .MemFinal],
    [.Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .Nun, .Bet, .Het],
    [.He, .Zayin, .Yod, .MemFinal],
    [.Shin, .Kaf, .Bet, .Yod, .MemFinal],
    [.Alef, .He, .Bet, .Yod],
    [.Lamed, .Nun, .Vav, .MemFinal]
  ]
theorem v2_308_pair : verseCount .Hebrew v2_308 = 58 ∧ verseTotal .Hebrew v2_308 = 1797 := ⟨rfl, rfl⟩

/-- Isaiah 56:11 (Pym 65, 2962). -/
def v2_309 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Yod],
    [.Nun, .Pe, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .He, .Mem, .He],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.He, .Bet, .Yod, .NunFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Kaf, .MemFinal],
    [.Pe, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Tsadi, .Ayin, .Vav],
    [.Mem, .Qof, .Tsadi, .He, .Vav]
  ]
theorem v2_309_pair : verseCount .Hebrew v2_309 = 65 ∧ verseTotal .Hebrew v2_309 = 2962 := ⟨rfl, rfl⟩

/-- Isaiah 56:12 (Pym 43, 2305). -/
def v2_310 : VerseOf .Hebrew := [
    [.Alef, .Tav, .Yod, .Vav],
    [.Alef, .Qof, .Het, .He],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Nun, .Samekh, .Bet, .Alef, .He],
    [.Shin, .Kaf, .Resh],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Zayin, .He],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Het, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .Tav, .Resh],
    [.Mem, .Alef, .Dalet]
  ]
theorem v2_310_pair : verseCount .Hebrew v2_310 = 43 ∧ verseTotal .Hebrew v2_310 = 2305 := ⟨rfl, rfl⟩

/-- Isaiah 57:1 (Pym 62, 2801). -/
def v2_311 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Bet, .Dalet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Nun, .Alef, .Samekh, .Pe, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .NunFinal],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Resh, .Ayin, .He],
    [.Nun, .Alef, .Samekh, .PeFinal],
    [.He, .Tsadi, .Dalet, .Yod, .Qof]
  ]
theorem v2_311_pair : verseCount .Hebrew v2_311 = 62 ∧ verseTotal .Hebrew v2_311 = 2801 := ⟨rfl, rfl⟩

/-- Isaiah 57:2 (Pym 29, 1522). -/
def v2_312 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Vav, .Alef],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .Nun, .Vav, .Het, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Vav, .Tav, .MemFinal],
    [.He, .Lamed, .KafFinal],
    [.Nun, .Kaf, .Het, .Vav]
  ]
theorem v2_312_pair : verseCount .Hebrew v2_312 = 29 ∧ verseTotal .Hebrew v2_312 = 1522 := ⟨rfl, rfl⟩

/-- Isaiah 57:3 (Pym 30, 1968). -/
def v2_313 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Qof, .Resh, .Bet, .Vav],
    [.He, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Nun, .Nun, .He],
    [.Zayin, .Resh, .Ayin],
    [.Mem, .Nun, .Alef, .PeFinal],
    [.Vav, .Tav, .Zayin, .Nun, .He]
  ]
theorem v2_313_pair : verseCount .Hebrew v2_313 = 30 ∧ verseTotal .Hebrew v2_313 = 1968 := ⟨rfl, rfl⟩

/-- Isaiah 57:4 (Pym 52, 4827). -/
def v2_314 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Tav, .Tav, .Ayin, .Nun, .Gimel, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Tav, .Resh, .Het, .Yod, .Bet, .Vav],
    [.Pe, .He],
    [.Tav, .Alef, .Resh, .Yod, .Kaf, .Vav],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Lamed, .Dalet, .Yod],
    [.Pe, .Shin, .Ayin],
    [.Zayin, .Resh, .Ayin],
    [.Shin, .Qof, .Resh]
  ]
theorem v2_314_pair : verseCount .Hebrew v2_314 = 52 ∧ verseTotal .Hebrew v2_314 = 4827 := ⟨rfl, rfl⟩

/-- Isaiah 57:5 (Pym 51, 3433). -/
def v2_315 : VerseOf .Hebrew := [
    [.He, .Nun, .Het, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Lamed, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Shin, .Het, .Tet, .Yod],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Samekh, .Ayin, .Pe, .Yod],
    [.He, .Samekh, .Lamed, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_315_pair : verseCount .Hebrew v2_315 = 51 ∧ verseTotal .Hebrew v2_315 = 3433 := ⟨rfl, rfl⟩

/-- Isaiah 57:6 (Pym 52, 2651). -/
def v2_316 : VerseOf .Hebrew := [
    [.Bet, .Het, .Lamed, .Qof, .Yod],
    [.Nun, .Het, .Lamed],
    [.Het, .Lamed, .Qof, .KafFinal],
    [.He, .MemFinal],
    [.He, .MemFinal],
    [.Gimel, .Vav, .Resh, .Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Pe, .Kaf, .Tav],
    [.Nun, .Samekh, .KafFinal],
    [.He, .Ayin, .Lamed, .Yod, .Tav],
    [.Mem, .Nun, .Het, .He],
    [.He, .Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Alef, .Nun, .Het, .MemFinal]
  ]
theorem v2_316_pair : verseCount .Hebrew v2_316 = 52 ∧ verseTotal .Hebrew v2_316 = 2651 := ⟨rfl, rfl⟩

/-- Isaiah 57:7 (Pym 34, 2751). -/
def v2_317 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Gimel, .Bet, .He],
    [.Vav, .Nun, .Shin, .Alef],
    [.Shin, .Mem, .Tav],
    [.Mem, .Shin, .Kaf, .Bet, .KafFinal],
    [.Gimel, .MemFinal],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Zayin, .Bet, .Het]
  ]
theorem v2_317_pair : verseCount .Hebrew v2_317 = 34 ∧ verseTotal .Hebrew v2_317 = 2751 := ⟨rfl, rfl⟩

/-- Isaiah 57:8 (Pym 74, 6620). -/
def v2_318 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.He, .Dalet, .Lamed, .Tav],
    [.Vav, .He, .Mem, .Zayin, .Vav, .Zayin, .He],
    [.Shin, .Mem, .Tav],
    [.Zayin, .Kaf, .Resh, .Vav, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Tav, .Yod],
    [.Gimel, .Lamed, .Yod, .Tav],
    [.Vav, .Tav, .Ayin, .Lamed, .Yod],
    [.He, .Resh, .Het, .Bet, .Tav],
    [.Mem, .Shin, .Kaf, .Bet, .KafFinal],
    [.Vav, .Tav, .Kaf, .Resh, .Tav],
    [.Lamed, .KafFinal],
    [.Mem, .He, .MemFinal],
    [.Alef, .He, .Bet, .Tav],
    [.Mem, .Shin, .Kaf, .Bet, .MemFinal],
    [.Yod, .Dalet],
    [.Het, .Zayin, .Yod, .Tav]
  ]
theorem v2_318_pair : verseCount .Hebrew v2_318 = 74 ∧ verseTotal .Hebrew v2_318 = 6620 := ⟨rfl, rfl⟩

/-- Isaiah 57:9 (Pym 52, 5127). -/
def v2_319 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Resh, .Yod],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Vav, .Tav, .Resh, .Bet, .Yod],
    [.Resh, .Qof, .Het, .Yod, .KafFinal],
    [.Vav, .Tav, .Shin, .Lamed, .Het, .Yod],
    [.Tsadi, .Resh, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Mem, .Resh, .Het, .Qof],
    [.Vav, .Tav, .Shin, .Pe, .Yod, .Lamed, .Yod],
    [.Ayin, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v2_319_pair : verseCount .Hebrew v2_319 = 52 ∧ verseTotal .Hebrew v2_319 = 5127 := ⟨rfl, rfl⟩

/-- Isaiah 57:10 (Pym 41, 3592). -/
def v2_320 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Yod, .Gimel, .Ayin, .Tav],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Tav],
    [.Nun, .Vav, .Alef, .Shin],
    [.Het, .Yod, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Mem, .Tsadi, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Het, .Lamed, .Yod, .Tav]
  ]
theorem v2_320_pair : verseCount .Hebrew v2_320 = 41 ∧ verseTotal .Hebrew v2_320 = 3592 := ⟨rfl, rfl⟩

/-- Isaiah 57:11 (Pym 70, 5676). -/
def v2_321 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod],
    [.Dalet, .Alef, .Gimel, .Tav],
    [.Vav, .Tav, .Yod, .Resh, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Kaf, .Zayin, .Bet, .Yod],
    [.Vav, .Alef, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Tav],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .KafFinal],
    [.He, .Lamed, .Alef],
    [.Alef, .Nun, .Yod],
    [.Mem, .Het, .Shin, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Yod]
  ]
theorem v2_321_pair : verseCount .Hebrew v2_321 = 70 ∧ verseTotal .Hebrew v2_321 = 5676 := ⟨rfl, rfl⟩

/-- Isaiah 57:12 (Pym 30, 1729). -/
def v2_322 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed, .Vav, .KafFinal]
  ]
theorem v2_322_pair : verseCount .Hebrew v2_322 = 30 ∧ verseTotal .Hebrew v2_322 = 1729 := ⟨rfl, rfl⟩

/-- Isaiah 57:13 (Pym 60, 3400). -/
def v2_323 : VerseOf .Hebrew := [
    [.Bet, .Zayin, .Ayin, .Qof, .KafFinal],
    [.Yod, .Tsadi, .Yod, .Lamed, .KafFinal],
    [.Qof, .Bet, .Vav, .Tsadi, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Shin, .Alef],
    [.Resh, .Vav, .Het],
    [.Yod, .Qof, .Het],
    [.He, .Bet, .Lamed],
    [.Vav, .He, .Het, .Vav, .Samekh, .He],
    [.Bet, .Yod],
    [.Yod, .Nun, .Het, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Yod, .Resh, .Shin],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod]
  ]
theorem v2_323_pair : verseCount .Hebrew v2_323 = 60 ∧ verseTotal .Hebrew v2_323 = 3400 := ⟨rfl, rfl⟩

/-- Isaiah 57:14 (Pym 33, 1840). -/
def v2_324 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Samekh, .Lamed, .Vav],
    [.Samekh, .Lamed, .Vav],
    [.Pe, .Nun, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Resh, .Yod, .Mem, .Vav],
    [.Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Mem, .Yod]
  ]
theorem v2_324_pair : verseCount .Hebrew v2_324 = 33 ∧ verseTotal .Hebrew v2_324 = 1840 := ⟨rfl, rfl⟩

/-- Isaiah 57:15 (Pym 82, 5995). -/
def v2_325 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Resh, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Shin, .Kaf, .NunFinal],
    [.Ayin, .Dalet],
    [.Vav, .Qof, .Dalet, .Vav, .Shin],
    [.Shin, .Mem, .Vav],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Vav, .Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Shin, .Kaf, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Kaf, .Alef],
    [.Vav, .Shin, .Pe, .Lamed],
    [.Resh, .Vav, .Het],
    [.Lamed, .He, .Het, .Yod, .Vav, .Tav],
    [.Resh, .Vav, .Het],
    [.Shin, .Pe, .Lamed, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .Het, .Yod, .Vav, .Tav],
    [.Lamed, .Bet],
    [.Nun, .Dalet, .Kaf, .Alef, .Yod, .MemFinal]
  ]
theorem v2_325_pair : verseCount .Hebrew v2_325 = 82 ∧ verseTotal .Hebrew v2_325 = 5995 := ⟨rfl, rfl⟩

/-- Isaiah 57:16 (Pym 54, 3224). -/
def v2_326 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Resh, .Yod, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Alef, .Qof, .Tsadi, .Vav, .PeFinal],
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Ayin, .Tet, .Vav, .PeFinal],
    [.Vav, .Nun, .Shin, .Mem, .Vav, .Tav],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Yod]
  ]
theorem v2_326_pair : verseCount .Hebrew v2_326 = 54 ∧ verseTotal .Hebrew v2_326 = 3224 := ⟨rfl, rfl⟩

/-- Isaiah 57:17 (Pym 42, 2596). -/
def v2_327 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Vav, .NunFinal],
    [.Bet, .Tsadi, .Ayin, .Vav],
    [.Qof, .Tsadi, .Pe, .Tav, .Yod],
    [.Vav, .Alef, .Kaf, .He, .Vav],
    [.He, .Samekh, .Tav, .Resh],
    [.Vav, .Alef, .Qof, .Tsadi, .PeFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Vav, .Bet, .Bet],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Bet, .Vav]
  ]
theorem v2_327_pair : verseCount .Hebrew v2_327 = 42 ∧ verseTotal .Hebrew v2_327 = 2596 := ⟨rfl, rfl⟩

/-- Isaiah 57:18 (Pym 42, 1882). -/
def v2_328 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Resh, .Pe, .Alef, .He, .Vav],
    [.Vav, .Alef, .Nun, .Het, .He, .Vav],
    [.Vav, .Alef, .Shin, .Lamed, .MemFinal],
    [.Nun, .Het, .Mem, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef, .Bet, .Lamed, .Yod, .Vav]
  ]
theorem v2_328_pair : verseCount .Hebrew v2_328 = 42 ∧ verseTotal .Hebrew v2_328 = 1882 := ⟨rfl, rfl⟩

/-- Isaiah 57:19 (Pym 45, 3507). -/
def v2_329 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Resh, .Alef],
    [.Nun, .Vav, .Bet],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Lamed, .Qof, .Resh, .Vav, .Bet],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Resh, .Pe, .Alef, .Tav, .Yod, .Vav]
  ]
theorem v2_329_pair : verseCount .Hebrew v2_329 = 45 ∧ verseTotal .Hebrew v2_329 = 3507 := ⟨rfl, rfl⟩

/-- Isaiah 57:20 (Pym 44, 3040). -/
def v2_330 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Yod, .MemFinal],
    [.Nun, .Gimel, .Resh, .Shin],
    [.Kaf, .Yod],
    [.He, .Shin, .Qof, .Tet],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Vav, .Yod, .Gimel, .Resh, .Shin, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .Vav],
    [.Resh, .Pe, .Shin],
    [.Vav, .Tet, .Yod, .Tet]
  ]
theorem v2_330_pair : verseCount .Hebrew v2_330 = 44 ∧ verseTotal .Hebrew v2_330 = 3040 := ⟨rfl, rfl⟩

/-- Isaiah 57:21 (Pym 20, 1374). -/
def v2_331 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Resh, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_331_pair : verseCount .Hebrew v2_331 = 20 ∧ verseTotal .Hebrew v2_331 = 1374 := ⟨rfl, rfl⟩

/-- Isaiah 58:1 (Pym 52, 4074). -/
def v2_332 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef],
    [.Bet, .Gimel, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Shin, .KafFinal],
    [.Kaf, .Shin, .Vav, .Pe, .Resh],
    [.He, .Resh, .MemFinal],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Vav, .He, .Gimel, .Dalet],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.Pe, .Shin, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Het, .Tet, .Alef, .Tav, .MemFinal]
  ]
theorem v2_332_pair : verseCount .Hebrew v2_332 = 52 ∧ verseTotal .Hebrew v2_332 = 4074 := ⟨rfl, rfl⟩

/-- Isaiah 58:2 (Pym 90, 5846). -/
def v2_333 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Tav, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Dalet, .Resh, .Shin, .Vav, .NunFinal],
    [.Vav, .Dalet, .Ayin, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Yod, .Het, .Pe, .Tsadi, .Vav, .NunFinal],
    [.Kaf, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Ayin, .Shin, .He],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet],
    [.Yod, .Shin, .Alef, .Lamed, .Vav, .Nun, .Yod],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Qof, .Resh, .Bet, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Het, .Pe, .Tsadi, .Vav, .NunFinal]
  ]
theorem v2_333_pair : verseCount .Hebrew v2_333 = 90 ∧ verseTotal .Hebrew v2_333 = 5846 := ⟨rfl, rfl⟩

/-- Isaiah 58:3 (Pym 62, 4157). -/
def v2_334 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tsadi, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Tav],
    [.Ayin, .Nun, .Yod, .Nun, .Vav],
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Dalet, .Ayin],
    [.He, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Mem, .Kaf, .MemFinal],
    [.Tav, .Mem, .Tsadi, .Alef, .Vav],
    [.Het, .Pe, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Tsadi, .Bet, .Yod, .Kaf, .MemFinal],
    [.Tav, .Nun, .Gimel, .Shin, .Vav]
  ]
theorem v2_334_pair : verseCount .Hebrew v2_334 = 62 ∧ verseTotal .Hebrew v2_334 = 4157 := ⟨rfl, rfl⟩

/-- Isaiah 58:4 (Pym 56, 3891). -/
def v2_335 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Lamed, .Resh, .Yod, .Bet],
    [.Vav, .Mem, .Tsadi, .He],
    [.Tav, .Tsadi, .Vav, .Mem, .Vav],
    [.Vav, .Lamed, .He, .Kaf, .Vav, .Tav],
    [.Bet, .Alef, .Gimel, .Resh, .PeFinal],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Vav, .Mem, .Vav],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Ayin],
    [.Bet, .Mem, .Resh, .Vav, .MemFinal],
    [.Qof, .Vav, .Lamed, .Kaf, .MemFinal]
  ]
theorem v2_335_pair : verseCount .Hebrew v2_335 = 56 ∧ verseTotal .Hebrew v2_335 = 3891 := ⟨rfl, rfl⟩

/-- Isaiah 58:5 (Pym 79, 4465). -/
def v2_336 : VerseOf .Hebrew := [
    [.He, .Kaf, .Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Tsadi, .Vav, .MemFinal],
    [.Alef, .Bet, .Het, .Resh, .He, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Ayin, .Nun, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Nun, .Pe, .Shin, .Vav],
    [.He, .Lamed, .Kaf, .PeFinal],
    [.Kaf, .Alef, .Gimel, .Mem, .NunFinal],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Shin, .Qof],
    [.Vav, .Alef, .Pe, .Resh],
    [.Yod, .Tsadi, .Yod, .Ayin],
    [.He, .Lamed, .Zayin, .He],
    [.Tav, .Qof, .Resh, .Alef],
    [.Tsadi, .Vav, .MemFinal],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_336_pair : verseCount .Hebrew v2_336 = 79 ∧ verseTotal .Hebrew v2_336 = 4465 := ⟨rfl, rfl⟩

/-- Isaiah 58:6 (Pym 66, 5545). -/
def v2_337 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Zayin, .He],
    [.Tsadi, .Vav, .MemFinal],
    [.Alef, .Bet, .Het, .Resh, .He, .Vav],
    [.Pe, .Tav, .Het],
    [.Het, .Resh, .Tsadi, .Bet, .Vav, .Tav],
    [.Resh, .Shin, .Ayin],
    [.He, .Tav, .Resh],
    [.Alef, .Gimel, .Dalet, .Vav, .Tav],
    [.Mem, .Vav, .Tet, .He],
    [.Vav, .Shin, .Lamed, .Het],
    [.Resh, .Tsadi, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Het, .Pe, .Shin, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Vav, .Tet, .He],
    [.Tav, .Nun, .Tav, .Qof, .Vav]
  ]
theorem v2_337_pair : verseCount .Hebrew v2_337 = 66 ∧ verseTotal .Hebrew v2_337 = 5545 := ⟨rfl, rfl⟩

/-- Isaiah 58:7 (Pym 62, 5080). -/
def v2_338 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Pe, .Resh, .Samekh],
    [.Lamed, .Resh, .Ayin, .Bet],
    [.Lamed, .Het, .Mem, .KafFinal],
    [.Vav, .Ayin, .Nun, .Yod, .Yod, .MemFinal],
    [.Mem, .Resh, .Vav, .Dalet, .Yod, .MemFinal],
    [.Tav, .Bet, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Tav, .Resh, .Alef, .He],
    [.Ayin, .Resh, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Yod, .Tav, .Vav],
    [.Vav, .Mem, .Bet, .Shin, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Ayin, .Lamed, .MemFinal]
  ]
theorem v2_338_pair : verseCount .Hebrew v2_338 = 62 ∧ verseTotal .Hebrew v2_338 = 5080 := ⟨rfl, rfl⟩

/-- Isaiah 58:8 (Pym 54, 3074). -/
def v2_339 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Bet, .Qof, .Ayin],
    [.Kaf, .Shin, .Het, .Resh],
    [.Alef, .Vav, .Resh, .KafFinal],
    [.Vav, .Alef, .Resh, .Kaf, .Tav, .KafFinal],
    [.Mem, .He, .Resh, .He],
    [.Tav, .Tsadi, .Mem, .Het],
    [.Vav, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .KafFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Alef, .Samekh, .Pe, .KafFinal]
  ]
theorem v2_339_pair : verseCount .Hebrew v2_339 = 54 ∧ verseTotal .Hebrew v2_339 = 3074 := ⟨rfl, rfl⟩

/-- Isaiah 58:9 (Pym 57, 4051). -/
def v2_340 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .Nun, .He],
    [.Tav, .Shin, .Vav, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .Samekh, .Yod, .Resh],
    [.Mem, .Tav, .Vav, .Kaf, .KafFinal],
    [.Mem, .Vav, .Tet, .He],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tsadi, .Bet, .Ayin],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v2_340_pair : verseCount .Hebrew v2_340 = 57 ∧ verseTotal .Hebrew v2_340 = 4051 := ⟨rfl, rfl⟩

/-- Isaiah 58:10 (Pym 49, 4411). -/
def v2_341 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Qof],
    [.Lamed, .Resh, .Ayin, .Bet],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Nun, .Pe, .Shin],
    [.Nun, .Ayin, .Nun, .He],
    [.Tav, .Shin, .Bet, .Yod, .Ayin],
    [.Vav, .Zayin, .Resh, .Het],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Alef, .Vav, .Resh, .KafFinal],
    [.Vav, .Alef, .Pe, .Lamed, .Tav, .KafFinal],
    [.Kaf, .Tsadi, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v2_341_pair : verseCount .Hebrew v2_341 = 49 ∧ verseTotal .Hebrew v2_341 = 4411 := ⟨rfl, rfl⟩

/-- Isaiah 58:11 (Pym 76, 4446). -/
def v2_342 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Vav, .He, .Shin, .Bet, .Yod, .Ayin],
    [.Bet, .Tsadi, .Het, .Tsadi, .Het, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Ayin, .Tsadi, .Mem, .Tav, .Yod, .KafFinal],
    [.Yod, .Het, .Lamed, .Yod, .TsadiFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Kaf, .Gimel, .NunFinal],
    [.Resh, .Vav, .He],
    [.Vav, .Kaf, .Mem, .Vav, .Tsadi, .Alef],
    [.Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Zayin, .Bet, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .Vav]
  ]
theorem v2_342_pair : verseCount .Hebrew v2_342 = 76 ∧ verseTotal .Hebrew v2_342 = 4446 := ⟨rfl, rfl⟩

/-- Isaiah 58:12 (Pym 59, 4936). -/
def v2_343 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav],
    [.Mem, .Mem, .KafFinal],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Vav, .Samekh, .Dalet, .Yod],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh],
    [.Tav, .Qof, .Vav, .Mem, .MemFinal],
    [.Vav, .Qof, .Resh, .Alef],
    [.Lamed, .KafFinal],
    [.Gimel, .Dalet, .Resh],
    [.Pe, .Resh, .TsadiFinal],
    [.Mem, .Shin, .Bet, .Bet],
    [.Nun, .Tav, .Yod, .Bet, .Vav, .Tav],
    [.Lamed, .Shin, .Bet, .Tav]
  ]
theorem v2_343_pair : verseCount .Hebrew v2_343 = 59 ∧ verseTotal .Hebrew v2_343 = 4936 := ⟨rfl, rfl⟩

/-- Isaiah 58:13 (Pym 88, 7599). -/
def v2_344 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Yod, .Bet],
    [.Mem, .Shin, .Bet, .Tav],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Het, .Pe, .Tsadi, .Yod, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Ayin, .Nun, .Gimel],
    [.Lamed, .Qof, .Dalet, .Vav, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .Bet, .Dalet],
    [.Vav, .Kaf, .Bet, .Dalet, .Tav, .Vav],
    [.Mem, .Ayin, .Shin, .Vav, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Mem, .Mem, .Tsadi, .Vav, .Alef],
    [.Het, .Pe, .Tsadi, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_344_pair : verseCount .Hebrew v2_344 = 88 ∧ verseTotal .Hebrew v2_344 = 7599 := ⟨rfl, rfl⟩

/-- Isaiah 58:14 (Pym 62, 4116). -/
def v2_345 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Tav, .Ayin, .Nun, .Gimel],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Resh, .Kaf, .Bet, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Mem, .Vav, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Alef, .Kaf, .Lamed, .Tav, .Yod, .KafFinal],
    [.Nun, .Het, .Lamed, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_345_pair : verseCount .Hebrew v2_345 = 62 ∧ verseTotal .Hebrew v2_345 = 4116 := ⟨rfl, rfl⟩

/-- Isaiah 59:1 (Pym 36, 1540). -/
def v2_346 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Lamed, .Alef],
    [.Qof, .Tsadi, .Resh, .He],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Bet, .Dalet, .He],
    [.Alef, .Zayin, .Nun, .Vav],
    [.Mem, .Shin, .Mem, .Vav, .Ayin]
  ]
theorem v2_346_pair : verseCount .Hebrew v2_346 = 36 ∧ verseTotal .Hebrew v2_346 = 1540 := ⟨rfl, rfl⟩

/-- Isaiah 59:2 (Pym 62, 3051). -/
def v2_347 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Yod, .Vav],
    [.Mem, .Bet, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Bet, .Yod, .Nun, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Samekh, .Tav, .Yod, .Resh, .Vav],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Mem, .Kaf, .MemFinal],
    [.Mem, .Shin, .Mem, .Vav, .Ayin]
  ]
theorem v2_347_pair : verseCount .Hebrew v2_347 = 62 ∧ verseTotal .Hebrew v2_347 = 3051 := ⟨rfl, rfl⟩

/-- Isaiah 59:3 (Pym 58, 4147). -/
def v2_348 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Pe, .Yod, .Kaf, .MemFinal],
    [.Nun, .Gimel, .Alef, .Lamed, .Vav],
    [.Bet, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Bet, .Ayin, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Vav, .NunFinal],
    [.Shin, .Pe, .Tav, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Shin, .Qof, .Resh],
    [.Lamed, .Shin, .Vav, .Nun, .Kaf, .MemFinal],
    [.Ayin, .Vav, .Lamed, .He],
    [.Tav, .He, .Gimel, .He]
  ]
theorem v2_348_pair : verseCount .Hebrew v2_348 = 58 ∧ verseTotal .Hebrew v2_348 = 4147 := ⟨rfl, rfl⟩

/-- Isaiah 59:4 (Pym 55, 2692). -/
def v2_349 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Nun, .Shin, .Pe, .Tet],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He],
    [.Bet, .Tet, .Vav, .Het],
    [.Ayin, .Lamed],
    [.Tav, .He, .Vav],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Shin, .Vav, .Alef],
    [.He, .Resh, .Vav],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v2_349_pair : verseCount .Hebrew v2_349 = 55 ∧ verseTotal .Hebrew v2_349 = 2692 := ⟨rfl, rfl⟩

/-- Isaiah 59:5 (Pym 58, 3206). -/
def v2_350 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tsadi, .Yod],
    [.Tsadi, .Pe, .Ayin, .Vav, .Nun, .Yod],
    [.Bet, .Qof, .Ayin, .Vav],
    [.Vav, .Qof, .Vav, .Resh, .Yod],
    [.Ayin, .Kaf, .Bet, .Yod, .Shin],
    [.Yod, .Alef, .Resh, .Gimel, .Vav],
    [.He, .Alef, .Kaf, .Lamed],
    [.Mem, .Bet, .Yod, .Tsadi, .Yod, .He, .MemFinal],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .He, .Zayin, .Vav, .Resh, .He],
    [.Tav, .Bet, .Qof, .Ayin],
    [.Alef, .Pe, .Ayin, .He]
  ]
theorem v2_350_pair : verseCount .Hebrew v2_350 = 58 ∧ verseTotal .Hebrew v2_350 = 3206 := ⟨rfl, rfl⟩

/-- Isaiah 59:6 (Pym 57, 2855). -/
def v2_351 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Gimel, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .Samekh, .Vav],
    [.Bet, .Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Mem, .Ayin, .Shin, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Pe, .Ayin, .Lamed],
    [.Het, .Mem, .Samekh],
    [.Bet, .Kaf, .Pe, .Yod, .He, .MemFinal]
  ]
theorem v2_351_pair : verseCount .Hebrew v2_351 = 57 ∧ verseTotal .Hebrew v2_351 = 2855 := ⟨rfl, rfl⟩

/-- Isaiah 59:7 (Pym 59, 4809). -/
def v2_352 : VerseOf .Hebrew := [
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Ayin],
    [.Yod, .Resh, .Tsadi, .Vav],
    [.Vav, .Yod, .Mem, .He, .Resh, .Vav],
    [.Lamed, .Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Shin, .Dalet],
    [.Vav, .Shin, .Bet, .Resh],
    [.Bet, .Mem, .Samekh, .Lamed, .Vav, .Tav, .MemFinal]
  ]
theorem v2_352_pair : verseCount .Hebrew v2_352 = 59 ∧ verseTotal .Hebrew v2_352 = 4809 := ⟨rfl, rfl⟩

/-- Isaiah 59:8 (Pym 61, 4054). -/
def v2_353 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Bet, .Mem, .Ayin, .Gimel, .Lamed, .Vav, .Tav, .MemFinal],
    [.Nun, .Tav, .Yod, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Ayin, .Qof, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .He],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v2_353_pair : verseCount .Hebrew v2_353 = 61 ∧ verseTotal .Hebrew v2_353 = 4054 := ⟨rfl, rfl⟩

/-- Isaiah 59:9 (Pym 59, 3958). -/
def v2_354 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Resh, .Het, .Qof],
    [.Mem, .Shin, .Pe, .Tet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Gimel, .Nun, .Vav],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Nun, .Qof, .Vav, .He],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Het, .Shin, .KafFinal],
    [.Lamed, .Nun, .Gimel, .He, .Vav, .Tav],
    [.Bet, .Alef, .Pe, .Lamed, .Vav, .Tav],
    [.Nun, .He, .Lamed, .KafFinal]
  ]
theorem v2_354_pair : verseCount .Hebrew v2_354 = 59 ∧ verseTotal .Hebrew v2_354 = 3958 := ⟨rfl, rfl⟩

/-- Isaiah 59:10 (Pym 56, 4395). -/
def v2_355 : VerseOf .Hebrew := [
    [.Nun, .Gimel, .Shin, .Shin, .He],
    [.Kaf, .Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Qof, .Yod, .Resh],
    [.Vav, .Kaf, .Alef, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Nun, .Gimel, .Shin, .Shin, .He],
    [.Kaf, .Shin, .Lamed, .Nun, .Vav],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Kaf, .Nun, .Shin, .PeFinal],
    [.Bet, .Alef, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Kaf, .Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v2_355_pair : verseCount .Hebrew v2_355 = 56 ∧ verseTotal .Hebrew v2_355 = 4395 := ⟨rfl, rfl⟩

/-- Isaiah 59:11 (Pym 54, 2057). -/
def v2_356 : VerseOf .Hebrew := [
    [.Nun, .He, .Mem, .He],
    [.Kaf, .Dalet, .Bet, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Vav, .Kaf, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Gimel, .He],
    [.Nun, .He, .Gimel, .He],
    [.Nun, .Qof, .Vav, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .He],
    [.Resh, .Het, .Qof, .He],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v2_356_pair : verseCount .Hebrew v2_356 = 54 ∧ verseTotal .Hebrew v2_356 = 2057 := ⟨rfl, rfl⟩

/-- Isaiah 59:12 (Pym 57, 3691). -/
def v2_357 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Bet, .Vav],
    [.Pe, .Shin, .Ayin, .Yod, .Nun, .Vav],
    [.Nun, .Gimel, .Dalet, .KafFinal],
    [.Vav, .Het, .Tet, .Alef, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Ayin, .Nun, .Tav, .He],
    [.Bet, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Pe, .Shin, .Ayin, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Ayin, .Vav, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav, .MemFinal]
  ]
theorem v2_357_pair : verseCount .Hebrew v2_357 = 57 ∧ verseTotal .Hebrew v2_357 = 3691 := ⟨rfl, rfl⟩

/-- Isaiah 59:13 (Pym 54, 3354). -/
def v2_358 : VerseOf .Hebrew := [
    [.Pe, .Shin, .Ayin],
    [.Vav, .Kaf, .Het, .Shin],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Samekh, .Vav, .Gimel],
    [.Mem, .Alef, .Het, .Resh],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Shin, .Qof],
    [.Vav, .Samekh, .Resh, .He],
    [.He, .Resh, .Vav],
    [.Vav, .He, .Gimel, .Vav],
    [.Mem, .Lamed, .Bet],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Qof, .Resh]
  ]
theorem v2_358_pair : verseCount .Hebrew v2_358 = 54 ∧ verseTotal .Hebrew v2_358 = 3354 := ⟨rfl, rfl⟩

/-- Isaiah 59:14 (Pym 55, 3450). -/
def v2_359 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Gimel],
    [.Alef, .Het, .Vav, .Resh],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Kaf, .Yod],
    [.Kaf, .Shin, .Lamed, .He],
    [.Bet, .Resh, .Het, .Vav, .Bet],
    [.Alef, .Mem, .Tav],
    [.Vav, .Nun, .Kaf, .Het, .He],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Bet, .Vav, .Alef]
  ]
theorem v2_359_pair : verseCount .Hebrew v2_359 = 55 ∧ verseTotal .Hebrew v2_359 = 3450 := ⟨rfl, rfl⟩

/-- Isaiah 59:15 (Pym 52, 4170). -/
def v2_360 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.He, .Alef, .Mem, .Tav],
    [.Nun, .Ayin, .Dalet, .Resh, .Tav],
    [.Vav, .Samekh, .Resh],
    [.Mem, .Resh, .Ayin],
    [.Mem, .Shin, .Tav, .Vav, .Lamed, .Lamed],
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_360_pair : verseCount .Hebrew v2_360 = 52 ∧ verseTotal .Hebrew v2_360 = 4170 := ⟨rfl, rfl⟩

/-- Isaiah 59:16 (Pym 55, 3969). -/
def v2_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Shin, .Tav, .Vav, .Mem, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Pe, .Gimel, .Yod, .Ayin],
    [.Vav, .Tav, .Vav, .Shin, .Ayin],
    [.Lamed, .Vav],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.He, .Yod, .Alef],
    [.Samekh, .Mem, .Kaf, .Tav, .He, .Vav]
  ]
theorem v2_361_pair : verseCount .Hebrew v2_361 = 55 ∧ verseTotal .Hebrew v2_361 = 3969 := ⟨rfl, rfl⟩

/-- Isaiah 59:17 (Pym 59, 4241). -/
def v2_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Kaf, .Shin, .Resh, .Yod, .NunFinal],
    [.Vav, .Kaf, .Vav, .Bet, .Ayin],
    [.Yod, .Shin, .Vav, .Ayin, .He],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Nun, .Qof, .MemFinal],
    [.Tav, .Lamed, .Bet, .Shin, .Tav],
    [.Vav, .Yod, .Ayin, .Tet],
    [.Kaf, .Mem, .Ayin, .Yod, .Lamed],
    [.Qof, .Nun, .Alef, .He]
  ]
theorem v2_362_pair : verseCount .Hebrew v2_362 = 59 ∧ verseTotal .Hebrew v2_362 = 4241 := ⟨rfl, rfl⟩

/-- Isaiah 59:18 (Pym 46, 2176). -/
def v2_363 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .Lamed],
    [.Gimel, .Mem, .Lamed, .Vav, .Tav],
    [.Kaf, .Ayin, .Lamed],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Het, .Mem, .He],
    [.Lamed, .Tsadi, .Resh, .Yod, .Vav],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.Lamed, .Alef, .Yod, .Bet, .Yod, .Vav],
    [.Lamed, .Alef, .Yod, .Yod, .MemFinal],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.Yod, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_363_pair : verseCount .Hebrew v2_363 = 46 ∧ verseTotal .Hebrew v2_363 = 2176 := ⟨rfl, rfl⟩

/-- Isaiah 59:19 (Pym 60, 3769). -/
def v2_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Mem, .Ayin, .Resh, .Bet],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Mem, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Vav, .Alef],
    [.Kaf, .Nun, .He, .Resh],
    [.Tsadi, .Resh],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Samekh, .Samekh, .He],
    [.Bet, .Vav]
  ]
theorem v2_364_pair : verseCount .Hebrew v2_364 = 60 ∧ verseTotal .Hebrew v2_364 = 3769 := ⟨rfl, rfl⟩

/-- Isaiah 59:20 (Pym 32, 1334). -/
def v2_365 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Lamed, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Vav, .Alef, .Lamed],
    [.Vav, .Lamed, .Shin, .Bet, .Yod],
    [.Pe, .Shin, .Ayin],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_365_pair : verseCount .Hebrew v2_365 = 32 ∧ verseTotal .Hebrew v2_365 = 1334 := ⟨rfl, rfl⟩

/-- Isaiah 59:21 (Pym 98, 6945). -/
def v2_366 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Vav, .Het, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .Yod],
    [.Bet, .Pe, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Shin, .Vav],
    [.Mem, .Pe, .Yod, .KafFinal],
    [.Vav, .Mem, .Pe, .Yod],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Mem, .Pe, .Yod],
    [.Zayin, .Resh, .Ayin],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_366_pair : verseCount .Hebrew v2_366 = 98 ∧ verseTotal .Hebrew v2_366 = 6945 := ⟨rfl, rfl⟩

/-- Isaiah 60:1 (Pym 32, 1042). -/
def v2_367 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .Yod],
    [.Alef, .Vav, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Alef, .Vav, .Resh, .KafFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Zayin, .Resh, .Het]
  ]
theorem v2_367_pair : verseCount .Hebrew v2_367 = 32 ∧ verseTotal .Hebrew v2_367 = 1042 := ⟨rfl, rfl⟩

/-- Isaiah 60:2 (Pym 53, 2093). -/
def v2_368 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.He, .Het, .Shin, .KafFinal],
    [.Yod, .Kaf, .Samekh, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Resh, .Pe, .Lamed],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .Zayin, .Resh, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .Resh, .Alef, .He]
  ]
theorem v2_368_pair : verseCount .Hebrew v2_368 = 53 ∧ verseTotal .Hebrew v2_368 = 2093 := ⟨rfl, rfl⟩

/-- Isaiah 60:3 (Pym 28, 852). -/
def v2_369 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Vav, .Resh, .KafFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Nun, .Gimel, .He],
    [.Zayin, .Resh, .Het, .KafFinal]
  ]
theorem v2_369_pair : verseCount .Hebrew v2_369 = 28 ∧ verseTotal .Hebrew v2_369 = 852 := ⟨rfl, rfl⟩

/-- Isaiah 60:4 (Pym 57, 2792). -/
def v2_370 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Yod],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Alef, .Yod],
    [.Kaf, .Lamed, .MemFinal],
    [.Nun, .Qof, .Bet, .Tsadi, .Vav],
    [.Bet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Yod, .Bet, .Alef, .Vav],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet],
    [.Tav, .Alef, .Mem, .Nun, .He]
  ]
theorem v2_370_pair : verseCount .Hebrew v2_370 = 57 ∧ verseTotal .Hebrew v2_370 = 2792 := ⟨rfl, rfl⟩

/-- Isaiah 60:5 (Pym 52, 2250). -/
def v2_371 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Resh, .Alef, .Yod],
    [.Vav, .Nun, .He, .Resh, .Tav],
    [.Vav, .Pe, .Het, .Dalet],
    [.Vav, .Resh, .Het, .Bet],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.He, .Mem, .Vav, .NunFinal],
    [.Yod, .MemFinal],
    [.Het, .Yod, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v2_371_pair : verseCount .Hebrew v2_371 = 52 ∧ verseTotal .Hebrew v2_371 = 2250 := ⟨rfl, rfl⟩

/-- Isaiah 60:6 (Pym 64, 4247). -/
def v2_372 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Ayin, .Tav],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Tav, .Kaf, .Samekh, .KafFinal],
    [.Bet, .Kaf, .Resh, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Ayin, .Yod, .Pe, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Mem, .Shin, .Bet, .Alef],
    [.Yod, .Bet, .Alef, .Vav],
    [.Zayin, .He, .Bet],
    [.Vav, .Lamed, .Bet, .Vav, .Nun, .He],
    [.Yod, .Shin, .Alef, .Vav],
    [.Vav, .Tav, .He, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Bet, .Shin, .Resh, .Vav]
  ]
theorem v2_372_pair : verseCount .Hebrew v2_372 = 64 ∧ verseTotal .Hebrew v2_372 = 4247 := ⟨rfl, rfl⟩

/-- Isaiah 60:7 (Pym 60, 4678). -/
def v2_373 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Tsadi, .Alef, .NunFinal],
    [.Qof, .Dalet, .Resh],
    [.Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Lamed, .Yod],
    [.Nun, .Bet, .Yod, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Tav, .Vav, .Nun, .KafFinal],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Vav, .Bet, .Yod, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .Yod],
    [.Alef, .Pe, .Alef, .Resh]
  ]
theorem v2_373_pair : verseCount .Hebrew v2_373 = 60 ∧ verseTotal .Hebrew v2_373 = 4678 := ⟨rfl, rfl⟩

/-- Isaiah 60:8 (Pym 31, 1630). -/
def v2_374 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Alef, .Lamed, .He],
    [.Kaf, .Ayin, .Bet],
    [.Tav, .Ayin, .Vav, .Pe, .Yod, .Nun, .He],
    [.Vav, .Kaf, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v2_374_pair : verseCount .Hebrew v2_374 = 31 ∧ verseTotal .Hebrew v2_374 = 1630 := ⟨rfl, rfl⟩

/-- Isaiah 60:9 (Pym 84, 5459). -/
def v2_375 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Yod, .Qof, .Vav, .Vav],
    [.Vav, .Alef, .Nun, .Yod, .Vav, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Kaf, .Samekh, .Pe, .MemFinal],
    [.Vav, .Zayin, .He, .Bet, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Lamed, .Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Pe, .Alef, .Resh, .KafFinal]
  ]
theorem v2_375_pair : verseCount .Hebrew v2_375 = 84 ∧ verseTotal .Hebrew v2_375 = 5459 := ⟨rfl, rfl⟩

/-- Isaiah 60:10 (Pym 55, 3830). -/
def v2_376 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Het, .Mem, .Tav, .Yod, .KafFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Resh, .Tav, .Vav, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Qof, .Tsadi, .Pe, .Yod],
    [.He, .Kaf, .Yod, .Tav, .Yod, .KafFinal],
    [.Vav, .Bet, .Resh, .Tsadi, .Vav, .Nun, .Yod],
    [.Resh, .Het, .Mem, .Tav, .Yod, .KafFinal]
  ]
theorem v2_376_pair : verseCount .Hebrew v2_376 = 55 ∧ verseTotal .Hebrew v2_376 = 3830 := ⟨rfl, rfl⟩

/-- Isaiah 60:11 (Pym 59, 2522). -/
def v2_377 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Tav, .Het, .Vav],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Gimel, .Resh, .Vav],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Het, .Yod, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Nun, .He, .Vav, .Gimel, .Yod, .MemFinal]
  ]
theorem v2_377_pair : verseCount .Hebrew v2_377 = 59 ∧ verseTotal .Hebrew v2_377 = 2522 := ⟨rfl, rfl⟩

/-- Isaiah 60:12 (Pym 43, 1373). -/
def v2_378 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Gimel, .Vav, .Yod],
    [.Vav, .He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Dalet, .Vav, .KafFinal],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Vav, .He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Yod, .Het, .Resh, .Bet, .Vav]
  ]
theorem v2_378_pair : verseCount .Hebrew v2_378 = 43 ∧ verseTotal .Hebrew v2_378 = 1373 := ⟨rfl, rfl⟩

/-- Isaiah 60:13 (Pym 62, 3726). -/
def v2_379 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Vav, .Dalet],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Bet, .Resh, .Vav, .Shin],
    [.Tav, .Dalet, .He, .Resh],
    [.Vav, .Tav, .Alef, .Shin, .Vav, .Resh],
    [.Yod, .Het, .Dalet, .Vav],
    [.Lamed, .Pe, .Alef, .Resh],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Vav, .Mem, .Qof, .Vav, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Alef, .Kaf, .Bet, .Dalet]
  ]
theorem v2_379_pair : verseCount .Hebrew v2_379 = 62 ∧ verseTotal .Hebrew v2_379 = 3726 := ⟨rfl, rfl⟩

/-- Isaiah 60:14 (Pym 74, 4339). -/
def v2_380 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Shin, .Het, .Vav, .Het],
    [.Bet, .Nun, .Yod],
    [.Mem, .Ayin, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Vav, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Mem, .Nun, .Alef, .Tsadi, .Yod, .KafFinal],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Ayin, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_380_pair : verseCount .Hebrew v2_380 = 74 ∧ verseTotal .Hebrew v2_380 = 4339 := ⟨rfl, rfl⟩

/-- Isaiah 60:15 (Pym 53, 4136). -/
def v2_381 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.He, .Yod, .Vav, .Tav, .KafFinal],
    [.Ayin, .Zayin, .Vav, .Bet, .He],
    [.Vav, .Shin, .Nun, .Vav, .Alef, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .KafFinal],
    [.Lamed, .Gimel, .Alef, .Vav, .NunFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Shin, .Vav, .Shin],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh]
  ]
theorem v2_381_pair : verseCount .Hebrew v2_381 = 53 ∧ verseTotal .Hebrew v2_381 = 4136 := ⟨rfl, rfl⟩

/-- Isaiah 60:16 (Pym 58, 3193). -/
def v2_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Qof, .Tav],
    [.Het, .Lamed, .Bet],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Shin, .Dalet],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Tav, .Yod, .Nun, .Qof, .Yod],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Shin, .Yod, .Ayin, .KafFinal],
    [.Vav, .Gimel, .Alef, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .Resh],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_382_pair : verseCount .Hebrew v2_382 = 58 ∧ verseTotal .Hebrew v2_382 = 3193 := ⟨rfl, rfl⟩

/-- Isaiah 60:17 (Pym 82, 8103). -/
def v2_383 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Bet, .Yod, .Alef],
    [.Zayin, .He, .Bet],
    [.Vav, .Tav, .Het, .Tav],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Alef, .Bet, .Yod, .Alef],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Tav, .Het, .Tav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Tav, .Het, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Pe, .Qof, .Dalet, .Tav, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Nun, .Gimel, .Shin, .Yod, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .He]
  ]
theorem v2_383_pair : verseCount .Hebrew v2_383 = 82 ∧ verseTotal .Hebrew v2_383 = 8103 := ⟨rfl, rfl⟩

/-- Isaiah 60:18 (Pym 56, 4465). -/
def v2_384 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Mem, .Samekh],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Shin, .Dalet],
    [.Vav, .Shin, .Bet, .Resh],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed, .Yod, .KafFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Yod, .Shin, .Vav, .Ayin, .He],
    [.Het, .Vav, .Mem, .Tav, .Yod, .KafFinal],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Tav, .He, .Lamed, .He]
  ]
theorem v2_384_pair : verseCount .Hebrew v2_384 = 56 ∧ verseTotal .Hebrew v2_384 = 4465 := ⟨rfl, rfl⟩

/-- Isaiah 60:19 (Pym 71, 3476). -/
def v2_385 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.He, .Shin, .Mem, .Shin],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Nun, .Gimel, .He],
    [.He, .Yod, .Resh, .Het],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Yod, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal]
  ]
theorem v2_385_pair : verseCount .Hebrew v2_385 = 71 ∧ verseTotal .Hebrew v2_385 = 3476 := ⟨rfl, rfl⟩

/-- Isaiah 60:20 (Pym 56, 2230). -/
def v2_386 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Mem, .Shin, .KafFinal],
    [.Vav, .Yod, .Resh, .Het, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Shin, .Lamed, .Mem, .Vav],
    [.Yod, .Mem, .Yod],
    [.Alef, .Bet, .Lamed, .KafFinal]
  ]
theorem v2_386_pair : verseCount .Hebrew v2_386 = 56 ∧ verseTotal .Hebrew v2_386 = 2230 := ⟨rfl, rfl⟩

/-- Isaiah 60:21 (Pym 46, 3093). -/
def v2_387 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Tsadi, .Resh],
    [.Mem, .Tet, .Ayin, .Vav],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .He, .Tav, .Pe, .Alef, .Resh]
  ]
theorem v2_387_pair : verseCount .Hebrew v2_387 = 46 ∧ verseTotal .Hebrew v2_387 = 3093 := ⟨rfl, rfl⟩

/-- Isaiah 60:22 (Pym 43, 1909). -/
def v2_388 : VerseOf .Hebrew := [
    [.He, .Qof, .Tet, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Lamed, .PeFinal],
    [.Vav, .He, .Tsadi, .Ayin, .Yod, .Resh],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Tav, .He],
    [.Alef, .Het, .Yod, .Shin, .Nun, .He]
  ]
theorem v2_388_pair : verseCount .Hebrew v2_388 = 43 ∧ verseTotal .Hebrew v2_388 = 1909 := ⟨rfl, rfl⟩

/-- Isaiah 61:1 (Pym 81, 5184). -/
def v2_389 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.Mem, .Shin, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Yod],
    [.Lamed, .Bet, .Shin, .Resh],
    [.Ayin, .Nun, .Vav, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Lamed, .Het, .Bet, .Shin],
    [.Lamed, .Nun, .Shin, .Bet, .Resh, .Yod],
    [.Lamed, .Bet],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .Shin, .Bet, .Vav, .Yod, .MemFinal],
    [.Dalet, .Resh, .Vav, .Resh],
    [.Vav, .Lamed, .Alef, .Samekh, .Vav, .Resh, .Yod, .MemFinal],
    [.Pe, .Qof, .Het],
    [.Qof, .Vav, .Het]
  ]
theorem v2_389_pair : verseCount .Hebrew v2_389 = 81 ∧ verseTotal .Hebrew v2_389 = 5184 := ⟨rfl, rfl⟩

/-- Isaiah 61:2 (Pym 41, 2128). -/
def v2_390 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Resh, .Alef],
    [.Shin, .Nun, .Tav],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Nun, .Qof, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Nun, .Het, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Bet, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_390_pair : verseCount .Hebrew v2_390 = 41 ∧ verseTotal .Hebrew v2_390 = 2128 := ⟨rfl, rfl⟩

/-- Isaiah 61:3 (Pym 86, 7876). -/
def v2_391 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Lamed, .Alef, .Bet, .Lamed, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Pe, .Alef, .Resh],
    [.Tav, .Het, .Tav],
    [.Alef, .Pe, .Resh],
    [.Shin, .Mem, .NunFinal],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Lamed],
    [.Mem, .Ayin, .Tet, .He],
    [.Tav, .He, .Lamed, .He],
    [.Tav, .Het, .Tav],
    [.Resh, .Vav, .Het],
    [.Kaf, .He, .He],
    [.Vav, .Qof, .Resh, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Lamed, .Yod],
    [.He, .Tsadi, .Dalet, .Qof],
    [.Mem, .Tet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Tav, .Pe, .Alef, .Resh]
  ]
theorem v2_391_pair : verseCount .Hebrew v2_391 = 86 ∧ verseTotal .Hebrew v2_391 = 7876 := ⟨rfl, rfl⟩

/-- Isaiah 61:4 (Pym 53, 4441). -/
def v2_392 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Shin, .Mem, .Mem, .Vav, .Tav],
    [.Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Qof, .Vav, .Mem, .Mem, .Vav],
    [.Vav, .Het, .Dalet, .Shin, .Vav],
    [.Ayin, .Resh, .Yod],
    [.Het, .Resh, .Bet],
    [.Shin, .Mem, .Mem, .Vav, .Tav],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh]
  ]
theorem v2_392_pair : verseCount .Hebrew v2_392 = 53 ∧ verseTotal .Hebrew v2_392 = 4441 := ⟨rfl, rfl⟩

/-- Isaiah 61:5 (Pym 38, 1831). -/
def v2_393 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet, .Vav],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Resh, .Ayin, .Vav],
    [.Tsadi, .Alef, .Nun, .Kaf, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Alef, .Kaf, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_393_pair : verseCount .Hebrew v2_393 = 38 ∧ verseTotal .Hebrew v2_393 = 1831 := ⟨rfl, rfl⟩

/-- Isaiah 61:6 (Pym 60, 4358). -/
def v2_394 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Kaf, .He, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Qof, .Resh, .Alef, .Vav],
    [.Mem, .Shin, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Het, .Yod, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Bet, .Kaf, .Bet, .Vav, .Dalet, .MemFinal],
    [.Tav, .Tav, .Yod, .Mem, .Resh, .Vav]
  ]
theorem v2_394_pair : verseCount .Hebrew v2_394 = 60 ∧ verseTotal .Hebrew v2_394 = 4358 := ⟨rfl, rfl⟩

/-- Isaiah 61:7 (Pym 57, 5253). -/
def v2_395 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Bet, .Shin, .Tav, .Kaf, .MemFinal],
    [.Mem, .Shin, .Nun, .He],
    [.Vav, .Kaf, .Lamed, .Mem, .He],
    [.Yod, .Resh, .Nun, .Vav],
    [.Het, .Lamed, .Qof, .MemFinal],
    [.Lamed, .Kaf, .NunFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal],
    [.Mem, .Shin, .Nun, .He],
    [.Yod, .Yod, .Resh, .Shin, .Vav],
    [.Shin, .Mem, .Het, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal]
  ]
theorem v2_395_pair : verseCount .Hebrew v2_395 = 57 ∧ verseTotal .Hebrew v2_395 = 5253 := ⟨rfl, rfl⟩

/-- Isaiah 61:8 (Pym 58, 4453). -/
def v2_396 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .He, .Bet],
    [.Mem, .Shin, .Pe, .Tet],
    [.Shin, .Nun, .Alef],
    [.Gimel, .Zayin, .Lamed],
    [.Bet, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Pe, .Ayin, .Lamed, .Tav, .MemFinal],
    [.Bet, .Alef, .Mem, .Tav],
    [.Vav, .Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Kaf, .Resh, .Vav, .Tav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v2_396_pair : verseCount .Hebrew v2_396 = 58 ∧ verseTotal .Hebrew v2_396 = 4453 := ⟨rfl, rfl⟩

/-- Isaiah 61:9 (Pym 58, 2542). -/
def v2_397 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Vav, .Dalet, .Ayin],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Zayin, .Resh, .Ayin, .MemFinal],
    [.Vav, .Tsadi, .Alef, .Tsadi, .Alef, .Yod, .He, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Yod, .He, .MemFinal],
    [.Yod, .Kaf, .Yod, .Resh, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.He, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Bet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_397_pair : verseCount .Hebrew v2_397 = 58 ∧ verseTotal .Hebrew v2_397 = 2542 := ⟨rfl, rfl⟩

/-- Isaiah 61:10 (Pym 77, 4969). -/
def v2_398 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Shin],
    [.Alef, .Shin, .Yod, .Shin],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Tav, .Gimel, .Lamed],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Alef, .Lamed, .He, .Yod],
    [.Kaf, .Yod],
    [.He, .Lamed, .Bet, .Yod, .Shin, .Nun, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Yod, .Shin, .Ayin],
    [.Mem, .Ayin, .Yod, .Lamed],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Yod, .Ayin, .Tet, .Nun, .Yod],
    [.Kaf, .Het, .Tav, .NunFinal],
    [.Yod, .Kaf, .He, .NunFinal],
    [.Pe, .Alef, .Resh],
    [.Vav, .Kaf, .Kaf, .Lamed, .He],
    [.Tav, .Ayin, .Dalet, .He],
    [.Kaf, .Lamed, .Yod, .He]
  ]
theorem v2_398_pair : verseCount .Hebrew v2_398 = 77 ∧ verseTotal .Hebrew v2_398 = 4969 := ⟨rfl, rfl⟩

/-- Isaiah 61:11 (Pym 65, 3056). -/
def v2_399 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef],
    [.Tsadi, .Mem, .Het, .He],
    [.Vav, .Kaf, .Gimel, .Nun, .He],
    [.Zayin, .Resh, .Vav, .Ayin, .Yod, .He],
    [.Tav, .Tsadi, .Mem, .Yod, .Het],
    [.Kaf, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Mem, .Yod, .Het],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Tav, .He, .Lamed, .He],
    [.Nun, .Gimel, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v2_399_pair : verseCount .Hebrew v2_399 = 65 ∧ verseTotal .Hebrew v2_399 = 3056 := ⟨rfl, rfl⟩
