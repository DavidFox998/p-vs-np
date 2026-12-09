/-!
# The Tapestry — Tanakh 05-Deut, part 1 of 3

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


/-- Deuteronomy 1:1 (Pym 81, 5060). -/
def v0_0 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Resh, .Bet, .He],
    [.Mem, .Vav, .Lamed],
    [.Samekh, .Vav, .PeFinal],
    [.Bet, .Yod, .NunFinal],
    [.Pe, .Alef, .Resh, .NunFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Tav, .Pe, .Lamed],
    [.Vav, .Lamed, .Bet, .NunFinal],
    [.Vav, .Het, .Tsadi, .Resh, .Tav],
    [.Vav, .Dalet, .Yod],
    [.Zayin, .He, .Bet]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 81 ∧ verseTotal .Hebrew v0_0 = 5060 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:2 (Pym 31, 2698). -/
def v0_1 : VerseOf .Hebrew := [
    [.Alef, .Het, .Dalet],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Het, .Resh, .Bet],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Dalet],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 31 ∧ verseTotal .Hebrew v0_1 = 2698 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:3 (Pym 69, 5098). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Het, .Dalet, .Shin],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .He, .MemFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 69 ∧ verseTotal .Hebrew v0_2 = 5098 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:4 (Pym 67, 6123). -/
def v0_3 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Kaf, .Tav, .Vav],
    [.Alef, .Tav],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Ayin, .Shin, .Tav, .Resh, .Tav],
    [.Bet, .Alef, .Dalet, .Resh, .Ayin, .Yod]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 67 ∧ verseTotal .Hebrew v0_3 = 6123 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:5 (Pym 43, 3186). -/
def v0_4 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.He, .Vav, .Alef, .Yod, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Alef, .Resh],
    [.Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 43 ∧ verseTotal .Hebrew v0_4 = 3186 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:6 (Pym 40, 2132). -/
def v0_5 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Resh, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Bet, .Tav],
    [.Bet, .He, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 40 ∧ verseTotal .Hebrew v0_5 = 2132 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:7 (Pym 90, 4402). -/
def v0_6 : VerseOf .Hebrew := [
    [.Pe, .Nun, .Vav],
    [.Vav, .Samekh, .Ayin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.He, .Resh],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Shin, .Kaf, .Nun, .Yod, .Vav],
    [.Bet, .Ayin, .Resh, .Bet, .He],
    [.Bet, .He, .Resh],
    [.Vav, .Bet, .Shin, .Pe, .Lamed, .He],
    [.Vav, .Bet, .Nun, .Gimel, .Bet],
    [.Vav, .Bet, .Het, .Vav, .PeFinal],
    [.He, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Nun, .He, .Resh],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Nun, .He, .Resh],
    [.Pe, .Resh, .Tav]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 90 ∧ verseTotal .Hebrew v0_6 = 4402 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:8 (Pym 85, 6919). -/
def v0_7 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Vav],
    [.Vav, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 85 ∧ verseTotal .Hebrew v0_7 = 6919 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:9 (Pym 36, 2394). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Shin, .Alef, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 36 ∧ verseTotal .Hebrew v0_8 = 2394 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:10 (Pym 41, 1692). -/
def v0_9 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Nun, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 41 ∧ verseTotal .Hebrew v0_9 = 1692 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:11 (Pym 52, 2808). -/
def v0_10 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Kaf, .MemFinal],
    [.Yod, .Samekh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Kaf, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 52 ∧ verseTotal .Hebrew v0_10 = 2808 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:12 (Pym 28, 1346). -/
def v0_11 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Kaf, .He],
    [.Alef, .Shin, .Alef],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Tet, .Resh, .Het, .Kaf, .MemFinal],
    [.Vav, .Mem, .Shin, .Alef, .Kaf, .MemFinal],
    [.Vav, .Resh, .Yod, .Bet, .Kaf, .MemFinal]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 28 ∧ verseTotal .Hebrew v0_11 = 1346 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:13 (Pym 48, 2301). -/
def v0_12 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Shin, .Yod, .Mem, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 48 ∧ verseTotal .Hebrew v0_12 = 2301 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:14 (Pym 33, 3737). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Nun, .Vav],
    [.Alef, .Tav, .Yod],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Vav],
    [.Tet, .Vav, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 33 ∧ verseTotal .Hebrew v0_13 = 3737 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:15 (Pym 95, 8696). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Resh, .Yod],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 95 ∧ verseTotal .Hebrew v0_14 = 8696 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:16 (Pym 65, 4051). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Shin, .Pe, .Tet, .Yod, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Pe, .Tet, .Tav, .MemFinal],
    [.Tsadi, .Dalet, .Qof],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Gimel, .Resh, .Vav]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 65 ∧ verseTotal .Hebrew v0_15 = 4051 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:17 (Pym 91, 6973). -/
def v0_16 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Yod, .Resh, .Vav],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Kaf, .Qof, .Tet, .NunFinal],
    [.Kaf, .Gimel, .Dalet, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Vav, .Resh, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Shin, .He],
    [.Mem, .Kaf, .MemFinal],
    [.Tav, .Qof, .Resh, .Bet, .Vav, .NunFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Shin, .Mem, .Ayin, .Tav, .Yod, .Vav]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 91 ∧ verseTotal .Hebrew v0_16 = 6973 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:18 (Pym 34, 3097). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 34 ∧ verseTotal .Hebrew v0_17 = 3097 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:19 (Pym 88, 5480). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Ayin],
    [.Mem, .Het, .Resh, .Bet],
    [.Vav, .Nun, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Resh],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Nun, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 88 ∧ verseTotal .Hebrew v0_18 = 5480 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:20 (Pym 40, 2531). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Resh],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 40 ∧ verseTotal .Hebrew v0_19 = 2531 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:21 (Pym 65, 5059). -/
def v0_20 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed, .He],
    [.Resh, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 65 ∧ verseTotal .Hebrew v0_20 = 5059 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:22 (Pym 97, 7343). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Bet, .Vav, .NunFinal],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Shin, .Lamed, .Het, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Lamed, .He],
    [.Bet, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He, .NunFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 97 ∧ verseTotal .Hebrew v0_21 = 7343 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:23 (Pym 43, 2641). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Qof, .Het],
    [.Mem, .Kaf, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Bet, .Tet]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 43 ∧ verseTotal .Hebrew v0_22 = 2641 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:24 (Pym 37, 1688). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.He, .He, .Resh, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Alef, .Shin, .Kaf, .Lamed],
    [.Vav, .Yod, .Resh, .Gimel, .Lamed, .Vav],
    [.Alef, .Tav, .He]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 37 ∧ verseTotal .Hebrew v0_23 = 1688 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:25 (Pym 73, 3924). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Mem, .Pe, .Resh, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Vav, .Resh, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tet, .Vav, .Bet, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 73 ∧ verseTotal .Hebrew v0_24 = 3924 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:26 (Pym 31, 2295). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Yod, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Tav],
    [.Vav, .Tav, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 31 ∧ verseTotal .Hebrew v0_25 = 2295 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:27 (Pym 71, 5545). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Gimel, .Nun, .Vav],
    [.Bet, .Alef, .He, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Shin, .Nun, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Bet, .Yod, .Dalet],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet, .Nun, .Vav]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 71 ∧ verseTotal .Hebrew v0_26 = 5545 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:28 (Pym 82, 4645). -/
def v0_27 : VerseOf .Hebrew := [
    [.Alef, .Nun, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.He, .Mem, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Resh, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Tav],
    [.Vav, .Bet, .Tsadi, .Vav, .Resh, .Tav],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Nun, .Qof, .Yod, .MemFinal],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 82 ∧ verseTotal .Hebrew v0_27 = 4645 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:29 (Pym 28, 1974). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Vav, .NunFinal],
    [.Mem, .He, .MemFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 28 ∧ verseTotal .Hebrew v0_28 = 1974 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:30 (Pym 56, 2631). -/
def v0_29 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Lamed, .Het, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 56 ∧ verseTotal .Hebrew v0_29 = 2631 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:31 (Pym 75, 5628). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 75 ∧ verseTotal .Hebrew v0_30 = 5628 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:32 (Pym 30, 667). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Yod, .Nun, .Kaf, .MemFinal],
    [.Mem, .Alef, .Mem, .Yod, .Nun, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 30 ∧ verseTotal .Hebrew v0_31 = 667 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:33 (Pym 66, 4509). -/
def v0_32 : VerseOf .Hebrew := [
    [.He, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Tav, .Vav, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Het, .Nun, .Tav, .Kaf, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Resh, .Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Bet, .He],
    [.Vav, .Bet, .Ayin, .Nun, .NunFinal],
    [.Yod, .Vav, .Mem, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 66 ∧ verseTotal .Hebrew v0_32 = 4509 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:34 (Pym 34, 2210). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Qof, .Tsadi, .PeFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 34 ∧ verseTotal .Hebrew v0_33 = 2210 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:35 (Pym 59, 4909). -/
def v0_34 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Dalet, .Vav, .Resh],
    [.He, .Resh, .Ayin],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 59 ∧ verseTotal .Hebrew v0_34 = 4909 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:36 (Pym 65, 3953). -/
def v0_35 : VerseOf .Hebrew := [
    [.Zayin, .Vav, .Lamed, .Tav, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Yod, .Resh, .Alef, .Nun, .He],
    [.Vav, .Lamed, .Vav],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .He],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 65 ∧ verseTotal .Hebrew v0_35 = 3953 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:37 (Pym 35, 2236). -/
def v0_36 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Yod],
    [.He, .Tav, .Alef, .Nun, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Lamed, .Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Alef],
    [.Shin, .MemFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 35 ∧ verseTotal .Hebrew v0_36 = 2236 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:38 (Pym 52, 2887). -/
def v0_37 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.He, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Alef, .Tav, .Vav],
    [.Het, .Zayin, .Qof],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Nun, .Het, .Lamed, .Nun, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 52 ∧ verseTotal .Hebrew v0_37 = 2887 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:39 (Pym 73, 4093). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Pe, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Bet, .Zayin],
    [.Yod, .He, .Yod, .He],
    [.Vav, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Resh, .Ayin],
    [.He, .Mem, .He],
    [.Yod, .Bet, .Alef, .Vav],
    [.Shin, .Mem, .He],
    [.Vav, .Lamed, .He, .MemFinal],
    [.Alef, .Tav, .Nun, .Nun, .He],
    [.Vav, .He, .MemFinal],
    [.Yod, .Yod, .Resh, .Shin, .Vav, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 73 ∧ verseTotal .Hebrew v0_38 = 4093 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:40 (Pym 28, 1491). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Pe, .Nun, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Samekh, .Ayin, .Vav],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 28 ∧ verseTotal .Hebrew v0_39 = 1491 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:41 (Pym 94, 5808). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Nun, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Ayin, .Lamed, .He],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Nun, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Tav, .Het, .Gimel, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .Vav],
    [.Vav, .Tav, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Lamed, .Tav],
    [.He, .He, .Resh, .He]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 94 ∧ verseTotal .Hebrew v0_40 = 5808 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:42 (Pym 63, 3042). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Lamed, .Het, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .Nun, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Nun, .Gimel, .Pe, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 63 ∧ verseTotal .Hebrew v0_41 = 3042 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:43 (Pym 45, 3520). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Zayin, .Dalet, .Vav],
    [.Vav, .Tav, .Ayin, .Lamed, .Vav],
    [.He, .He, .Resh, .He]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 45 ∧ verseTotal .Hebrew v0_42 = 3520 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:44 (Pym 73, 5891). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .He, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Tav, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Dalet],
    [.Het, .Resh, .Mem, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 73 ∧ verseTotal .Hebrew v0_43 = 5891 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:45 (Pym 46, 2220). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Bet, .Vav],
    [.Vav, .Tav, .Bet, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Alef, .Zayin, .Yod, .NunFinal],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 46 ∧ verseTotal .Hebrew v0_44 = 2220 := ⟨rfl, rfl⟩

/-- Deuteronomy 1:46 (Pym 30, 2845). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Bet, .Vav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet, .Tav, .MemFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 30 ∧ verseTotal .Hebrew v0_45 = 2845 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:1 (Pym 56, 3498). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .NunFinal],
    [.Vav, .Nun, .Samekh, .Ayin],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Nun, .Samekh, .Bet],
    [.Alef, .Tav],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 56 ∧ verseTotal .Hebrew v0_46 = 3498 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:2 (Pym 16, 595). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 16 ∧ verseTotal .Hebrew v0_47 = 595 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:3 (Pym 25, 1433). -/
def v0_48 : VerseOf .Hebrew := [
    [.Resh, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Samekh, .Bet],
    [.Alef, .Tav],
    [.He, .He, .Resh],
    [.He, .Zayin, .He],
    [.Pe, .Nun, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Tsadi, .Pe, .Nun, .He]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 25 ∧ verseTotal .Hebrew v0_48 = 1433 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:4 (Pym 66, 4575). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Tsadi, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Kaf, .MemFinal],
    [.Vav, .Nun, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 66 ∧ verseTotal .Hebrew v0_49 = 4575 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:5 (Pym 57, 5723). -/
def v0_50 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tav, .Gimel, .Resh, .Vav],
    [.Bet, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .Tsadi, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Shin, .He],
    [.Lamed, .Ayin, .Shin, .Vav],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 57 ∧ verseTotal .Hebrew v0_50 = 5723 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:6 (Pym 46, 4663). -/
def v0_51 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Lamed],
    [.Tav, .Shin, .Bet, .Resh, .Vav],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Kaf, .Resh, .Vav],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Shin, .Tav, .Yod, .Tav, .MemFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 46 ∧ verseTotal .Hebrew v0_51 = 4663 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:7 (Pym 78, 3947). -/
def v0_52 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Resh, .Kaf, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Yod, .Dalet, .Ayin],
    [.Lamed, .Kaf, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Gimel, .Dalet, .Lamed],
    [.He, .Zayin, .He],
    [.Zayin, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Het, .Samekh, .Resh, .Tav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 78 ∧ verseTotal .Hebrew v0_52 = 3947 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:8 (Pym 73, 4762). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Ayin, .Bet, .Resh],
    [.Mem, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Yod, .Resh],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Mem, .Alef, .Yod, .Lamed, .Tav],
    [.Vav, .Mem, .Ayin, .Tsadi, .Yod, .NunFinal],
    [.Gimel, .Bet, .Resh],
    [.Vav, .Nun, .Pe, .NunFinal],
    [.Vav, .Nun, .Ayin, .Bet, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 73 ∧ verseTotal .Hebrew v0_53 = 4762 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:9 (Pym 76, 6327). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Tsadi, .Resh],
    [.Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .Gimel, .Resh],
    [.Bet, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Resh, .Tsadi, .Vav],
    [.Yod, .Resh, .Shin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Tet],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Resh],
    [.Yod, .Resh, .Shin, .He]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 76 ∧ verseTotal .Hebrew v0_54 = 6327 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:10 (Pym 34, 1528). -/
def v0_55 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Ayin, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Resh, .Bet],
    [.Vav, .Resh, .MemFinal],
    [.Kaf, .Ayin, .Nun, .Qof, .Yod, .MemFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 34 ∧ verseTotal .Hebrew v0_55 = 1528 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:11 (Pym 39, 1660). -/
def v0_56 : VerseOf .Hebrew := [
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Yod, .Het, .Shin, .Bet, .Vav],
    [.Alef, .PeFinal],
    [.He, .MemFinal],
    [.Kaf, .Ayin, .Nun, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Alef, .Bet, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 39 ∧ verseTotal .Hebrew v0_56 = 1660 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:12 (Pym 90, 7978). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Ayin, .Yod, .Resh],
    [.Yod, .Shin, .Bet, .Vav],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Yod, .Yod, .Resh, .Shin, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Yod, .Dalet, .Vav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Tav, .Het, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Resh, .Shin, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 90 ∧ verseTotal .Hebrew v0_57 = 7978 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:13 (Pym 35, 2723). -/
def v0_58 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Qof, .Mem, .Vav],
    [.Vav, .Ayin, .Bet, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed],
    [.Zayin, .Resh, .Dalet],
    [.Vav, .Nun, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed],
    [.Zayin, .Resh, .Dalet]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 35 ∧ verseTotal .Hebrew v0_58 = 2723 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:14 (Pym 97, 7290). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Nun, .Vav],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed],
    [.Zayin, .Resh, .Dalet],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Shin, .Nun, .He],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Vav, .Resh],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Mem, .Qof, .Resh, .Bet],
    [.He, .Mem, .Het, .Nun, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 97 ∧ verseTotal .Hebrew v0_59 = 7290 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:15 (Pym 33, 1670). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .MemFinal],
    [.Lamed, .He, .Mem, .MemFinal],
    [.Mem, .Qof, .Resh, .Bet],
    [.He, .Mem, .Het, .Nun, .He],
    [.Ayin, .Dalet],
    [.Tav, .Mem, .MemFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 33 ∧ verseTotal .Hebrew v0_60 = 1670 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:16 (Pym 34, 2470). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Mem, .Qof, .Resh, .Bet],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 34 ∧ verseTotal .Hebrew v0_61 = 2470 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:17 (Pym 16, 560). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 16 ∧ verseTotal .Hebrew v0_62 = 560 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:18 (Pym 24, 1901). -/
def v0_63 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Ayin, .Bet, .Resh],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.Ayin, .Resh]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 24 ∧ verseTotal .Hebrew v0_63 = 1901 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:19 (Pym 72, 6038). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Tav, .Tsadi, .Resh, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .Gimel, .Resh],
    [.Bet, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Yod, .Resh, .Shin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Tet],
    [.Nun, .Tav, .Tav, .Yod, .He],
    [.Yod, .Resh, .Shin, .He]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 72 ∧ verseTotal .Hebrew v0_64 = 6038 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:20 (Pym 54, 3048). -/
def v0_65 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Tav, .Het, .Shin, .Bet],
    [.Alef, .PeFinal],
    [.He, .Vav, .Alef],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Mem, .Nun, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Zayin, .Mem, .Zayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 54 ∧ verseTotal .Hebrew v0_65 = 3048 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:21 (Pym 50, 3296). -/
def v0_66 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Resh, .Bet],
    [.Vav, .Resh, .MemFinal],
    [.Kaf, .Ayin, .Nun, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Tav, .Het, .Tav, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 50 ∧ verseTotal .Hebrew v0_66 = 3296 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:22 (Pym 69, 5912). -/
def v0_67 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Yod],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Tav, .Het, .Tav, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 69 ∧ verseTotal .Hebrew v0_67 = 5912 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:23 (Pym 56, 4233). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Vav, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Zayin, .He],
    [.Kaf, .Pe, .Tav, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .Kaf, .Pe, .Tav, .Vav, .Resh],
    [.He, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Tav, .Het, .Tav, .MemFinal]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 56 ∧ verseTotal .Hebrew v0_68 = 4233 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:24 (Pym 75, 5697). -/
def v0_69 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .Vav],
    [.Samekh, .Ayin, .Vav],
    [.Vav, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.He, .Het, .Lamed],
    [.Resh, .Shin],
    [.Vav, .He, .Tav, .Gimel, .Resh],
    [.Bet, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 75 ∧ verseTotal .Hebrew v0_69 = 5697 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:25 (Pym 69, 5203). -/
def v0_70 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Het, .Lamed],
    [.Tav, .Tav],
    [.Pe, .Het, .Dalet, .KafFinal],
    [.Vav, .Yod, .Resh, .Alef, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Shin, .Mem, .Ayin, .KafFinal],
    [.Vav, .Resh, .Gimel, .Zayin, .Vav],
    [.Vav, .Het, .Lamed, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 69 ∧ verseTotal .Hebrew v0_70 = 5203 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:26 (Pym 48, 2806). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Qof, .Dalet, .Mem, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 48 ∧ verseTotal .Hebrew v0_71 = 2806 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:27 (Pym 37, 1885). -/
def v0_72 : VerseOf .Hebrew := [
    [.Alef, .Ayin, .Bet, .Resh, .He],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .Vav, .Resh],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 37 ∧ verseTotal .Hebrew v0_72 = 1885 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:28 (Pym 50, 4739). -/
def v0_73 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Lamed],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Tav, .Shin, .Bet, .Resh, .Nun, .Yod],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Vav, .Shin, .Tav, .Yod, .Tav, .Yod],
    [.Resh, .Qof],
    [.Alef, .Ayin, .Bet, .Resh, .He],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 50 ∧ verseTotal .Hebrew v0_73 = 4739 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:29 (Pym 84, 6133). -/
def v0_74 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Mem, .Vav, .Alef, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 84 ∧ verseTotal .Hebrew v0_74 = 6133 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:30 (Pym 75, 3826). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.He, .Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.He, .Qof, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het, .Vav],
    [.Vav, .Alef, .Mem, .TsadiFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Tav, .Vav],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 75 ∧ verseTotal .Hebrew v0_75 = 3826 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:31 (Pym 55, 5377). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Resh, .Alef, .He],
    [.He, .Het, .Lamed, .Tav, .Yod],
    [.Tav, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.He, .Het, .Lamed],
    [.Resh, .Shin],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 55 ∧ verseTotal .Hebrew v0_76 = 5377 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:32 (Pym 34, 1469). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .He, .Tsadi, .He]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 34 ∧ verseTotal .Hebrew v0_77 = 1469 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:33 (Pym 42, 2352). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 42 ∧ verseTotal .Hebrew v0_78 = 2352 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:34 (Pym 57, 4469). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .Vav],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Nun, .Het, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Tav, .MemFinal],
    [.Vav, .He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Tet, .PeFinal],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Resh, .Nun, .Vav],
    [.Shin, .Resh, .Yod, .Dalet]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 57 ∧ verseTotal .Hebrew v0_79 = 4469 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:35 (Pym 32, 1817). -/
def v0_80 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Bet, .He, .Mem, .He],
    [.Bet, .Zayin, .Zayin, .Nun, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Shin, .Lamed, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Kaf, .Dalet, .Nun, .Vav]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 32 ∧ verseTotal .Hebrew v0_80 = 1817 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:36 (Pym 85, 6447). -/
def v0_81 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Resh, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Het, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Qof, .Resh, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Gimel, .Bet, .He],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 85 ∧ verseTotal .Hebrew v0_81 = 6447 := ⟨rfl, rfl⟩

/-- Deuteronomy 2:37 (Pym 56, 3129). -/
def v0_82 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Bet, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Yod, .Bet, .Qof],
    [.Vav, .Ayin, .Resh, .Yod],
    [.He, .He, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 56 ∧ verseTotal .Hebrew v0_82 = 3129 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:1 (Pym 56, 2965). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .NunFinal],
    [.Vav, .Nun, .Ayin, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Dalet, .Resh, .Ayin, .Yod]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 56 ∧ verseTotal .Hebrew v0_83 = 2965 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:2 (Pym 90, 7797). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 90 ∧ verseTotal .Hebrew v0_84 = 7797 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:3 (Pym 63, 3878). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Nun, .Kaf, .He, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Resh, .Yod, .Dalet]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 63 ∧ verseTotal .Hebrew v0_85 = 3878 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:4 (Pym 72, 5498). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .Vav],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Qof, .Resh, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het, .Nun, .Vav],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.Kaf, .Lamed],
    [.Het, .Bet, .Lamed],
    [.Alef, .Resh, .Gimel, .Bet],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Ayin, .Vav, .Gimel],
    [.Bet, .Bet, .Shin, .NunFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 72 ∧ verseTotal .Hebrew v0_86 = 5498 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:5 (Pym 51, 2803). -/
def v0_87 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Het, .Vav, .Mem, .He],
    [.Gimel, .Bet, .He, .He],
    [.Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Yod, .Het],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Ayin, .Resh, .Yod],
    [.He, .Pe, .Resh, .Zayin, .Yod],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 51 ∧ verseTotal .Hebrew v0_87 = 2803 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:6 (Pym 52, 3890). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Resh, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Lamed, .Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.He, .Het, .Resh, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Tav, .MemFinal],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Tet, .PeFinal]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 52 ∧ verseTotal .Hebrew v0_88 = 3890 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:7 (Pym 25, 961). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Shin, .Lamed, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Zayin, .Vav, .Nun, .Vav],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 25 ∧ verseTotal .Hebrew v0_89 = 961 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:8 (Pym 61, 4176). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Het],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Yod, .Dalet],
    [.Shin, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Resh],
    [.Het, .Resh, .Mem, .Vav, .NunFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 61 ∧ verseTotal .Hebrew v0_90 = 4176 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:9 (Pym 38, 2590). -/
def v0_91 : VerseOf .Hebrew := [
    [.Tsadi, .Yod, .Dalet, .Nun, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Shin, .Resh, .Yod, .NunFinal],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Nun, .Yod, .Resh]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 38 ∧ verseTotal .Hebrew v0_91 = 2590 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:10 (Pym 52, 3189). -/
def v0_92 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Yod, .Shin, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .Shin, .NunFinal],
    [.Ayin, .Dalet],
    [.Samekh, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Dalet, .Resh, .Ayin, .Yod],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Ayin, .Vav, .Gimel],
    [.Bet, .Bet, .Shin, .NunFinal]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 52 ∧ verseTotal .Hebrew v0_92 = 3189 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:11 (Pym 90, 7860). -/
def v0_93 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Qof],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Nun, .Shin, .Alef, .Resh],
    [.Mem, .Yod, .Tav, .Resh],
    [.He, .Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Ayin, .Resh, .Shin, .Vav],
    [.Ayin, .Resh, .Shin],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.He, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Resh, .Bet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Tav, .Shin, .Ayin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .Kaf, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet, .He],
    [.Bet, .Alef, .Mem, .Tav],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 90 ∧ verseTotal .Hebrew v0_93 = 7860 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:12 (Pym 72, 5676). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Yod, .Resh, .Shin, .Nun, .Vav],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Resh, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Resh],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Ayin, .Resh, .Yod, .Vav],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Gimel, .Dalet, .Yod]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 72 ∧ verseTotal .Hebrew v0_94 = 5676 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:13 (Pym 73, 5147). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .Shin, .NunFinal],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Ayin, .Vav, .Gimel],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Kaf, .Lamed],
    [.Het, .Bet, .Lamed],
    [.He, .Alef, .Resh, .Gimel, .Bet],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Bet, .Shin, .NunFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 73 ∧ verseTotal .Hebrew v0_95 = 5147 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:14 (Pym 78, 5442). -/
def v0_96 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Bet, .Lamed],
    [.Alef, .Resh, .Gimel, .Bet],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Gimel, .Shin, .Vav, .Resh, .Yod],
    [.Vav, .He, .Mem, .Ayin, .Kaf, .Tav, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Shin, .NunFinal],
    [.Het, .Vav, .Tav],
    [.Yod, .Alef, .Yod, .Resh],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 78 ∧ verseTotal .Hebrew v0_96 = 5442 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:15 (Pym 17, 1679). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Kaf, .Yod, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 17 ∧ verseTotal .Hebrew v0_97 = 1679 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:16 (Pym 66, 3003). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Gimel, .Dalet, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Tav, .Vav, .KafFinal],
    [.He, .Nun, .Het, .Lamed],
    [.Vav, .Gimel, .Bet, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .Bet, .Qof],
    [.He, .Nun, .Het, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 66 ∧ verseTotal .Hebrew v0_98 = 3003 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:17 (Pym 54, 3785). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Bet, .He],
    [.Vav, .He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Gimel, .Bet, .Lamed],
    [.Mem, .Kaf, .Nun, .Resh, .Tav],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Dalet, .Tav],
    [.He, .Pe, .Samekh, .Gimel, .He],
    [.Mem, .Zayin, .Resh, .Het, .He]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 54 ∧ verseTotal .Hebrew v0_99 = 3785 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:18 (Pym 86, 5965). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tsadi, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Het, .Lamed, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Tav, .Ayin, .Bet, .Resh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 86 ∧ verseTotal .Hebrew v0_100 = 5965 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:19 (Pym 54, 4253). -/
def v0_101 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Nun, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tet, .Pe, .Kaf, .MemFinal],
    [.Vav, .Mem, .Qof, .Nun, .Kaf, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Qof, .Nun, .He],
    [.Resh, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Ayin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 54 ∧ verseTotal .Hebrew v0_101 = 4253 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:20 (Pym 89, 7382). -/
def v0_102 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Yod, .Resh, .Shin, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 89 ∧ verseTotal .Hebrew v0_102 = 7382 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:21 (Pym 100, 7507). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Vav, .Ayin],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.He, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Bet, .Resh],
    [.Shin, .Mem, .He]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 100 ∧ verseTotal .Hebrew v0_103 = 7507 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:22 (Pym 31, 1085). -/
def v0_104 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Nun, .Lamed, .Het, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 31 ∧ verseTotal .Hebrew v0_104 = 1085 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:23 (Pym 23, 1332). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Het, .Nun, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 23 ∧ verseTotal .Hebrew v0_105 = 1332 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:24 (Pym 83, 6385). -/
def v0_106 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.He, .Het, .Lamed, .Vav, .Tav],
    [.Lamed, .He, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.He, .Het, .Zayin, .Qof, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Kaf, .Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Vav, .Kaf, .Gimel, .Bet, .Vav, .Resh, .Tav, .KafFinal]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 83 ∧ verseTotal .Hebrew v0_106 = 6385 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:25 (Pym 52, 2708). -/
def v0_107 : VerseOf .Hebrew := [
    [.Alef, .Ayin, .Bet, .Resh, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .He, .Resh],
    [.He, .Tet, .Vav, .Bet],
    [.He, .Zayin, .He],
    [.Vav, .He, .Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 52 ∧ verseTotal .Hebrew v0_107 = 2708 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:26 (Pym 65, 3169). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Ayin, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod],
    [.Lamed, .Mem, .Ayin, .Nun, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Resh, .Bet],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Samekh, .PeFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 65 ∧ verseTotal .Hebrew v0_108 = 3169 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:27 (Pym 67, 4083). -/
def v0_109 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Samekh, .Gimel, .He],
    [.Vav, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Yod, .Mem, .He],
    [.Vav, .Tsadi, .Pe, .Nun, .He],
    [.Vav, .Tav, .Yod, .Mem, .Nun, .He],
    [.Vav, .Mem, .Zayin, .Resh, .Het, .He],
    [.Vav, .Resh, .Alef, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 67 ∧ verseTotal .Hebrew v0_109 = 4083 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:28 (Pym 67, 4177). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Het, .Zayin, .Qof, .He, .Vav],
    [.Vav, .Alef, .Mem, .Tsadi, .He, .Vav],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Nun, .Het, .Yod, .Lamed],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 67 ∧ verseTotal .Hebrew v0_110 = 4177 := ⟨rfl, rfl⟩

/-- Deuteronomy 3:29 (Pym 18, 1218). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Bet],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Mem, .Vav, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Pe, .Ayin, .Vav, .Resh]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 18 ∧ verseTotal .Hebrew v0_111 = 1218 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:1 (Pym 97, 8462). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Lamed, .Mem, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Yod, .Vav],
    [.Vav, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 97 ∧ verseTotal .Hebrew v0_112 = 8462 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:2 (Pym 74, 5747). -/
def v0_113 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Gimel, .Resh, .Ayin, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 74 ∧ verseTotal .Hebrew v0_113 = 5747 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:3 (Pym 75, 5017). -/
def v0_114 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Ayin, .Lamed],
    [.Pe, .Ayin, .Vav, .Resh],
    [.He, .Shin, .Mem, .Yod, .Dalet, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 75 ∧ verseTotal .Hebrew v0_114 = 5017 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:4 (Pym 33, 981). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.He, .Dalet, .Bet, .Qof, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 33 ∧ verseTotal .Hebrew v0_115 = 981 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:5 (Pym 72, 6294). -/
def v0_116 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Lamed, .Mem, .Dalet, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .NunFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 72 ∧ verseTotal .Hebrew v0_116 = 6294 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:6 (Pym 91, 5811). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Het, .Kaf, .Mem, .Tav, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .Nun, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Resh, .Qof],
    [.Ayin, .MemFinal],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Nun, .Bet, .Vav, .NunFinal],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Zayin, .He]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 91 ∧ verseTotal .Hebrew v0_117 = 5811 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:7 (Pym 53, 1768). -/
def v0_118 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Qof, .Resh, .Alef, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 53 ∧ verseTotal .Hebrew v0_118 = 1768 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:8 (Pym 63, 4014). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 63 ∧ verseTotal .Hebrew v0_119 = 4014 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:9 (Pym 87, 5817). -/
def v0_120 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Shin, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Mem, .Alef, .Dalet],
    [.Pe, .NunFinal],
    [.Tav, .Shin, .Kaf, .Het],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Pe, .NunFinal],
    [.Yod, .Samekh, .Vav, .Resh, .Vav],
    [.Mem, .Lamed, .Bet, .Bet, .KafFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .KafFinal],
    [.Vav, .He, .Vav, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .KafFinal]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 87 ∧ verseTotal .Hebrew v0_120 = 5817 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:10 (Pym 115, 6501). -/
def v0_121 : VerseOf .Hebrew := [
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Dalet, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .Qof, .He, .Lamed],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Shin, .Mem, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Mem, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Lamed, .Mem, .Dalet, .Vav, .NunFinal]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 115 ∧ verseTotal .Hebrew v0_121 = 6501 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:11 (Pym 50, 4534). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Bet, .Vav, .NunFinal],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet, .Vav, .NunFinal],
    [.Tav, .Het, .Tav],
    [.He, .He, .Resh],
    [.Vav, .He, .He, .Resh],
    [.Bet, .Ayin, .Resh],
    [.Bet, .Alef, .Shin],
    [.Ayin, .Dalet],
    [.Lamed, .Bet],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Het, .Shin, .KafFinal],
    [.Ayin, .Nun, .NunFinal],
    [.Vav, .Ayin, .Resh, .Pe, .Lamed]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 50 ∧ verseTotal .Hebrew v0_122 = 4534 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:12 (Pym 60, 3882). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Vav, .Nun, .He],
    [.Alef, .Yod, .Nun, .Kaf, .MemFinal],
    [.Resh, .Alef, .Yod, .MemFinal],
    [.Zayin, .Vav, .Lamed, .Tav, .Yod],
    [.Qof, .Vav, .Lamed]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 60 ∧ verseTotal .Hebrew v0_123 = 3882 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:13 (Pym 59, 5717). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Tav, .Bet, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Het, .Vav, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 59 ∧ verseTotal .Hebrew v0_124 = 5717 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:14 (Pym 69, 6379). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Yod],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Lamed, .Mem, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Tav, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 69 ∧ verseTotal .Hebrew v0_125 = 6379 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:15 (Pym 61, 4649). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Tav, .Mem, .Vav, .Nun, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 61 ∧ verseTotal .Hebrew v0_126 = 4649 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:16 (Pym 44, 4709). -/
def v0_127 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Tav, .Shin, .Het, .Tav, .Vav, .NunFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Pe, .Samekh, .Lamed],
    [.Tav, .Mem, .Vav, .Nun, .Tav],
    [.Kaf, .Lamed],
    [.Samekh, .Mem, .Lamed],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Vav],
    [.Nun, .Qof, .Bet, .He]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 44 ∧ verseTotal .Hebrew v0_127 = 4709 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:17 (Pym 44, 4645). -/
def v0_128 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Kaf, .Nun, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Vav, .PeFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 44 ∧ verseTotal .Hebrew v0_128 = 4645 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:18 (Pym 40, 4190). -/
def v0_129 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Mem, .Shin],
    [.Bet, .Alef, .Dalet, .Mem, .He],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Gimel, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 40 ∧ verseTotal .Hebrew v0_129 = 4190 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:19 (Pym 113, 9608). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Pe, .NunFinal],
    [.Tav, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.He, .Shin, .Mem, .Yod, .Mem, .He],
    [.Vav, .Resh, .Alef, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Resh, .Het],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Dalet, .Het, .Tav],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 113 ∧ verseTotal .Hebrew v0_130 = 9608 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:20 (Pym 57, 2948). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Qof, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Vav, .Resh],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 57 ∧ verseTotal .Hebrew v0_131 = 2948 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:21 (Pym 81, 4839). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Tav, .Alef, .Nun, .PeFinal],
    [.Bet, .Yod],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Nun, .Het, .Lamed, .He]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 81 ∧ verseTotal .Hebrew v0_132 = 4839 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:22 (Pym 61, 5182). -/
def v0_133 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Yod, .Nun, .Nun, .Yod],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 61 ∧ verseTotal .Hebrew v0_133 = 5182 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:23 (Pym 75, 6682). -/
def v0_134 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Shin, .Kaf, .Het, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Pe, .Samekh, .Lamed],
    [.Tav, .Mem, .Vav, .Nun, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 75 ∧ verseTotal .Hebrew v0_134 = 6682 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:24 (Pym 25, 673). -/
def v0_135 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Qof, .Nun, .Alef]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 25 ∧ verseTotal .Hebrew v0_135 = 673 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:25 (Pym 82, 6134). -/
def v0_136 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Vav, .Lamed, .Yod, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Nun, .Vav, .Shin, .Nun, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Shin, .Het, .Tav, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Pe, .Samekh, .Lamed],
    [.Tav, .Mem, .Vav, .Nun, .Tav],
    [.Kaf, .Lamed],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Vav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 82 ∧ verseTotal .Hebrew v0_136 = 6134 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:26 (Pym 102, 8622). -/
def v0_137 : VerseOf .Hebrew := [
    [.He, .Ayin, .Yod, .Dalet, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Dalet],
    [.Tav, .Alef, .Bet, .Dalet, .Vav, .NunFinal],
    [.Mem, .He, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Resh, .Yod, .Kaf, .NunFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.He, .Shin, .Mem, .Dalet],
    [.Tav, .Shin, .Mem, .Dalet, .Vav, .NunFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 102 ∧ verseTotal .Hebrew v0_137 = 8622 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:27 (Pym 55, 4129). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Yod, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Resh, .Tav, .MemFinal],
    [.Mem, .Tav, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .He, .Gimel],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Shin, .Mem, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 55 ∧ verseTotal .Hebrew v0_138 = 4129 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:28 (Pym 65, 3432). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .TsadiFinal],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Yod, .Het, .NunFinal]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 65 ∧ verseTotal .Hebrew v0_139 = 3432 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:29 (Pym 48, 3862). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Shin, .Tav, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Mem, .Tsadi, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Tav, .Dalet, .Resh, .Shin, .Nun, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 48 ∧ verseTotal .Hebrew v0_140 = 3862 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:30 (Pym 58, 3411). -/
def v0_141 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .Tsadi, .Alef, .Vav, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Tav],
    [.Ayin, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Lamed, .Vav]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 58 ∧ verseTotal .Hebrew v0_141 = 3411 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:31 (Pym 60, 4352). -/
def v0_142 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Resh, .Het, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Pe, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Het, .Yod, .Tav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Kaf, .Het],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 60 ∧ verseTotal .Hebrew v0_142 = 4352 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:32 (Pym 106, 5512). -/
def v0_143 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Alef, .Lamed],
    [.Nun, .Alef],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Mem, .Qof, .Tsadi, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Nun, .He, .Yod, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Zayin, .He],
    [.Alef, .Vav],
    [.He, .Nun, .Shin, .Mem, .Ayin],
    [.Kaf, .Mem, .He, .Vav]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 106 ∧ verseTotal .Hebrew v0_143 = 5512 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:33 (Pym 40, 3536). -/
def v0_144 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Ayin],
    [.Ayin, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Het, .Yod]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 40 ∧ verseTotal .Hebrew v0_144 = 3536 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:34 (Pym 120, 5871). -/
def v0_145 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.He, .Nun, .Samekh, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Qof, .Het, .Tav],
    [.Lamed, .Vav],
    [.Gimel, .Vav, .Yod],
    [.Mem, .Qof, .Resh, .Bet],
    [.Gimel, .Vav, .Yod],
    [.Bet, .Mem, .Samekh, .Tav],
    [.Bet, .Alef, .Tav, .Tav],
    [.Vav, .Bet, .Mem, .Vav, .Pe, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Bet, .Mem, .Vav, .Resh, .Alef, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 120 ∧ verseTotal .Hebrew v0_145 = 5871 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:35 (Pym 37, 1898). -/
def v0_146 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.He, .Resh, .Alef, .Tav],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 37 ∧ verseTotal .Hebrew v0_146 = 1898 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:36 (Pym 62, 4986). -/
def v0_147 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Qof, .Lamed, .Vav],
    [.Lamed, .Yod, .Samekh, .Resh, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Resh, .Alef, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Vav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 62 ∧ verseTotal .Hebrew v0_147 = 4986 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:37 (Pym 56, 3201). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Yod],
    [.Alef, .He, .Bet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Bet, .Zayin, .Resh, .Ayin, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Vav, .Tsadi, .Alef, .KafFinal],
    [.Bet, .Pe, .Nun, .Yod, .Vav],
    [.Bet, .Kaf, .Het, .Vav],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 56 ∧ verseTotal .Hebrew v0_148 = 3201 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:38 (Pym 57, 3119). -/
def v0_149 : VerseOf .Hebrew := [
    [.Lamed, .He, .Vav, .Resh, .Yod, .Shin],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef, .KafFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 57 ∧ verseTotal .Hebrew v0_149 = 3119 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:39 (Pym 61, 3471). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 61 ∧ verseTotal .Hebrew v0_150 = 3471 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:40 (Pym 100, 6548). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.Het, .Qof, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Alef, .Resh, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 100 ∧ verseTotal .Hebrew v0_151 = 6548 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:41 (Pym 34, 2802). -/
def v0_152 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Bet, .Dalet, .Yod, .Lamed],
    [.Mem, .Shin, .He],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Shin, .Mem, .Shin]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 34 ∧ verseTotal .Hebrew v0_152 = 2802 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:42 (Pym 72, 5457). -/
def v0_153 : VerseOf .Hebrew := [
    [.Lamed, .Nun, .Samekh],
    [.Shin, .Mem, .He],
    [.Resh, .Vav, .Tsadi, .Het],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Tsadi, .Het],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Bet, .Bet, .Lamed, .Yod],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Shin, .Nun, .Alef],
    [.Lamed, .Vav],
    [.Mem, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal],
    [.Vav, .Nun, .Samekh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed],
    [.Vav, .Het, .Yod]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 72 ∧ verseTotal .Hebrew v0_153 = 5457 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:43 (Pym 58, 4572). -/
def v0_154 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Bet, .Tsadi, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Mem, .Yod, .Shin, .Resh],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Mem, .Tav],
    [.Bet, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Gimel, .Dalet, .Yod],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Vav, .Lamed, .NunFinal],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Lamed, .Mem, .Nun, .Shin, .Yod]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 58 ∧ verseTotal .Hebrew v0_154 = 4572 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:44 (Pym 29, 2989). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Mem, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 29 ∧ verseTotal .Hebrew v0_155 = 2989 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:45 (Pym 51, 3813). -/
def v0_156 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Ayin, .Dalet, .Tav],
    [.Vav, .He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 51 ∧ verseTotal .Hebrew v0_156 = 3813 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:46 (Pym 81, 5795). -/
def v0_157 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Mem, .Vav, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Mem, .Shin, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 81 ∧ verseTotal .Hebrew v0_157 = 5795 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:47 (Pym 59, 5109). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 59 ∧ verseTotal .Hebrew v0_158 = 5109 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:48 (Pym 37, 3312). -/
def v0_159 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Resh, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Resh],
    [.Shin, .Yod, .Alef, .NunFinal],
    [.He, .Vav, .Alef],
    [.Het, .Resh, .Mem, .Vav, .NunFinal]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 37 ∧ verseTotal .Hebrew v0_159 = 3312 := ⟨rfl, rfl⟩

/-- Deuteronomy 4:49 (Pym 43, 3217). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Dalet, .Tav],
    [.He, .Pe, .Samekh, .Gimel, .He]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 43 ∧ verseTotal .Hebrew v0_160 = 3217 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:1 (Pym 92, 7789). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Lamed, .Mem, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Tav, .MemFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 92 ∧ verseTotal .Hebrew v0_161 = 7789 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:2 (Pym 25, 1738). -/
def v0_162 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Resh, .Tav],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 25 ∧ verseTotal .Hebrew v0_162 = 1738 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:3 (Pym 56, 3936). -/
def v0_163 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Alef, .Lamed, .He],
    [.Pe, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 56 ∧ verseTotal .Hebrew v0_163 = 3936 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:4 (Pym 30, 1743). -/
def v0_164 : VerseOf .Hebrew := [
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Bet, .Pe, .Nun, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Bet, .He, .Resh],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 30 ∧ verseTotal .Hebrew v0_164 = 1743 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:5 (Pym 74, 3917). -/
def v0_165 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Alef, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Lamed, .Yod, .Tav, .MemFinal],
    [.Bet, .He, .Resh],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 74 ∧ verseTotal .Hebrew v0_165 = 3917 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:6 (Pym 41, 2495). -/
def v0_166 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 41 ∧ verseTotal .Hebrew v0_166 = 2495 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:7 (Pym 23, 696). -/
def v0_167 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 23 ∧ verseTotal .Hebrew v0_167 = 696 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:8 (Pym 58, 6066). -/
def v0_168 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Pe, .Samekh, .Lamed],
    [.Kaf, .Lamed],
    [.Tav, .Mem, .Vav, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 58 ∧ verseTotal .Hebrew v0_168 = 6066 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:9 (Pym 76, 4689). -/
def v0_169 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Qof, .Nun, .Alef],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Nun, .Alef, .Yod]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 76 ∧ verseTotal .Hebrew v0_169 = 4689 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:10 (Pym 29, 1820). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Lamed, .Alef, .He, .Bet, .Yod],
    [.Vav, .Lamed, .Shin, .Mem, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Vav]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 29 ∧ verseTotal .Hebrew v0_170 = 1820 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:11 (Pym 51, 4451). -/
def v0_171 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Alef],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Lamed, .Shin, .Vav, .Alef]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 51 ∧ verseTotal .Hebrew v0_171 = 4451 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:12 (Pym 34, 2879). -/
def v0_172 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Vav, .Resh],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Lamed, .Qof, .Dalet, .Shin, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 34 ∧ verseTotal .Hebrew v0_172 = 2879 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:13 (Pym 24, 2923). -/
def v0_173 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .KafFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 24 ∧ verseTotal .Hebrew v0_173 = 2923 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:14 (Pym 109, 7290). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Shin, .Bet, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .KafFinal],
    [.Vav, .Bet, .Tav, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .Shin, .Vav, .Resh, .KafFinal],
    [.Vav, .Het, .Mem, .Resh, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .He, .Mem, .Tav, .KafFinal],
    [.Vav, .Gimel, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Nun, .Vav, .Het],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Kaf, .Mem, .Vav, .KafFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 109 ∧ verseTotal .Hebrew v0_174 = 7290 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:15 (Pym 87, 5285). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.He, .Yod, .Yod, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Bet, .Zayin, .Resh, .Ayin],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Tsadi, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 87 ∧ verseTotal .Hebrew v0_175 = 5285 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:16 (Pym 80, 3793). -/
def v0_176 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Alef, .Resh, .Yod, .Kaf, .NunFinal],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 80 ∧ verseTotal .Hebrew v0_176 = 3793 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:17 (Pym 6, 729). -/
def v0_177 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Resh, .Tsadi, .Het]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 6 ∧ verseTotal .Hebrew v0_177 = 729 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:18 (Pym 7, 568). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Nun, .Alef, .PeFinal]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 7 ∧ verseTotal .Hebrew v0_178 = 568 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:19 (Pym 7, 492). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Gimel, .Nun, .Bet]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 7 ∧ verseTotal .Hebrew v0_179 = 492 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:20 (Pym 16, 1235). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Nun, .He],
    [.Bet, .Resh, .Ayin, .KafFinal],
    [.Ayin, .Dalet],
    [.Shin, .Vav, .Alef]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 16 ∧ verseTotal .Hebrew v0_180 = 1235 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:21 (Pym 60, 5536). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Mem, .Dalet],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tav, .Alef, .Vav, .He],
    [.Bet, .Yod, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Shin, .Dalet, .He, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Mem, .Tav, .Vav],
    [.Shin, .Vav, .Resh, .Vav],
    [.Vav, .Het, .Mem, .Resh, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Resh, .Ayin, .KafFinal]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 60 ∧ verseTotal .Hebrew v0_181 = 5536 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:22 (Pym 88, 5148). -/
def v0_182 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed, .Kaf, .MemFinal],
    [.Bet, .He, .Resh],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Vav, .He, .Ayin, .Resh, .Pe, .Lamed],
    [.Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .PeFinal],
    [.Vav, .Yod, .Kaf, .Tav, .Bet, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 88 ∧ verseTotal .Hebrew v0_182 = 5148 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:23 (Pym 63, 4633). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Vav, .Lamed],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Het, .Shin, .KafFinal],
    [.Vav, .He, .He, .Resh],
    [.Bet, .Ayin, .Resh],
    [.Bet, .Alef, .Shin],
    [.Vav, .Tav, .Qof, .Resh, .Bet, .Vav, .NunFinal],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Zayin, .Qof, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 63 ∧ verseTotal .Hebrew v0_183 = 4633 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:24 (Pym 86, 4914). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Vav],
    [.He, .NunFinal],
    [.He, .Resh, .Alef, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.Qof, .Lamed, .Vav],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Het, .Yod]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 86 ∧ verseTotal .Hebrew v0_184 = 4914 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:25 (Pym 70, 4398). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Mem, .He],
    [.Nun, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.He, .Alef, .Shin],
    [.He, .Gimel, .Dalet, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .MemFinal],
    [.Yod, .Samekh, .Pe, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Mem, .Tav, .Nun, .Vav]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 70 ∧ verseTotal .Hebrew v0_185 = 4398 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:26 (Pym 46, 3001). -/
def v0_186 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin],
    [.Kaf, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Het, .Yod]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 46 ∧ verseTotal .Hebrew v0_186 = 3001 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:27 (Pym 80, 5836). -/
def v0_187 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet],
    [.Alef, .Tav, .He],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Nun, .Vav]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 80 ∧ verseTotal .Hebrew v0_187 = 5836 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:28 (Pym 87, 5182). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 87 ∧ verseTotal .Hebrew v0_188 = 5182 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:29 (Pym 69, 3691). -/
def v0_189 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Zayin, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav, .Yod],
    [.Vav, .Lamed, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .MemFinal]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 69 ∧ verseTotal .Hebrew v0_189 = 3691 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:30 (Pym 22, 906). -/
def v0_190 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 22 ∧ verseTotal .Hebrew v0_190 = 906 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:31 (Pym 80, 6052). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Pe, .He],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Vav, .He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Mem, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 80 ∧ verseTotal .Hebrew v0_191 = 6052 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:32 (Pym 47, 4191). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Resh, .Vav],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Lamed]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 47 ∧ verseTotal .Hebrew v0_192 = 4191 := ⟨rfl, rfl⟩

/-- Deuteronomy 5:33 (Pym 71, 5241). -/
def v0_193 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Yod, .Vav, .NunFinal],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .Kaf, .Tav, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Yod, .Resh, .Shin, .Vav, .NunFinal]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 71 ∧ verseTotal .Hebrew v0_193 = 5241 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:1 (Pym 74, 6155). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Lamed, .Mem, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 74 ∧ verseTotal .Hebrew v0_194 = 6155 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:2 (Pym 86, 5464). -/
def v0_195 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Qof, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .KafFinal],
    [.Vav, .Bet, .NunFinal],
    [.Bet, .Nun, .KafFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .KafFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Alef, .Resh, .Kaf, .NunFinal],
    [.Yod, .Mem, .Yod, .KafFinal]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 86 ∧ verseTotal .Hebrew v0_195 = 5464 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:3 (Pym 76, 7235). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Tav, .Resh, .Bet, .Vav, .NunFinal],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 76 ∧ verseTotal .Hebrew v0_196 = 7235 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:4 (Pym 25, 1118). -/
def v0_197 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 25 ∧ verseTotal .Hebrew v0_197 = 1118 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:5 (Pym 39, 1644). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Bet, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Alef, .Dalet, .KafFinal]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 39 ∧ verseTotal .Hebrew v0_198 = 1644 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:6 (Pym 35, 1282). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 35 ∧ verseTotal .Hebrew v0_199 = 1282 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:7 (Pym 50, 3998). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Nun, .Tav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Bet, .MemFinal],
    [.Bet, .Shin, .Bet, .Tav, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Bet, .Lamed, .Kaf, .Tav, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Bet, .Shin, .Kaf, .Bet, .KafFinal],
    [.Vav, .Bet, .Qof, .Vav, .Mem, .KafFinal]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 50 ∧ verseTotal .Hebrew v0_200 = 3998 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:8 (Pym 32, 2394). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Shin, .Resh, .Tav, .MemFinal],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Tet, .Tet, .Pe, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 32 ∧ verseTotal .Hebrew v0_201 = 2394 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:9 (Pym 24, 2468). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 24 ∧ verseTotal .Hebrew v0_202 = 2468 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:10 (Pym 82, 5686). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Yod, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Tav],
    [.Vav, .Tet, .Bet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Nun, .Yod, .Tav]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 82 ∧ verseTotal .Hebrew v0_203 = 5686 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:11 (Pym 73, 6524). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Vav, .Bet, .Resh, .Tav],
    [.Het, .Tsadi, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Het, .Tsadi, .Bet, .Tav],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Tet, .Ayin, .Tav],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Vav, .Shin, .Bet, .Ayin, .Tav]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 73 ∧ verseTotal .Hebrew v0_204 = 6524 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:12 (Pym 45, 3802). -/
def v0_205 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Shin, .Kaf, .Het],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 45 ∧ verseTotal .Hebrew v0_205 = 3802 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:13 (Pym 32, 3119). -/
def v0_206 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tav, .Yod, .Resh, .Alef],
    [.Vav, .Alef, .Tav, .Vav],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Vav, .Bet, .Shin, .Mem, .Vav],
    [.Tav, .Shin, .Bet, .Ayin]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 32 ∧ verseTotal .Hebrew v0_206 = 3119 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:14 (Pym 43, 2403). -/
def v0_207 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Kaf, .Vav, .NunFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 43 ∧ verseTotal .Hebrew v0_207 = 2403 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:15 (Pym 58, 1896). -/
def v0_208 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Qof, .Nun, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Pe, .NunFinal],
    [.Yod, .Het, .Resh, .He],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .KafFinal],
    [.Vav, .He, .Shin, .Mem, .Yod, .Dalet, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 58 ∧ verseTotal .Hebrew v0_208 = 1896 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:16 (Pym 31, 2268). -/
def v0_209 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Nun, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Samekh, .Yod, .Tav, .MemFinal],
    [.Bet, .Mem, .Samekh, .He]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 31 ∧ verseTotal .Hebrew v0_209 = 2268 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:17 (Pym 43, 3854). -/
def v0_210 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Vav, .Resh],
    [.Tav, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Dalet, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Qof, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 43 ∧ verseTotal .Hebrew v0_210 = 3854 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:18 (Pym 69, 5223). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.He, .Yod, .Shin, .Resh],
    [.Vav, .He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal],
    [.Vav, .Bet, .Alef, .Tav],
    [.Vav, .Yod, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 69 ∧ verseTotal .Hebrew v0_211 = 5223 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:19 (Pym 29, 1566). -/
def v0_212 : VerseOf .Hebrew := [
    [.Lamed, .He, .Dalet, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 29 ∧ verseTotal .Hebrew v0_212 = 1566 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:20 (Pym 57, 3356). -/
def v0_213 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin, .Alef, .Lamed, .KafFinal],
    [.Bet, .Nun, .KafFinal],
    [.Mem, .Het, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Ayin, .Dalet, .Tav],
    [.Vav, .He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 57 ∧ verseTotal .Hebrew v0_213 = 3356 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:21 (Pym 55, 2484). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Bet, .Nun, .KafFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 55 ∧ verseTotal .Hebrew v0_214 = 2484 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:22 (Pym 54, 3729). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .Tav],
    [.Vav, .Mem, .Pe, .Tav, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Resh, .Ayin, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 54 ∧ verseTotal .Hebrew v0_215 = 3729 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:23 (Pym 52, 4661). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Tav, .Nun, .Vav],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Mem, .Shin, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Nun, .Vav],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 52 ∧ verseTotal .Hebrew v0_216 = 4661 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:24 (Pym 73, 3320). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Het, .Yod, .Tav, .Nun, .Vav],
    [.Kaf, .He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 73 ∧ verseTotal .Hebrew v0_217 = 3320 := ⟨rfl, rfl⟩

/-- Deuteronomy 6:25 (Pym 58, 4118). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Nun, .Vav]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 58 ∧ verseTotal .Hebrew v0_218 = 4118 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:1 (Pym 119, 6494). -/
def v0_219 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Bet, .Yod, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Vav, .Nun, .Shin, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .He, .Gimel, .Resh, .Gimel, .Shin, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Shin, .Bet, .Ayin, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Vav, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 119 ∧ verseTotal .Hebrew v0_219 = 6494 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:2 (Pym 57, 4934). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Kaf, .Yod, .Tav, .MemFinal],
    [.He, .Het, .Resh, .MemFinal],
    [.Tav, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Resh, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Nun, .MemFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 57 ∧ verseTotal .Hebrew v0_220 = 4934 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:3 (Pym 35, 3783). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tav, .Het, .Tav, .NunFinal],
    [.Bet, .MemFinal],
    [.Bet, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Vav],
    [.Vav, .Bet, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Lamed, .Bet, .Nun, .KafFinal]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 35 ∧ verseTotal .Hebrew v0_221 = 3783 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:4 (Pym 54, 2493). -/
def v0_222 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Samekh, .Yod, .Resh],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .He],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .He, .Shin, .Mem, .Yod, .Dalet, .KafFinal],
    [.Mem, .He, .Resh]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 54 ∧ verseTotal .Hebrew v0_222 = 2493 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:5 (Pym 66, 6516). -/
def v0_223 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Kaf, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Tav, .Yod, .He, .MemFinal],
    [.Tav, .Tav, .Tsadi, .Vav],
    [.Vav, .Mem, .Tsadi, .Bet, .Tav, .MemFinal],
    [.Tav, .Shin, .Bet, .Resh, .Vav],
    [.Vav, .Alef, .Shin, .Yod, .Resh, .He, .MemFinal],
    [.Tav, .Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Pe, .Samekh, .Yod, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Shin, .Resh, .Pe, .Vav, .NunFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 66 ∧ verseTotal .Hebrew v0_223 = 6516 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:6 (Pym 70, 3178). -/
def v0_224 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .KafFinal],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.Samekh, .Gimel, .Lamed, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 70 ∧ verseTotal .Hebrew v0_224 = 3178 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:7 (Pym 50, 2222). -/
def v0_225 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Mem, .Resh, .Bet, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Het, .Shin, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Bet, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.He, .Mem, .Ayin, .Tet],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 50 ∧ verseTotal .Hebrew v0_225 = 2222 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:8 (Pym 91, 6078). -/
def v0_226 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Alef, .He, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Mem, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Yod, .Pe, .Dalet, .KafFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 91 ∧ verseTotal .Hebrew v0_226 = 6078 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:9 (Pym 70, 3670). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Alef, .Lamed],
    [.He, .Nun, .Alef, .Mem, .NunFinal],
    [.Shin, .Mem, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .He, .Het, .Samekh, .Dalet],
    [.Lamed, .Alef, .He, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Vav],
    [.Lamed, .Alef, .Lamed, .PeFinal],
    [.Dalet, .Vav, .Resh]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 70 ∧ verseTotal .Hebrew v0_227 = 3670 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:10 (Pym 47, 2278). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Shin, .Nun, .Alef, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Lamed, .He, .Alef, .Bet, .Yod, .Dalet, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Het, .Resh],
    [.Lamed, .Shin, .Nun, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 47 ∧ verseTotal .Hebrew v0_228 = 2278 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:11 (Pym 51, 4599). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav, .MemFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 51 ∧ verseTotal .Hebrew v0_229 = 4599 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:12 (Pym 83, 7819). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Qof, .Bet],
    [.Tav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Samekh, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 83 ∧ verseTotal .Hebrew v0_230 = 7819 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:13 (Pym 94, 7821). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Bet, .KafFinal],
    [.Vav, .Bet, .Resh, .Kaf, .KafFinal],
    [.Vav, .He, .Resh, .Bet, .KafFinal],
    [.Vav, .Bet, .Resh, .KafFinal],
    [.Pe, .Resh, .Yod],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Vav, .Pe, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Dalet, .Gimel, .Nun, .KafFinal],
    [.Vav, .Tav, .Yod, .Resh, .Shin, .KafFinal],
    [.Vav, .Yod, .Tsadi, .He, .Resh, .KafFinal],
    [.Shin, .Gimel, .Resh],
    [.Alef, .Lamed, .Pe, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Tav, .Resh, .Tav],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 94 ∧ verseTotal .Hebrew v0_231 = 7821 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:14 (Pym 39, 2212). -/
def v0_232 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Tav, .He, .Yod, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .KafFinal],
    [.Ayin, .Qof, .Resh],
    [.Vav, .Ayin, .Qof, .Resh, .He],
    [.Vav, .Bet, .Bet, .He, .Mem, .Tav, .KafFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 39 ∧ verseTotal .Hebrew v0_232 = 2212 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:15 (Pym 63, 3743). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .KafFinal],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Dalet, .Vav, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Mem, .MemFinal],
    [.Bet, .KafFinal],
    [.Vav, .Nun, .Tav, .Nun, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Nun, .Alef, .Yod, .KafFinal]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 63 ∧ verseTotal .Hebrew v0_233 = 3743 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:16 (Pym 71, 4563). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Het, .Samekh],
    [.Ayin, .Yod, .Nun, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Qof, .Shin],
    [.He, .Vav, .Alef],
    [.Lamed, .KafFinal]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 71 ∧ verseTotal .Hebrew v0_234 = 4563 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:17 (Pym 43, 1908). -/
def v0_235 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Mem, .Nun, .Yod],
    [.Alef, .Yod, .Kaf, .He],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Vav, .Resh, .Yod, .Shin, .MemFinal]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 43 ∧ verseTotal .Hebrew v0_235 = 1908 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:18 (Pym 47, 3801). -/
def v0_236 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .He, .MemFinal],
    [.Zayin, .Kaf, .Resh],
    [.Tav, .Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 47 ∧ verseTotal .Hebrew v0_236 = 3801 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:19 (Pym 107, 6581). -/
def v0_237 : VerseOf .Hebrew := [
    [.He, .Mem, .Samekh, .Tav],
    [.He, .Gimel, .Dalet, .Lamed, .Tav],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Alef, .Tav, .Tav],
    [.Vav, .He, .Mem, .Pe, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Dalet],
    [.He, .Het, .Zayin, .Qof, .He],
    [.Vav, .He, .Zayin, .Resh, .Ayin],
    [.He, .Nun, .Tet, .Vav, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Yod, .Resh, .Alef],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 107 ∧ verseTotal .Hebrew v0_237 = 6581 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:20 (Pym 50, 2960). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Tsadi, .Resh, .Ayin, .He],
    [.Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Bet, .Dalet],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Samekh, .Tav, .Resh, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 50 ∧ verseTotal .Hebrew v0_238 = 2960 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:21 (Pym 39, 1799). -/
def v0_239 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Nun, .Vav, .Resh, .Alef]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 39 ∧ verseTotal .Hebrew v0_239 = 1799 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:22 (Pym 64, 4238). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Ayin, .Tet],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Tav, .MemFinal],
    [.Mem, .He, .Resh],
    [.Pe, .NunFinal],
    [.Tav, .Resh, .Bet, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 64 ∧ verseTotal .Hebrew v0_240 = 4238 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:23 (Pym 39, 1520). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Mem, .MemFinal],
    [.Mem, .He, .Vav, .Mem, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Dalet, .MemFinal]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 39 ∧ verseTotal .Hebrew v0_241 = 1520 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:24 (Pym 59, 5029). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav],
    [.Alef, .Tav],
    [.Shin, .Mem, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Alef, .Yod, .Shin],
    [.Bet, .Pe, .Nun, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Dalet, .KafFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 59 ∧ verseTotal .Hebrew v0_242 = 5029 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:25 (Pym 72, 4988). -/
def v0_243 : VerseOf .Hebrew := [
    [.Pe, .Samekh, .Yod, .Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Tav, .Shin, .Resh, .Pe, .Vav, .NunFinal],
    [.Bet, .Alef, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Het, .Mem, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Vav, .Qof, .Shin],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 72 ∧ verseTotal .Hebrew v0_243 = 4988 := ⟨rfl, rfl⟩

/-- Deuteronomy 7:26 (Pym 57, 5278). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Bet, .Yod, .Alef],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Het, .Resh, .MemFinal],
    [.Kaf, .Mem, .He, .Vav],
    [.Shin, .Qof, .TsadiFinal],
    [.Tav, .Shin, .Qof, .Tsadi, .Nun, .Vav],
    [.Vav, .Tav, .Ayin, .Bet],
    [.Tav, .Tav, .Ayin, .Bet, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Het, .Resh, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 57 ∧ verseTotal .Hebrew v0_244 = 5278 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:1 (Pym 83, 7673). -/
def v0_245 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Tav, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Yod, .Vav, .NunFinal],
    [.Vav, .Resh, .Bet, .Yod, .Tav, .MemFinal],
    [.Vav, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 83 ∧ verseTotal .Hebrew v0_245 = 7673 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:2 (Pym 87, 7240). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Yod, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Zayin, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Ayin, .Nun, .Tav, .KafFinal],
    [.Lamed, .Nun, .Samekh, .Tav, .KafFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.He, .Tav, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 87 ∧ verseTotal .Hebrew v0_246 = 7240 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:3 (Pym 99, 3853). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .KafFinal],
    [.Vav, .Yod, .Resh, .Ayin, .Bet, .KafFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Vav, .Dalet, .Ayin, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Yod, .Het, .Yod, .He],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Vav, .Tsadi, .Alef],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Het, .Yod, .He],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 99 ∧ verseTotal .Hebrew v0_247 = 3853 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:4 (Pym 38, 2605). -/
def v0_248 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Lamed, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Bet, .Lamed, .Tav, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Resh, .Gimel, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Bet, .Tsadi, .Qof, .He],
    [.Zayin, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 38 ∧ verseTotal .Hebrew v0_248 = 2605 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:5 (Pym 43, 2677). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Yod, .Samekh, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Yod, .Samekh, .Resh, .KafFinal]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 43 ∧ verseTotal .Hebrew v0_249 = 2677 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:6 (Pym 39, 3356). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 39 ∧ verseTotal .Hebrew v0_250 = 3356 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:7 (Pym 58, 2942). -/
def v0_251 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Bet, .Yod, .Alef, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tet, .Vav, .Bet, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Het, .Lamed, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Yod, .Nun, .Tav],
    [.Vav, .Tav, .He, .Mem, .Tav],
    [.Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Bet, .Qof, .Ayin, .He],
    [.Vav, .Bet, .He, .Resh]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 58 ∧ verseTotal .Hebrew v0_251 = 2942 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:8 (Pym 38, 3207). -/
def v0_252 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Het, .Tet, .He],
    [.Vav, .Shin, .Ayin, .Resh, .He],
    [.Vav, .Gimel, .Pe, .NunFinal],
    [.Vav, .Tav, .Alef, .Nun, .He],
    [.Vav, .Resh, .Mem, .Vav, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Yod, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 38 ∧ verseTotal .Hebrew v0_252 = 3207 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:9 (Pym 63, 5510). -/
def v0_253 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Mem, .Samekh, .Kaf, .Nun, .Tav],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Bet, .He],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Het, .Samekh, .Resh],
    [.Kaf, .Lamed],
    [.Bet, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Bet, .Nun, .Yod, .He],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Mem, .He, .Resh, .Resh, .Yod, .He],
    [.Tav, .Het, .Tsadi, .Bet],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 63 ∧ verseTotal .Hebrew v0_253 = 5510 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:10 (Pym 44, 3824). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Vav, .Bet, .Resh, .Kaf, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 44 ∧ verseTotal .Hebrew v0_254 = 3824 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:11 (Pym 65, 5290). -/
def v0_255 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Shin, .Kaf, .Het],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Vav, .Het, .Qof, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 65 ∧ verseTotal .Hebrew v0_255 = 5290 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:12 (Pym 30, 3059). -/
def v0_256 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Vav, .Bet, .Tav, .Yod, .MemFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Tav, .Bet, .Nun, .He],
    [.Vav, .Yod, .Shin, .Bet, .Tav]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 30 ∧ verseTotal .Hebrew v0_256 = 3059 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:13 (Pym 41, 2044). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Resh, .KafFinal],
    [.Vav, .Tsadi, .Alef, .Nun, .KafFinal],
    [.Yod, .Resh, .Bet, .Yod, .NunFinal],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Yod, .Resh, .Bet, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal],
    [.Yod, .Resh, .Bet, .He]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 41 ∧ verseTotal .Hebrew v0_257 = 2044 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:14 (Pym 48, 2988). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Resh, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Shin, .Kaf, .Het, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 48 ∧ verseTotal .Hebrew v0_258 = 2988 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:15 (Pym 69, 3871). -/
def v0_259 : VerseOf .Hebrew := [
    [.He, .Mem, .Vav, .Lamed, .Yod, .Kaf, .KafFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef],
    [.Nun, .Het, .Shin],
    [.Shin, .Resh, .PeFinal],
    [.Vav, .Ayin, .Qof, .Resh, .Bet],
    [.Vav, .Tsadi, .Mem, .Alef, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Lamed, .KafFinal],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.He, .Het, .Lamed, .Mem, .Yod, .Shin]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 69 ∧ verseTotal .Hebrew v0_259 = 3871 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:16 (Pym 58, 3732). -/
def v0_260 : VerseOf .Hebrew := [
    [.He, .Mem, .Alef, .Kaf, .Lamed, .KafFinal],
    [.Mem, .NunFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Ayin, .Nun, .Tav, .KafFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Nun, .Samekh, .Tav, .KafFinal],
    [.Lamed, .He, .Yod, .Tet, .Bet, .KafFinal],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav, .KafFinal]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 58 ∧ verseTotal .Hebrew v0_260 = 3732 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:17 (Pym 34, 1857). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Kaf, .Het, .Yod],
    [.Vav, .Ayin, .Tsadi, .MemFinal],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .Het, .Yod, .Lamed],
    [.He, .Zayin, .He]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 34 ∧ verseTotal .Hebrew v0_261 = 1857 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:18 (Pym 72, 5448). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.He, .Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Kaf, .Het],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 72 ∧ verseTotal .Hebrew v0_262 = 5448 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:19 (Pym 83, 5485). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Shin, .Kaf, .Het],
    [.Tav, .Shin, .Kaf, .Het],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.He, .Ayin, .Dalet, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Dalet],
    [.Tav, .Alef, .Bet, .Dalet, .Vav, .NunFinal]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 83 ∧ verseTotal .Hebrew v0_263 = 5485 := ⟨rfl, rfl⟩

/-- Deuteronomy 8:20 (Pym 56, 2775). -/
def v0_264 : VerseOf .Hebrew := [
    [.Kaf, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Bet, .Yod, .Dalet],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Kaf, .NunFinal],
    [.Tav, .Alef, .Bet, .Dalet, .Vav, .NunFinal],
    [.Ayin, .Qof, .Bet],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 56 ∧ verseTotal .Hebrew v0_264 = 2775 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:1 (Pym 68, 5672). -/
def v0_265 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .He],
    [.Ayin, .Bet, .Resh],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Bet, .Alef],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Tav],
    [.Vav, .Bet, .Tsadi, .Resh, .Tav],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 68 ∧ verseTotal .Hebrew v0_265 = 5672 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:2 (Pym 52, 4358). -/
def v0_266 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Resh, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Nun, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Vav, .Alef, .Tav, .He],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Mem, .Yod],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Nun, .Qof]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 52 ∧ verseTotal .Hebrew v0_266 = 4358 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:3 (Pym 92, 4796). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.He, .Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Kaf, .Nun, .Yod, .Ayin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Vav, .Resh, .Shin, .Tav, .MemFinal],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .MemFinal],
    [.Mem, .He, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 92 ∧ verseTotal .Hebrew v0_267 = 4796 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:4 (Pym 97, 6508). -/
def v0_268 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Bet, .He, .Dalet, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.He, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Bet, .Resh, .Shin, .Ayin, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Resh, .Yod, .Shin, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 97 ∧ verseTotal .Hebrew v0_268 = 6508 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:5 (Pym 117, 8394). -/
def v0_269 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Vav, .Bet, .Yod, .Shin, .Resh],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Shin, .Ayin, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Vav, .Resh, .Yod, .Shin, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 117 ∧ verseTotal .Hebrew v0_269 = 8394 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:6 (Pym 62, 5182). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Qof, .Shin, .He],
    [.Ayin, .Resh, .PeFinal],
    [.Alef, .Tav, .He]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 62 ∧ verseTotal .Hebrew v0_270 = 5182 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:7 (Pym 90, 6548). -/
def v0_271 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Kaf, .Het],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Tsadi, .Pe, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Mem, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 90 ∧ verseTotal .Hebrew v0_271 = 6548 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:8 (Pym 40, 2845). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Resh, .Bet],
    [.He, .Qof, .Tsadi, .Pe, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Alef, .Nun, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 40 ∧ verseTotal .Hebrew v0_272 = 2845 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:9 (Pym 94, 7311). -/
def v0_273 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Lamed, .Tav, .Yod],
    [.He, .He, .Resh, .He],
    [.Lamed, .Qof, .Het, .Tav],
    [.Lamed, .Vav, .Het, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Vav, .Het, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Vav, .Alef, .Shin, .Bet],
    [.Bet, .He, .Resh],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Tav, .Yod, .Tav, .Yod]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 94 ∧ verseTotal .Hebrew v0_273 = 7311 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:10 (Pym 88, 5141). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Vav, .Het, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Bet, .He, .Resh],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Qof, .He, .Lamed]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 88 ∧ verseTotal .Hebrew v0_274 = 5141 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:11 (Pym 60, 3979). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Het, .Vav, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 60 ∧ verseTotal .Hebrew v0_275 = 3979 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:12 (Pym 75, 5715). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Vav, .MemFinal],
    [.Resh, .Dalet],
    [.Mem, .He, .Resh],
    [.Mem, .Zayin, .He],
    [.Kaf, .Yod],
    [.Shin, .Het, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Samekh, .Resh, .Vav],
    [.Mem, .He, .Resh],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Samekh, .Kaf, .He]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 75 ∧ verseTotal .Hebrew v0_276 = 5715 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:13 (Pym 44, 2692). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Qof, .Shin, .He],
    [.Ayin, .Resh, .PeFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 44 ∧ verseTotal .Hebrew v0_277 = 2692 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:14 (Pym 57, 4318). -/
def v0_278 : VerseOf .Hebrew := [
    [.He, .Resh, .PeFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .Alef, .Mem, .Het, .He],
    [.Alef, .Tav],
    [.Shin, .Mem, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 57 ∧ verseTotal .Hebrew v0_278 = 4318 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:15 (Pym 43, 3694). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Pe, .NunFinal],
    [.Vav, .Alef, .Resh, .Dalet],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Vav, .He, .He, .Resh],
    [.Bet, .Ayin, .Resh],
    [.Bet, .Alef, .Shin],
    [.Vav, .Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Yod]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 43 ∧ verseTotal .Hebrew v0_279 = 3694 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:16 (Pym 66, 4385). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Gimel, .Lamed],
    [.Mem, .Samekh, .Kaf, .He],
    [.Samekh, .Resh, .Tav, .MemFinal],
    [.Mem, .He, .Resh],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 66 ∧ verseTotal .Hebrew v0_280 = 4385 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:17 (Pym 41, 3642). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Pe, .Shin],
    [.Bet, .Shin, .Nun, .Yod],
    [.He, .Lamed, .Het, .Tav],
    [.Vav, .Alef, .Shin, .Lamed, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Alef, .Shin, .Bet, .Resh, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 41 ∧ verseTotal .Hebrew v0_281 = 3642 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:18 (Pym 103, 6976). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .Pe, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Resh, .Alef, .Shin, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Tav, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Vav]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 103 ∧ verseTotal .Hebrew v0_282 = 6976 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:19 (Pym 66, 3545). -/
def v0_283 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Gimel, .Resh, .Tav, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Alef, .PeFinal],
    [.Vav, .He, .Het, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Qof, .Tsadi, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Gimel, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 66 ∧ verseTotal .Hebrew v0_283 = 3545 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:20 (Pym 47, 2677). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .He, .Resh, .NunFinal],
    [.He, .Tav, .Alef, .Nun, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet, .Vav],
    [.Vav, .Alef, .Tav, .Pe, .Lamed, .Lamed],
    [.Gimel, .MemFinal],
    [.Bet, .Ayin, .Dalet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 47 ∧ verseTotal .Hebrew v0_284 = 2677 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:21 (Pym 91, 8309). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Tet, .Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Gimel, .Lamed],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Alef, .Kaf, .Tav],
    [.Alef, .Tav, .Vav],
    [.Tet, .Het, .Vav, .NunFinal],
    [.He, .Yod, .Tet, .Bet],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Qof],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.Vav, .Alef, .Shin, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Pe, .Resh, .Vav],
    [.Alef, .Lamed],
    [.He, .Nun, .Het, .Lamed],
    [.He, .Yod, .Resh, .Dalet],
    [.Mem, .NunFinal],
    [.He, .He, .Resh]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 91 ∧ verseTotal .Hebrew v0_285 = 8309 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:22 (Pym 40, 3177). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav, .Bet, .Ayin, .Resh, .He],
    [.Vav, .Bet, .Mem, .Samekh, .He],
    [.Vav, .Bet, .Qof, .Bet, .Resh, .Tav],
    [.He, .Tav, .Alef, .Vav, .He],
    [.Mem, .Qof, .Tsadi, .Pe, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 40 ∧ verseTotal .Hebrew v0_286 = 3177 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:23 (Pym 90, 7545). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Vav, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Alef, .Mem, .Nun, .Tav, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Bet, .Qof, .Lamed, .Vav]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 90 ∧ verseTotal .Hebrew v0_287 = 7545 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:24 (Pym 28, 1972). -/
def v0_288 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 28 ∧ verseTotal .Hebrew v0_288 = 1972 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:25 (Pym 69, 4981). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .Pe, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Nun, .Pe, .Lamed, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 69 ∧ verseTotal .Hebrew v0_289 = 4981 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:26 (Pym 72, 5338). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Het, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .Yod, .Tav],
    [.Bet, .Gimel, .Dalet, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 72 ∧ verseTotal .Hebrew v0_290 = 5338 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:27 (Pym 57, 3305). -/
def v0_291 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Tav, .Pe, .NunFinal],
    [.Alef, .Lamed],
    [.Qof, .Shin, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Lamed],
    [.Resh, .Shin, .Ayin, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 57 ∧ verseTotal .Hebrew v0_291 = 3305 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:28 (Pym 84, 6052). -/
def v0_292 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Nun, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Yod, .Kaf, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Bet, .Yod, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Mem, .Shin, .Nun, .Alef, .Tav, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Lamed, .He, .Mem, .Tav, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 84 ∧ verseTotal .Hebrew v0_292 = 6052 := ⟨rfl, rfl⟩

/-- Deuteronomy 9:29 (Pym 40, 2180). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .He, .MemFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav],
    [.Bet, .Kaf, .Het, .KafFinal],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Vav, .Bet, .Zayin, .Resh, .Ayin, .KafFinal],
    [.He, .Nun, .Tet, .Vav, .Yod, .He]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 40 ∧ verseTotal .Hebrew v0_293 = 2180 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:1 (Pym 65, 4165). -/
def v0_294 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Pe, .Samekh, .Lamed],
    [.Lamed, .KafFinal],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Vav, .Het, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .He, .Resh, .He],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Ayin, .TsadiFinal]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 65 ∧ verseTotal .Hebrew v0_294 = 4165 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:2 (Pym 55, 5753). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Tav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Bet, .Resh, .Tav],
    [.Vav, .Shin, .Mem, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .Vav, .NunFinal]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 55 ∧ verseTotal .Hebrew v0_295 = 5753 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:3 (Pym 58, 4019). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Shin],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Alef, .Pe, .Samekh, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Het, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Ayin, .Lamed],
    [.He, .He, .Resh, .He],
    [.Vav, .Shin, .Nun, .Yod],
    [.He, .Lamed, .Het, .Tav],
    [.Bet, .Yod, .Dalet, .Yod]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 58 ∧ verseTotal .Hebrew v0_296 = 4019 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:4 (Pym 79, 6241). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Tav],
    [.Kaf, .Mem, .Kaf, .Tav, .Bet],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Resh, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .He, .Resh],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Shin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Qof, .He, .Lamed],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 79 ∧ verseTotal .Hebrew v0_297 = 6241 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:5 (Pym 55, 4469). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Pe, .NunFinal],
    [.Vav, .Alef, .Resh, .Dalet],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Vav, .Alef, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Lamed, .Het, .Tav],
    [.Bet, .Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 55 ∧ verseTotal .Hebrew v0_298 = 4469 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:6 (Pym 63, 5016). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Samekh, .Ayin, .Vav],
    [.Mem, .Bet, .Alef, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .NunFinal],
    [.Mem, .Vav, .Samekh, .Resh, .He],
    [.Shin, .MemFinal],
    [.Mem, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 63 ∧ verseTotal .Hebrew v0_299 = 5016 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:7 (Pym 37, 1615). -/
def v0_300 : VerseOf .Hebrew := [
    [.Mem, .Shin, .MemFinal],
    [.Nun, .Samekh, .Ayin, .Vav],
    [.He, .Gimel, .Dalet, .Gimel, .Dalet, .He],
    [.Vav, .Mem, .NunFinal],
    [.He, .Gimel, .Dalet, .Gimel, .Dalet, .He],
    [.Yod, .Tet, .Bet, .Tav, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Het, .Lamed, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 37 ∧ verseTotal .Hebrew v0_300 = 1615 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:8 (Pym 78, 5390). -/
def v0_301 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.He, .Bet, .Dalet, .Yod, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tet],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Resh, .Tav, .Vav],
    [.Vav, .Lamed, .Bet, .Resh, .KafFinal],
    [.Bet, .Shin, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 78 ∧ verseTotal .Hebrew v0_301 = 5390 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:9 (Pym 57, 2056). -/
def v0_302 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Lamed, .Vav, .Yod],
    [.Het, .Lamed, .Qof],
    [.Vav, .Nun, .Het, .Lamed, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Vav]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 57 ∧ verseTotal .Hebrew v0_302 = 2056 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:10 (Pym 82, 3880). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Bet, .He, .Resh],
    [.Kaf, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Gimel, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Het, .Yod, .Tav, .KafFinal]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 82 ∧ verseTotal .Hebrew v0_303 = 3880 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:11 (Pym 64, 4960). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Samekh, .Ayin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Tav, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 64 ∧ verseTotal .Hebrew v0_304 = 4960 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:12 (Pym 99, 4917). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Shin, .Alef, .Lamed],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 99 ∧ verseTotal .Hebrew v0_305 = 4917 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:13 (Pym 43, 3360). -/
def v0_306 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 43 ∧ verseTotal .Hebrew v0_306 = 3360 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:14 (Pym 38, 2183). -/
def v0_307 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .He]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 38 ∧ verseTotal .Hebrew v0_307 = 2183 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:15 (Pym 58, 2878). -/
def v0_308 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Bet, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Het, .Shin, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Bet, .Zayin, .Resh, .Ayin, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 58 ∧ verseTotal .Hebrew v0_308 = 2878 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:16 (Pym 31, 3044). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Lamed, .Tav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Resh, .Pe, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Shin, .Vav],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 31 ∧ verseTotal .Hebrew v0_309 = 3044 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:17 (Pym 74, 2538). -/
def v0_310 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed],
    [.He, .Gimel, .Dalet, .Lamed],
    [.He, .Gimel, .Bet, .Resh],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Het],
    [.Shin, .Het, .Dalet]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 74 ∧ verseTotal .Hebrew v0_310 = 2538 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:18 (Pym 36, 2934). -/
def v0_311 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Alef, .He, .Bet],
    [.Gimel, .Resh],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Shin, .Mem, .Lamed, .He]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 36 ∧ verseTotal .Hebrew v0_311 = 2934 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:19 (Pym 31, 2484). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Resh],
    [.Kaf, .Yod],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 31 ∧ verseTotal .Hebrew v0_312 = 2484 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:20 (Pym 38, 3633). -/
def v0_313 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tav, .Yod, .Resh, .Alef],
    [.Alef, .Tav, .Vav],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Vav, .Bet, .Vav],
    [.Tav, .Dalet, .Bet, .Qof],
    [.Vav, .Bet, .Shin, .Mem, .Vav],
    [.Tav, .Shin, .Bet, .Ayin]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 38 ∧ verseTotal .Hebrew v0_313 = 3633 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:21 (Pym 57, 5069). -/
def v0_314 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Tav, .He, .Lamed, .Tav, .KafFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Dalet, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Vav, .Resh, .Alef, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 57 ∧ verseTotal .Hebrew v0_314 = 5069 := ⟨rfl, rfl⟩

/-- Deuteronomy 10:22 (Pym 54, 3530). -/
def v0_315 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 54 ∧ verseTotal .Hebrew v0_315 = 3530 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:1 (Pym 54, 4533). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Bet, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Vav],
    [.Vav, .Het, .Qof, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 54 ∧ verseTotal .Hebrew v0_316 = 4533 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:2 (Pym 82, 4745). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.He, .Het, .Zayin, .Qof, .He],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.He, .Nun, .Tet, .Vav, .Yod, .He]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 82 ∧ verseTotal .Hebrew v0_317 = 4745 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:3 (Pym 52, 4979). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Tav, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 52 ∧ verseTotal .Hebrew v0_318 = 4979 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:4 (Pym 81, 4240). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Het, .Yod, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Samekh, .Vav, .Samekh, .Yod, .Vav],
    [.Vav, .Lamed, .Resh, .Kaf, .Bet, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Yod, .PeFinal],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Resh, .Dalet, .Pe, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Alef, .Bet, .Dalet, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 81 ∧ verseTotal .Hebrew v0_319 = 4240 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:5 (Pym 31, 1639). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 31 ∧ verseTotal .Hebrew v0_320 = 1639 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:6 (Pym 103, 8154). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Dalet, .Tav, .NunFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Resh, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tsadi, .Tav, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Pe, .Yod, .He],
    [.Vav, .Tav, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 103 ∧ verseTotal .Hebrew v0_321 = 8154 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:7 (Pym 34, 2646). -/
def v0_322 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 34 ∧ verseTotal .Hebrew v0_322 = 2646 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:8 (Pym 75, 7739). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Zayin, .Qof, .Vav],
    [.Vav, .Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 75 ∧ verseTotal .Hebrew v0_323 = 7739 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:9 (Pym 65, 4850). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Alef, .Resh, .Yod, .Kaf, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 65 ∧ verseTotal .Hebrew v0_324 = 4850 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:10 (Pym 78, 8012). -/
def v0_325 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Lamed, .Alef],
    [.Kaf, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .He, .Shin, .Qof, .Yod, .Tav],
    [.Bet, .Resh, .Gimel, .Lamed, .KafFinal],
    [.Kaf, .Gimel, .NunFinal],
    [.He, .Yod, .Resh, .Qof]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 78 ∧ verseTotal .Hebrew v0_325 = 8012 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:11 (Pym 52, 5839). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Qof, .Ayin, .Tav],
    [.Lamed, .Mem, .Tet, .Resh],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Tav, .Shin, .Tav, .He],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 52 ∧ verseTotal .Hebrew v0_326 = 5839 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:12 (Pym 60, 4851). -/
def v0_327 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Dalet, .Resh, .Shin],
    [.Alef, .Tav, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .He],
    [.Mem, .Resh, .Shin, .Yod, .Tav],
    [.He, .Shin, .Nun, .He],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Shin, .Nun, .He]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 60 ∧ verseTotal .Hebrew v0_327 = 4851 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:13 (Pym 80, 4503). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 80 ∧ verseTotal .Hebrew v0_328 = 4503 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:14 (Pym 48, 4538). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Mem, .Tet, .Resh],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Tav, .Vav],
    [.Yod, .Vav, .Resh, .He],
    [.Vav, .Mem, .Lamed, .Qof, .Vav, .Shin],
    [.Vav, .Alef, .Samekh, .Pe, .Tav],
    [.Dalet, .Gimel, .Nun, .KafFinal],
    [.Vav, .Tav, .Yod, .Resh, .Shin, .KafFinal],
    [.Vav, .Yod, .Tsadi, .He, .Resh, .KafFinal]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 48 ∧ verseTotal .Hebrew v0_329 = 4538 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:15 (Pym 28, 3296). -/
def v0_330 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Ayin, .Shin, .Bet],
    [.Bet, .Shin, .Dalet, .KafFinal],
    [.Lamed, .Bet, .He, .Mem, .Tav, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Vav, .Shin, .Bet, .Ayin, .Tav]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 28 ∧ verseTotal .Hebrew v0_330 = 3296 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:16 (Pym 52, 4183). -/
def v0_331 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Pe, .NunFinal],
    [.Yod, .Pe, .Tav, .He],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Samekh, .Resh, .Tav, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 52 ∧ verseTotal .Hebrew v0_331 = 4183 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:17 (Pym 86, 5539). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Het, .Resh, .He],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Resh],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Tet, .Resh],
    [.Vav, .He, .Alef, .Dalet, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Bet, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Bet, .Dalet, .Tav, .MemFinal],
    [.Mem, .He, .Resh, .He],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 86 ∧ verseTotal .Hebrew v0_332 = 5539 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:18 (Pym 67, 5150). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Vav, .Qof, .Shin, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Tet, .Vav, .Tet, .Pe, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 67 ∧ verseTotal .Hebrew v0_333 = 5150 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:19 (Pym 54, 4148). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Bet, .MemFinal],
    [.Bet, .Shin, .Bet, .Tav, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Bet, .Lamed, .Kaf, .Tav, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Bet, .Shin, .Kaf, .Bet, .KafFinal],
    [.Vav, .Bet, .Qof, .Vav, .Mem, .KafFinal]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 54 ∧ verseTotal .Hebrew v0_334 = 4148 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:20 (Pym 25, 2474). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Vav, .Tav],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 25 ∧ verseTotal .Hebrew v0_335 = 2474 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:21 (Pym 68, 4099). -/
def v0_336 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Resh, .Bet, .Vav],
    [.Yod, .Mem, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Mem, .Yod],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod, .Mem, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 68 ∧ verseTotal .Hebrew v0_336 = 4099 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:22 (Pym 83, 6109). -/
def v0_337 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Resh],
    [.Tav, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Tav, .He],
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Lamed, .Dalet, .Bet, .Qof, .He],
    [.Bet, .Vav]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 83 ∧ verseTotal .Hebrew v0_337 = 6109 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:23 (Pym 54, 2837). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Resh, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Mem, .Kaf, .MemFinal]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 54 ∧ verseTotal .Hebrew v0_338 = 2837 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:24 (Pym 77, 4192). -/
def v0_339 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Resh, .KafFinal],
    [.Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Mem, .NunFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Nun, .He, .Resh],
    [.Nun, .He, .Resh],
    [.Pe, .Resh, .Tav],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .MemFinal],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Gimel, .Bet, .Lamed, .Kaf, .MemFinal]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 77 ∧ verseTotal .Hebrew v0_339 = 4192 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:25 (Pym 72, 4654). -/
def v0_340 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Alef, .Yod, .Shin],
    [.Bet, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Pe, .Het, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Mem, .Vav, .Resh, .Alef, .Kaf, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Resh, .Kaf, .Vav],
    [.Bet, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 72 ∧ verseTotal .Hebrew v0_340 = 4654 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:26 (Pym 29, 1476). -/
def v0_341 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Resh, .Kaf, .He],
    [.Vav, .Qof, .Lamed, .Lamed, .He]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 29 ∧ verseTotal .Hebrew v0_341 = 1476 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:27 (Pym 50, 3894). -/
def v0_342 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 50 ∧ verseTotal .Hebrew v0_342 = 3894 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:28 (Pym 89, 6133). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Lamed, .Lamed, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Samekh, .Resh, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 89 ∧ verseTotal .Hebrew v0_343 = 6133 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:29 (Pym 79, 5761). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Yod, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Gimel, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Lamed, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Ayin, .Yod, .Bet, .Lamed]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 79 ∧ verseTotal .Hebrew v0_344 = 5761 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:30 (Pym 68, 3470). -/
def v0_345 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.He, .Mem, .He],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Mem, .Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .Ayin, .Resh, .Bet, .He],
    [.Mem, .Vav, .Lamed],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Alef, .Tsadi, .Lamed],
    [.Alef, .Lamed, .Vav, .Nun, .Yod],
    [.Mem, .Resh, .He]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 68 ∧ verseTotal .Hebrew v0_345 = 3470 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:31 (Pym 66, 6473). -/
def v0_346 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Bet, .Alef],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Tav, .MemFinal],
    [.Bet, .He]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 66 ∧ verseTotal .Hebrew v0_346 = 6473 := ⟨rfl, rfl⟩

/-- Deuteronomy 11:32 (Pym 50, 4670). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 50 ∧ verseTotal .Hebrew v0_347 = 4670 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:1 (Pym 84, 7096). -/
def v0_348 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 84 ∧ verseTotal .Hebrew v0_348 = 7096 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:2 (Pym 88, 7575). -/
def v0_349 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Dalet],
    [.Tav, .Alef, .Bet, .Dalet, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Shin, .MemFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Resh, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 88 ∧ verseTotal .Hebrew v0_349 = 7575 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:3 (Pym 83, 8058). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tsadi, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Tav, .MemFinal],
    [.Vav, .Shin, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Bet, .Tav, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh, .Yod, .He, .MemFinal],
    [.Tav, .Shin, .Resh, .Pe, .Vav, .NunFinal],
    [.Bet, .Alef, .Shin],
    [.Vav, .Pe, .Samekh, .Yod, .Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Tav, .Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Alef, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 83 ∧ verseTotal .Hebrew v0_350 = 8058 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:4 (Pym 20, 1089). -/
def v0_351 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.Kaf, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 20 ∧ verseTotal .Hebrew v0_351 = 1089 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:5 (Pym 65, 5150). -/
def v0_352 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Shin, .Kaf, .Nun, .Vav],
    [.Tav, .Dalet, .Resh, .Shin, .Vav],
    [.Vav, .Bet, .Alef, .Tav],
    [.Shin, .Mem, .He]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 65 ∧ verseTotal .Hebrew v0_352 = 5150 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:6 (Pym 76, 6535). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav, .MemFinal],
    [.Shin, .Mem, .He],
    [.Ayin, .Lamed, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Zayin, .Bet, .Het, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Nun, .Dalet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Dalet, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Kaf, .Resh, .Tav],
    [.Bet, .Qof, .Resh, .Kaf, .MemFinal],
    [.Vav, .Tsadi, .Alef, .Nun, .Kaf, .MemFinal]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 76 ∧ verseTotal .Hebrew v0_353 = 6535 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:7 (Pym 64, 4191). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Mem, .Het, .Tav, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 64 ∧ verseTotal .Hebrew v0_354 = 4191 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:8 (Pym 43, 3133). -/
def v0_355 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Pe, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Lamed],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 43 ∧ verseTotal .Hebrew v0_355 = 3133 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:9 (Pym 46, 2476). -/
def v0_356 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Nun, .Vav, .Het, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Nun, .Het, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 46 ∧ verseTotal .Hebrew v0_356 = 2476 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:10 (Pym 76, 4904). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Mem, .Nun, .Het, .Yod, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Nun, .Yod, .Het],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Yod, .Shin, .Bet, .Tav, .MemFinal],
    [.Bet, .Tet, .Het]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 76 ∧ verseTotal .Hebrew v0_357 = 4904 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:11 (Pym 120, 9229). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Bet, .Vav],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Shin, .Mem, .He],
    [.Tav, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Vav, .Lamed, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Zayin, .Bet, .Het, .Yod, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Shin, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Resh, .Mem, .Tav],
    [.Yod, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Bet, .Het, .Resh],
    [.Nun, .Dalet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 120 ∧ verseTotal .Hebrew v0_358 = 9229 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:12 (Pym 85, 4892). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Het, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Mem, .He, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Het, .Lamed, .Qof],
    [.Vav, .Nun, .Het, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 85 ∧ verseTotal .Hebrew v0_359 = 4892 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:13 (Pym 31, 3105). -/
def v0_360 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Tav, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 31 ∧ verseTotal .Hebrew v0_360 = 3105 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:14 (Pym 60, 4646). -/
def v0_361 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Het, .Dalet],
    [.Shin, .Bet, .Tet, .Yod, .KafFinal],
    [.Shin, .MemFinal],
    [.Tav, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Tav, .Yod, .KafFinal],
    [.Vav, .Shin, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 60 ∧ verseTotal .Hebrew v0_361 = 4646 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:15 (Pym 79, 5614). -/
def v0_362 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Tav, .Zayin, .Bet, .Het],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Bet, .Shin, .Resh],
    [.Kaf, .Bet, .Resh, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.He, .Tet, .Mem, .Alef],
    [.Vav, .He, .Tet, .He, .Vav, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Kaf, .Tsadi, .Bet, .Yod],
    [.Vav, .Kaf, .Alef, .Yod, .Lamed]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 79 ∧ verseTotal .Hebrew v0_362 = 5614 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:16 (Pym 28, 2199). -/
def v0_363 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Shin, .Pe, .Kaf, .Nun, .Vav],
    [.Kaf, .Mem, .Yod, .MemFinal]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 28 ∧ verseTotal .Hebrew v0_363 = 2199 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:17 (Pym 80, 7264). -/
def v0_364 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Dalet, .Gimel, .Nun, .KafFinal],
    [.Vav, .Tav, .Yod, .Resh, .Shin, .KafFinal],
    [.Vav, .Yod, .Tsadi, .He, .Resh, .KafFinal],
    [.Vav, .Bet, .Kaf, .Resh, .Tav],
    [.Bet, .Qof, .Resh, .KafFinal],
    [.Vav, .Tsadi, .Alef, .Nun, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Dalet, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Resh],
    [.Vav, .Nun, .Dalet, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Tav, .Resh, .Vav, .Mem, .Tav],
    [.Yod, .Dalet, .KafFinal]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 80 ∧ verseTotal .Hebrew v0_364 = 7264 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:18 (Pym 109, 5970). -/
def v0_365 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Vav],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .KafFinal],
    [.Vav, .Bet, .Tav, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 109 ∧ verseTotal .Hebrew v0_365 = 5970 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:19 (Pym 31, 2351). -/
def v0_366 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 31 ∧ verseTotal .Hebrew v0_366 = 2351 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:20 (Pym 78, 6133). -/
def v0_367 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Resh, .Het, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Kaf, .Lamed, .He],
    [.Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Vav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 78 ∧ verseTotal .Hebrew v0_367 = 6133 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:21 (Pym 97, 7598). -/
def v0_368 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Resh, .Het, .Qof],
    [.Mem, .Mem, .KafFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Zayin, .Bet, .Het, .Tav],
    [.Mem, .Bet, .Qof, .Resh, .KafFinal],
    [.Vav, .Mem, .Tsadi, .Alef, .Nun, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 97 ∧ verseTotal .Hebrew v0_368 = 7598 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:22 (Pym 51, 2572). -/
def v0_369 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.He, .Tsadi, .Bet, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Kaf, .NunFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.He, .Tet, .Mem, .Alef],
    [.Vav, .He, .Tet, .He, .Vav, .Resh],
    [.Yod, .Het, .Dalet, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed, .Nun, .Vav]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 51 ∧ verseTotal .Hebrew v0_369 = 2572 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:23 (Pym 45, 3053). -/
def v0_370 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Het, .Zayin, .Qof],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Alef, .Kaf, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Dalet, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Nun, .Pe, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Ayin, .MemFinal],
    [.He, .Bet, .Shin, .Resh]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 45 ∧ verseTotal .Hebrew v0_370 = 3053 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:24 (Pym 24, 1900). -/
def v0_371 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Shin, .Pe, .Kaf, .Nun, .Vav],
    [.Kaf, .Mem, .Yod, .MemFinal]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 24 ∧ verseTotal .Hebrew v0_371 = 1900 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:25 (Pym 48, 2654). -/
def v0_372 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 48 ∧ verseTotal .Hebrew v0_372 = 2654 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:26 (Pym 47, 3685). -/
def v0_373 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Qof, .Dalet, .Shin, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Nun, .Dalet, .Resh, .Yod, .KafFinal],
    [.Tav, .Shin, .Alef],
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 47 ∧ verseTotal .Hebrew v0_373 = 3685 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:27 (Pym 69, 3847). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed, .Tav, .Yod, .KafFinal],
    [.He, .Bet, .Shin, .Resh],
    [.Vav, .He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Dalet, .MemFinal],
    [.Zayin, .Bet, .Het, .Yod, .KafFinal],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .He, .Bet, .Shin, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 69 ∧ verseTotal .Hebrew v0_374 = 3847 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:28 (Pym 89, 5277). -/
def v0_375 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Resh],
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 89 ∧ verseTotal .Hebrew v0_375 = 5277 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:29 (Pym 65, 6467). -/
def v0_376 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Kaf, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 65 ∧ verseTotal .Hebrew v0_376 = 6467 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:30 (Pym 88, 5360). -/
def v0_377 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Nun, .Qof, .Shin],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Shin, .Mem, .Dalet, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Pe, .NunFinal],
    [.Tav, .Dalet, .Resh, .Shin],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Kaf, .He],
    [.Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 88 ∧ verseTotal .Hebrew v0_377 = 5360 := ⟨rfl, rfl⟩

/-- Deuteronomy 12:31 (Pym 82, 5846). -/
def v0_378 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Nun, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 82 ∧ verseTotal .Hebrew v0_378 = 5846 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:1 (Pym 56, 5538). -/
def v0_379 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Gimel, .Resh, .Ayin],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 56 ∧ verseTotal .Hebrew v0_379 = 5538 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:2 (Pym 41, 2249). -/
def v0_380 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Nun, .Bet, .Yod, .Alef],
    [.Alef, .Vav],
    [.Het, .Lamed, .MemFinal],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Vav, .Tav],
    [.Alef, .Vav],
    [.Mem, .Vav, .Pe, .Tav]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 41 ∧ verseTotal .Hebrew v0_380 = 2249 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:3 (Pym 61, 3894). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.He, .Alef, .Vav, .Tav],
    [.Vav, .He, .Mem, .Vav, .Pe, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Lamed, .Kaf, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet, .MemFinal]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 61 ∧ verseTotal .Hebrew v0_381 = 3894 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:4 (Pym 101, 4343). -/
def v0_382 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Vav],
    [.Alef, .Lamed],
    [.Het, .Vav, .Lamed, .MemFinal],
    [.He, .Het, .Lamed, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Mem, .Nun, .Samekh, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.He, .Yod, .Shin, .Kaf, .MemFinal],
    [.Alef, .He, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 101 ∧ verseTotal .Hebrew v0_382 = 4343 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:5 (Pym 69, 6173). -/
def v0_383 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Tav, .Vav],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Bet, .Qof, .Lamed, .Vav],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Alef, .Tav, .Vav],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Bet, .Vav],
    [.Tav, .Dalet, .Bet, .Qof, .Vav, .NunFinal]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 69 ∧ verseTotal .Hebrew v0_383 = 6173 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:6 (Pym 127, 6395). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Bet, .Yod, .Alef],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Vav],
    [.Het, .Lamed, .MemFinal],
    [.He, .Het, .Lamed, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Vav, .Mem, .Tav],
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Samekh, .Resh, .He],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Dalet, .KafFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .He, .Dalet, .Yod, .Het, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 127 ∧ verseTotal .Hebrew v0_384 = 6395 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:7 (Pym 94, 6685). -/
def v0_385 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Samekh, .Yod, .Tav, .KafFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .KafFinal],
    [.Alef, .Vav],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Vav],
    [.Bet, .Tav, .KafFinal],
    [.Alef, .Vav],
    [.Alef, .Shin, .Tav],
    [.Het, .Yod, .Qof, .KafFinal],
    [.Alef, .Vav],
    [.Resh, .Ayin, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Nun, .Pe, .Shin, .KafFinal],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Lamed, .Kaf, .He],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 94 ∧ verseTotal .Hebrew v0_385 = 6685 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:8 (Pym 60, 3286). -/
def v0_386 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Vav],
    [.He, .Resh, .Het, .Qof, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 60 ∧ verseTotal .Hebrew v0_386 = 3286 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:9 (Pym 52, 3299). -/
def v0_387 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Bet, .He],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Mem, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Samekh, .He],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 52 ∧ verseTotal .Hebrew v0_387 = 3299 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:10 (Pym 47, 2870). -/
def v0_388 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Resh, .Gimel],
    [.Tav, .He, .Resh, .Gimel, .Nun, .Vav],
    [.Yod, .Dalet, .KafFinal],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Alef, .Het, .Resh, .Nun, .He]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 47 ∧ verseTotal .Hebrew v0_388 = 2870 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:11 (Pym 63, 3355). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Qof, .Lamed, .Tav, .Vav],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav],
    [.Kaf, .Yod],
    [.Bet, .Qof, .Shin],
    [.Lamed, .He, .Dalet, .Yod, .Het, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 63 ∧ verseTotal .Hebrew v0_389 = 3355 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:12 (Pym 47, 3143). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Pe, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Resh, .Ayin],
    [.He, .Zayin, .He],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 47 ∧ verseTotal .Hebrew v0_390 = 3143 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:13 (Pym 41, 4037). -/
def v0_391 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Bet, .Alef, .Het, .Tav],
    [.Ayin, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Shin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 41 ∧ verseTotal .Hebrew v0_391 = 4037 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:14 (Pym 72, 4075). -/
def v0_392 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal],
    [.Vav, .Yod, .Dalet, .Yod, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Lamed, .Kaf, .He],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 72 ∧ verseTotal .Hebrew v0_392 = 4075 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:15 (Pym 54, 5281). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Resh, .Shin, .Tav],
    [.Vav, .Het, .Qof, .Resh, .Tav],
    [.Vav, .Shin, .Alef, .Lamed, .Tav],
    [.He, .Yod, .Tet, .Bet],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Mem, .Tav],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Nun, .Ayin, .Shin, .Tav, .He],
    [.He, .Tav, .Vav, .Ayin, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 54 ∧ verseTotal .Hebrew v0_393 = 5281 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:16 (Pym 57, 4623). -/
def v0_394 : VerseOf .Hebrew := [
    [.He, .Kaf, .He],
    [.Tav, .Kaf, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.He, .Het, .Resh, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .He, .Mem, .Tav, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 57 ∧ verseTotal .Hebrew v0_394 = 4623 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:17 (Pym 79, 6665). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Lamed, .Lamed, .He],
    [.Tav, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.Resh, .Het, .Bet, .He],
    [.Vav, .Shin, .Resh, .Pe, .Tav],
    [.Bet, .Alef, .Shin],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Lamed, .Lamed, .He],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Tav, .Lamed],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Nun, .He],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 79 ∧ verseTotal .Hebrew v0_395 = 6665 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:18 (Pym 77, 4316). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Bet, .Qof],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Shin, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Het, .Mem, .KafFinal],
    [.Vav, .He, .Resh, .Bet, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 77 ∧ verseTotal .Hebrew v0_396 = 4316 := ⟨rfl, rfl⟩

/-- Deuteronomy 13:19 (Pym 71, 4997). -/
def v0_397 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 71 ∧ verseTotal .Hebrew v0_397 = 4997 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:1 (Pym 50, 3391). -/
def v0_398 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Gimel, .Dalet, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Mem, .Vav],
    [.Qof, .Resh, .Het, .He],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Tav]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 50 ∧ verseTotal .Hebrew v0_398 = 3391 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:2 (Pym 66, 3118). -/
def v0_399 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Bet, .KafFinal],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.Samekh, .Gimel, .Lamed, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 66 ∧ verseTotal .Hebrew v0_399 = 3118 := ⟨rfl, rfl⟩
