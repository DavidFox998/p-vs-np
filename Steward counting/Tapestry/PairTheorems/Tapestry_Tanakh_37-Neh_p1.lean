/-!
# The Tapestry — Tanakh 37-Neh, part 1 of 2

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


/-- Nehemiah 1:1 (Pym 55, 3667). -/
def v0_0 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Het, .Mem, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Kaf, .Lamed, .Yod, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Het, .Dalet, .Shin],
    [.Kaf, .Samekh, .Lamed, .Vav],
    [.Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 55 ∧ verseTotal .Hebrew v0_0 = 3667 := ⟨rfl, rfl⟩

/-- Nehemiah 1:2 (Pym 74, 3552). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Het, .Dalet],
    [.Mem, .Alef, .Het, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Shin, .Alef, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Pe, .Lamed, .Yod, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Resh, .Vav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Bet, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 74 ∧ verseTotal .Hebrew v0_1 = 3552 := ⟨rfl, rfl⟩

/-- Nehemiah 1:3 (Pym 80, 6741). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Resh, .Vav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Bet, .Yod],
    [.Shin, .MemFinal],
    [.Bet, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Bet, .Resh, .Ayin, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Vav, .Bet, .Het, .Resh, .Pe, .He],
    [.Vav, .Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Pe, .Resh, .Tsadi, .Tav],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .He],
    [.Nun, .Tsadi, .Tav, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 80 ∧ verseTotal .Hebrew v0_2 = 6741 := ⟨rfl, rfl⟩

/-- Nehemiah 1:4 (Pym 67, 3824). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Yod, .Shin, .Bet, .Tav, .Yod],
    [.Vav, .Alef, .Bet, .Kaf, .He],
    [.Vav, .Alef, .Tav, .Alef, .Bet, .Lamed, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .He, .Yod],
    [.Tsadi, .MemFinal],
    [.Vav, .Mem, .Tav, .Pe, .Lamed, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 67 ∧ verseTotal .Hebrew v0_3 = 3824 := ⟨rfl, rfl⟩

/-- Nehemiah 1:5 (Pym 64, 3545). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef],
    [.Shin, .Mem, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .Het, .Samekh, .Dalet],
    [.Lamed, .Alef, .He, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 64 ∧ verseTotal .Hebrew v0_4 = 3545 := ⟨rfl, rfl⟩

/-- Nehemiah 1:6 (Pym 131, 9073). -/
def v0_5 : VerseOf .Hebrew := [
    [.Tav, .He, .Yod],
    [.Nun, .Alef],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Qof, .Shin, .Bet, .Tav],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Pe, .Tav, .Vav, .Het, .Vav, .Tav],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Lamed, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tav, .Pe, .Lamed, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Mem, .Tav, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Het, .Tet, .Alef, .Nun, .Vav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 131 ∧ verseTotal .Hebrew v0_5 = 9073 := ⟨rfl, rfl⟩

/-- Nehemiah 1:7 (Pym 59, 5071). -/
def v0_6 : VerseOf .Hebrew := [
    [.Het, .Bet, .Lamed],
    [.Het, .Bet, .Lamed, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 59 ∧ verseTotal .Hebrew v0_6 = 5071 := ⟨rfl, rfl⟩

/-- Nehemiah 1:8 (Pym 55, 4862). -/
def v0_7 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Mem, .Ayin, .Lamed, .Vav],
    [.Alef, .Nun, .Yod],
    [.Alef, .Pe, .Yod, .TsadiFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 55 ∧ verseTotal .Hebrew v0_7 = 4862 := ⟨rfl, rfl⟩

/-- Nehemiah 1:9 (Pym 90, 8290). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Dalet, .Het, .Kaf, .MemFinal],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Qof, .Bet, .Tsadi, .MemFinal],
    [.Vav, .He, .Bet, .Vav, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 90 ∧ verseTotal .Hebrew v0_8 = 8290 := ⟨rfl, rfl⟩

/-- Nehemiah 1:10 (Pym 38, 1553). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .He, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .Yod, .Tav],
    [.Bet, .Kaf, .Het, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Yod, .Dalet, .KafFinal],
    [.He, .Het, .Zayin, .Qof, .He]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 38 ∧ verseTotal .Hebrew v0_9 = 1553 := ⟨rfl, rfl⟩

/-- Nehemiah 1:11 (Pym 115, 7550). -/
def v0_10 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Tav, .He, .Yod],
    [.Nun, .Alef],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Qof, .Shin, .Bet, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Lamed, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Pe, .Lamed, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .Het, .Pe, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het, .He],
    [.Nun, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Tav, .Nun, .He, .Vav],
    [.Lamed, .Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Mem, .Shin, .Qof, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 115 ∧ verseTotal .Hebrew v0_10 = 7550 := ⟨rfl, rfl⟩

/-- Nehemiah 2:1 (Pym 75, 5910). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Het, .Dalet, .Shin],
    [.Nun, .Yod, .Samekh, .NunFinal],
    [.Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Resh, .Tav, .Het, .Shin, .Samekh, .Tav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Yod, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Shin, .Alef],
    [.Alef, .Tav],
    [.He, .Yod, .Yod, .NunFinal],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Resh, .Ayin],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 75 ∧ verseTotal .Hebrew v0_11 = 5910 := ⟨rfl, rfl⟩

/-- Nehemiah 2:2 (Pym 60, 2455). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Yod, .Nun, .KafFinal],
    [.Het, .Vav, .Lamed, .He],
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Resh, .Ayin],
    [.Lamed, .Bet],
    [.Vav, .Alef, .Yod, .Resh, .Alef],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 60 ∧ verseTotal .Hebrew v0_12 = 2455 := ⟨rfl, rfl⟩

/-- Nehemiah 2:3 (Pym 70, 4733). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .Het, .Yod, .He],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Pe, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Yod, .Tav],
    [.Qof, .Bet, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Tav, .Yod],
    [.Het, .Resh, .Bet, .He],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .He],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 70 ∧ verseTotal .Hebrew v0_13 = 4733 := ⟨rfl, rfl⟩

/-- Nehemiah 2:4 (Pym 41, 2416). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Zayin, .He],
    [.Alef, .Tav, .He],
    [.Mem, .Bet, .Qof, .Shin],
    [.Vav, .Alef, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 41 ∧ verseTotal .Hebrew v0_14 = 2416 := ⟨rfl, rfl⟩

/-- Nehemiah 2:5 (Pym 71, 3890). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Qof, .Bet, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Tav, .Yod],
    [.Vav, .Alef, .Bet, .Nun, .Nun, .He]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 71 ∧ verseTotal .Hebrew v0_15 = 3890 := ⟨rfl, rfl⟩

/-- Nehemiah 2:6 (Pym 77, 4725). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Gimel, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Alef, .Tsadi, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Mem, .He, .Lamed, .Kaf, .KafFinal],
    [.Vav, .Mem, .Tav, .Yod],
    [.Tav, .Shin, .Vav, .Bet],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .Vav],
    [.Zayin, .Mem, .NunFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 77 ∧ verseTotal .Hebrew v0_16 = 4725 := ⟨rfl, rfl⟩

/-- Nehemiah 2:7 (Pym 72, 4379). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Alef, .Gimel, .Resh, .Vav, .Tav],
    [.Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Het, .Vav, .Vav, .Tav],
    [.Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Bet, .Yod, .Resh, .Vav, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 72 ∧ verseTotal .Hebrew v0_17 = 4379 := ⟨rfl, rfl⟩

/-- Nehemiah 2:8 (Pym 111, 8984). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Gimel, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Samekh, .PeFinal],
    [.Shin, .Mem, .Resh],
    [.He, .Pe, .Resh, .Dalet, .Samekh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Qof, .Resh, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Resh, .Yod],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Vav, .Lamed, .Het, .Vav, .Mem, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod, .Dalet],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 111 ∧ verseTotal .Hebrew v0_18 = 8984 := ⟨rfl, rfl⟩

/-- Nehemiah 2:9 (Pym 62, 4485). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Het, .Vav, .Vav, .Tav],
    [.Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Gimel, .Resh, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Ayin, .Mem, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 62 ∧ verseTotal .Hebrew v0_19 = 4485 := ⟨rfl, rfl⟩

/-- Nehemiah 2:10 (Pym 69, 3458). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.He, .Het, .Resh, .Nun, .Yod],
    [.Vav, .Tet, .Vav, .Bet, .Yod, .He],
    [.He, .Ayin, .Bet, .Dalet],
    [.He, .Ayin, .Mem, .Nun, .Yod],
    [.Vav, .Yod, .Resh, .Ayin],
    [.Lamed, .He, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Tet, .Vav, .Bet, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 69 ∧ verseTotal .Hebrew v0_20 = 3458 := ⟨rfl, rfl⟩

/-- Nehemiah 2:11 (Pym 27, 1730). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .He, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 27 ∧ verseTotal .Hebrew v0_21 = 1730 := ⟨rfl, rfl⟩

/-- Nehemiah 2:12 (Pym 93, 4713). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Vav, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Ayin, .Tet],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Gimel, .Dalet, .Tav, .Yod],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Mem, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Resh, .Kaf, .Bet],
    [.Bet, .He]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 93 ∧ verseTotal .Hebrew v0_22 = 4713 := ⟨rfl, rfl⟩

/-- Nehemiah 2:13 (Pym 84, 6473). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tsadi, .Alef, .He],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Gimel, .Yod, .Alef],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Tav, .Nun, .Yod, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Alef, .Shin, .Pe, .Tav],
    [.Vav, .Alef, .He, .Yod],
    [.Shin, .Bet, .Resh],
    [.Bet, .Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Pe, .Resh, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .He],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 84 ∧ verseTotal .Hebrew v0_23 = 6473 := ⟨rfl, rfl⟩

/-- Nehemiah 2:14 (Pym 46, 3224). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Resh, .Kaf, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Bet, .He, .Mem, .He],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Tav, .Het, .Tav, .Yod]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 46 ∧ verseTotal .Hebrew v0_24 = 3224 := ⟨rfl, rfl⟩

/-- Nehemiah 2:15 (Pym 50, 2114). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Yod],
    [.Ayin, .Lamed, .He],
    [.Bet, .Nun, .Het, .Lamed],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Alef, .He, .Yod],
    [.Shin, .Bet, .Resh],
    [.Bet, .Het, .Vav, .Mem, .He],
    [.Vav, .Alef, .Shin, .Vav, .Bet],
    [.Vav, .Alef, .Bet, .Vav, .Alef],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Gimel, .Yod, .Alef],
    [.Vav, .Alef, .Shin, .Vav, .Bet]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 50 ∧ verseTotal .Hebrew v0_25 = 2114 := ⟨rfl, rfl⟩

/-- Nehemiah 2:16 (Pym 83, 3787). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Nun, .He],
    [.He, .Lamed, .Kaf, .Tav, .Yod],
    [.Vav, .Mem, .He],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Vav, .Lamed, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Yod, .Tav, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Ayin, .Dalet],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Gimel, .Dalet, .Tav, .Yod]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 83 ∧ verseTotal .Hebrew v0_26 = 3787 := ⟨rfl, rfl⟩

/-- Nehemiah 2:17 (Pym 90, 6756). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Yod, .MemFinal],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Het, .Resh, .Bet, .He],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .He],
    [.Nun, .Tsadi, .Tav, .Vav],
    [.Bet, .Alef, .Shin],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Resh, .Pe, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 90 ∧ verseTotal .Hebrew v0_27 = 6756 := ⟨rfl, rfl⟩

/-- Nehemiah 2:18 (Pym 80, 3230). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Gimel, .Yod, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Alef],
    [.Tet, .Vav, .Bet, .He],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Alef, .PeFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Qof, .Vav, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .Vav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Lamed, .Tet, .Vav, .Bet, .He]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 80 ∧ verseTotal .Hebrew v0_28 = 3230 := ⟨rfl, rfl⟩

/-- Nehemiah 2:19 (Pym 98, 5021). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.He, .Het, .Resh, .Nun, .Yod],
    [.Vav, .Tet, .Bet, .Yod, .He],
    [.He, .Ayin, .Bet, .Dalet],
    [.He, .Ayin, .Mem, .Vav, .Nun, .Yod],
    [.Vav, .Gimel, .Shin, .MemFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod],
    [.Vav, .Yod, .Lamed, .Ayin, .Gimel, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Bet, .Zayin, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.He, .Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Resh, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 98 ∧ verseTotal .Hebrew v0_29 = 5021 := ⟨rfl, rfl⟩

/-- Nehemiah 2:20 (Pym 89, 3897). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Yod, .Bet],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Vav, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Tsadi, .Lamed, .Yod, .Het],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Nun, .Qof, .Vav, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Lamed, .Qof],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 89 ∧ verseTotal .Hebrew v0_30 = 3897 := ⟨rfl, rfl⟩

/-- Nehemiah 3:1 (Pym 94, 4375). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.He, .Mem, .He],
    [.Qof, .Dalet, .Shin, .Vav, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Dalet, .Lamed, .Tav, .Tav, .Yod, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Mem, .Alef, .He],
    [.Qof, .Dalet, .Shin, .Vav, .He, .Vav],
    [.Ayin, .Dalet],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Het, .Nun, .Nun, .Alef, .Lamed]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 94 ∧ verseTotal .Hebrew v0_31 = 4375 := ⟨rfl, rfl⟩

/-- Nehemiah 3:2 (Pym 36, 1488). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Nun, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Resh, .Het, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Nun, .He],
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 36 ∧ verseTotal .Hebrew v0_32 = 1488 := ⟨rfl, rfl⟩

/-- Nehemiah 3:3 (Pym 57, 3097). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.He, .Dalet, .Gimel, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Samekh, .Nun, .Alef, .He],
    [.He, .Mem, .He],
    [.Qof, .Resh, .Vav, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Dalet, .Lamed, .Tav, .Tav, .Yod, .Vav],
    [.Mem, .Nun, .Ayin, .Vav, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod, .Vav]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 57 ∧ verseTotal .Hebrew v0_33 = 3097 := ⟨rfl, rfl⟩

/-- Nehemiah 3:4 (Pym 81, 3599). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Mem, .Resh, .Mem, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.He, .Qof, .Vav, .TsadiFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Kaf, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Yod, .Zayin, .Bet, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Nun, .Alef]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 81 ∧ verseTotal .Hebrew v0_34 = 3599 := ⟨rfl, rfl⟩

/-- Nehemiah 3:5 (Pym 49, 2182). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.He, .Tav, .Qof, .Vav, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Yod, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Tsadi, .Vav, .Resh, .MemFinal],
    [.Bet, .Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 49 ∧ verseTotal .Hebrew v0_35 = 2182 := ⟨rfl, rfl⟩

/-- Nehemiah 3:6 (Pym 75, 4155). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.He, .Yod, .Shin, .Nun, .He],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Yod, .Vav, .Yod, .Dalet, .Ayin],
    [.Bet, .NunFinal],
    [.Pe, .Samekh, .Het],
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Samekh, .Vav, .Dalet, .Yod, .He],
    [.He, .Mem, .He],
    [.Qof, .Resh, .Vav, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Dalet, .Lamed, .Tav, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Nun, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod, .Vav]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 75 ∧ verseTotal .Hebrew v0_36 = 4155 := ⟨rfl, rfl⟩

/-- Nehemiah 3:7 (Pym 62, 3154). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Mem, .Lamed, .Tet, .Yod, .He],
    [.He, .Gimel, .Bet, .Ayin, .Nun, .Yod],
    [.Vav, .Yod, .Dalet, .Vav, .NunFinal],
    [.He, .Mem, .Resh, .Nun, .Tav, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .He, .Mem, .Tsadi, .Pe, .He],
    [.Lamed, .Kaf, .Samekh, .Alef],
    [.Pe, .Het, .Tav],
    [.Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 62 ∧ verseTotal .Hebrew v0_37 = 3154 := ⟨rfl, rfl⟩

/-- Nehemiah 3:8 (Pym 76, 2913). -/
def v0_38 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Het, .Resh, .He, .Yod, .He],
    [.Tsadi, .Vav, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.He, .Resh, .Qof, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Het, .Vav, .Mem, .He],
    [.He, .Resh, .Het, .Bet, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 76 ∧ verseTotal .Hebrew v0_38 = 2913 := ⟨rfl, rfl⟩

/-- Nehemiah 3:9 (Pym 34, 2175). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Resh, .Pe, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh],
    [.Shin, .Resh],
    [.Het, .Tsadi, .Yod],
    [.Pe, .Lamed, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 34 ∧ verseTotal .Hebrew v0_39 = 2175 := ⟨rfl, rfl⟩

/-- Nehemiah 3:10 (Pym 53, 2192). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Yod, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Resh, .Vav, .Mem, .PeFinal],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Het, .Tet, .Vav, .Shin],
    [.Bet, .NunFinal],
    [.Het, .Shin, .Bet, .Nun, .Yod, .He]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 53 ∧ verseTotal .Hebrew v0_40 = 2192 := ⟨rfl, rfl⟩

/-- Nehemiah 3:11 (Pym 50, 3450). -/
def v0_41 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Resh, .MemFinal],
    [.Vav, .Het, .Shin, .Vav, .Bet],
    [.Bet, .NunFinal],
    [.Pe, .Het, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Tav, .Nun, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 50 ∧ verseTotal .Hebrew v0_41 = 3450 := ⟨rfl, rfl⟩

/-- Nehemiah 3:12 (Pym 46, 2849). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.He, .Lamed, .Vav, .Het, .Shin],
    [.Shin, .Resh],
    [.Het, .Tsadi, .Yod],
    [.Pe, .Lamed, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 46 ∧ verseTotal .Hebrew v0_42 = 2849 := ⟨rfl, rfl⟩

/-- Nehemiah 3:13 (Pym 83, 4855). -/
def v0_43 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.He, .Gimel, .Yod, .Alef],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Zayin, .Nun, .Vav, .Het],
    [.He, .Mem, .He],
    [.Bet, .Nun, .Vav, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Dalet, .Lamed, .Tav, .Tav, .Yod, .Vav],
    [.Mem, .Nun, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Alef, .Mem, .He],
    [.Bet, .Het, .Vav, .Mem, .He],
    [.Ayin, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.He, .Shin, .Pe, .Vav, .Tav]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 83 ∧ verseTotal .Hebrew v0_43 = 4855 := ⟨rfl, rfl⟩

/-- Nehemiah 3:14 (Pym 72, 5153). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.He, .Alef, .Shin, .Pe, .Vav, .Tav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Bet, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Shin, .Resh],
    [.Pe, .Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Kaf, .Resh, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .Nun, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet],
    [.Dalet, .Lamed, .Tav, .Tav, .Yod, .Vav],
    [.Mem, .Nun, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod, .Vav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 72 ∧ verseTotal .Hebrew v0_44 = 5153 := ⟨rfl, rfl⟩

/-- Nehemiah 3:15 (Pym 123, 7925). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .NunFinal],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Shin, .Lamed, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Kaf, .Lamed],
    [.Het, .Zayin, .He],
    [.Shin, .Resh],
    [.Pe, .Lamed, .KafFinal],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .Nun, .Vav],
    [.Vav, .Yod, .Tet, .Lamed, .Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Dalet, .Lamed, .Tav, .Tav, .Yod, .Vav],
    [.Mem, .Nun, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Resh, .Yod, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Bet, .Resh, .Kaf, .Tav],
    [.He, .Shin, .Lamed, .Het],
    [.Lamed, .Gimel, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Yod, .Vav, .Resh, .Dalet, .Vav, .Tav],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 123 ∧ verseTotal .Hebrew v0_45 = 7925 := ⟨rfl, rfl⟩

/-- Nehemiah 3:16 (Pym 75, 4078). -/
def v0_46 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Nun, .Het, .Mem, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Bet, .Vav, .Qof],
    [.Shin, .Resh],
    [.Het, .Tsadi, .Yod],
    [.Pe, .Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Tsadi, .Vav, .Resh],
    [.Ayin, .Dalet],
    [.Nun, .Gimel, .Dalet],
    [.Qof, .Bet, .Resh, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Ayin, .Dalet],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.He, .Ayin, .Shin, .Vav, .Yod, .He],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 75 ∧ verseTotal .Hebrew v0_46 = 4078 := ⟨rfl, rfl⟩

/-- Nehemiah 3:17 (Pym 58, 2514). -/
def v0_47 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Resh, .Het, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Shin, .Resh],
    [.Het, .Tsadi, .Yod],
    [.Pe, .Lamed, .KafFinal],
    [.Qof, .Ayin, .Yod, .Lamed, .He],
    [.Lamed, .Pe, .Lamed, .Kaf, .Vav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 58 ∧ verseTotal .Hebrew v0_47 = 2514 := ⟨rfl, rfl⟩

/-- Nehemiah 3:18 (Pym 38, 1514). -/
def v0_48 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Bet, .Vav, .Yod],
    [.Bet, .NunFinal],
    [.Het, .Nun, .Dalet, .Dalet],
    [.Shin, .Resh],
    [.Het, .Tsadi, .Yod],
    [.Pe, .Lamed, .KafFinal],
    [.Qof, .Ayin, .Yod, .Lamed, .He]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 38 ∧ verseTotal .Hebrew v0_48 = 1514 := ⟨rfl, rfl⟩

/-- Nehemiah 3:19 (Pym 49, 3852). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Shin, .Resh],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Mem, .Dalet, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Ayin, .Lamed, .Tav],
    [.He, .Nun, .Shin, .Qof],
    [.He, .Mem, .Qof, .Tsadi, .Ayin]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 49 ∧ verseTotal .Hebrew v0_49 = 3852 := ⟨rfl, rfl⟩

/-- Nehemiah 3:20 (Pym 61, 3537). -/
def v0_50 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Resh, .He],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Zayin, .Bet, .Yod],
    [.Mem, .Dalet, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Tsadi, .Vav, .Ayin],
    [.Ayin, .Dalet],
    [.Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 61 ∧ verseTotal .Hebrew v0_50 = 3537 := ⟨rfl, rfl⟩

/-- Nehemiah 3:21 (Pym 65, 5375). -/
def v0_51 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Mem, .Resh, .Mem, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.He, .Qof, .Vav, .TsadiFinal],
    [.Mem, .Dalet, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Mem, .Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Vav, .Ayin, .Dalet],
    [.Tav, .Kaf, .Lamed, .Yod, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 65 ∧ verseTotal .Hebrew v0_51 = 5375 := ⟨rfl, rfl⟩

/-- Nehemiah 3:22 (Pym 26, 1103). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Kaf, .Kaf, .Resh]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 26 ∧ verseTotal .Hebrew v0_52 = 1103 := ⟨rfl, rfl⟩

/-- Nehemiah 3:23 (Pym 63, 3238). -/
def v0_53 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Het, .Shin, .Vav, .Bet],
    [.Nun, .Gimel, .Dalet],
    [.Bet, .Yod, .Tav, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Nun, .Nun, .Yod, .He],
    [.Alef, .Tsadi, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 63 ∧ verseTotal .Hebrew v0_53 = 3238 := ⟨rfl, rfl⟩

/-- Nehemiah 3:24 (Pym 51, 2699). -/
def v0_54 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Nun, .Vav, .Yod],
    [.Bet, .NunFinal],
    [.Het, .Nun, .Dalet, .Dalet],
    [.Mem, .Dalet, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Ayin, .Dalet],
    [.He, .Mem, .Qof, .Tsadi, .Vav, .Ayin],
    [.Vav, .Ayin, .Dalet],
    [.He, .Pe, .Nun, .He]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 51 ∧ verseTotal .Hebrew v0_54 = 2699 := ⟨rfl, rfl⟩

/-- Nehemiah 3:25 (Pym 71, 3656). -/
def v0_55 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Zayin, .Yod],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.He, .Mem, .Qof, .Tsadi, .Vav, .Ayin],
    [.Vav, .He, .Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Yod, .Vav, .Tsadi, .Alef],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Pe, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Pe, .Resh, .Ayin, .Shin]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 71 ∧ verseTotal .Hebrew v0_55 = 3656 := ⟨rfl, rfl⟩

/-- Nehemiah 3:26 (Pym 48, 2417). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Pe, .Lamed],
    [.Ayin, .Dalet],
    [.Nun, .Gimel, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Zayin, .Resh, .Het],
    [.Vav, .He, .Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Yod, .Vav, .Tsadi, .Alef]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 48 ∧ verseTotal .Hebrew v0_56 = 2417 := ⟨rfl, rfl⟩

/-- Nehemiah 3:27 (Pym 54, 2853). -/
def v0_57 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.He, .Tav, .Qof, .Ayin, .Yod, .MemFinal],
    [.Mem, .Dalet, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.He, .Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Yod, .Vav, .Tsadi, .Alef],
    [.Vav, .Ayin, .Dalet],
    [.Het, .Vav, .Mem, .Tav],
    [.He, .Ayin, .Pe, .Lamed]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 54 ∧ verseTotal .Hebrew v0_57 = 2853 := ⟨rfl, rfl⟩

/-- Nehemiah 3:28 (Pym 35, 1973). -/
def v0_58 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 35 ∧ verseTotal .Hebrew v0_58 = 1973 := ⟨rfl, rfl⟩

/-- Nehemiah 3:29 (Pym 60, 3916). -/
def v0_59 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Nun, .Gimel, .Dalet],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Shin, .Kaf, .Nun, .Yod, .He],
    [.Shin, .Mem, .Resh],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Zayin, .Resh, .Het]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 60 ∧ verseTotal .Hebrew v0_59 = 3916 := ⟨rfl, rfl⟩

/-- Nehemiah 3:30 (Pym 70, 4192). -/
def v0_60 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .He],
    [.Vav, .Het, .Nun, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Lamed, .PeFinal],
    [.He, .Shin, .Shin, .Yod],
    [.Mem, .Dalet, .He],
    [.Shin, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Kaf, .Yod, .He],
    [.Nun, .Gimel, .Dalet],
    [.Nun, .Shin, .Kaf, .Tav, .Vav]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 70 ∧ verseTotal .Hebrew v0_60 = 4192 := ⟨rfl, rfl⟩

/-- Nehemiah 3:31 (Pym 62, 3839). -/
def v0_61 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Bet, .NunFinal],
    [.He, .Tsadi, .Resh, .Pe, .Yod],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Nun, .Gimel, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Pe, .Qof, .Dalet],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.He, .Pe, .Nun, .He]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 62 ∧ verseTotal .Hebrew v0_61 = 3839 := ⟨rfl, rfl⟩

/-- Nehemiah 3:32 (Pym 39, 2336). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.He, .Pe, .Nun, .He],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.He, .Tsadi, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Kaf, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 39 ∧ verseTotal .Hebrew v0_62 = 2336 := ⟨rfl, rfl⟩

/-- Nehemiah 3:33 (Pym 64, 2768). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Bet, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Kaf, .Ayin, .Samekh],
    [.He, .Resh, .Bet, .He],
    [.Vav, .Yod, .Lamed, .Ayin, .Gimel],
    [.Ayin, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 64 ∧ verseTotal .Hebrew v0_63 = 2768 := ⟨rfl, rfl⟩

/-- Nehemiah 3:34 (Pym 104, 5109). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Het, .Yod, .Lamed],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Alef, .Mem, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.He, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.He, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.He, .Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Yod, .Het, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .Mem, .Vav, .Tav],
    [.He, .Ayin, .Pe, .Resh],
    [.Vav, .He, .Mem, .He],
    [.Shin, .Resh, .Vav, .Pe, .Vav, .Tav]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 104 ∧ verseTotal .Hebrew v0_64 = 5109 := ⟨rfl, rfl⟩

/-- Nehemiah 3:35 (Pym 56, 2794). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Vav, .Bet, .Yod, .He],
    [.He, .Ayin, .Mem, .Nun, .Yod],
    [.Alef, .Tsadi, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Bet, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Ayin, .Lamed, .He],
    [.Shin, .Vav, .Ayin, .Lamed],
    [.Vav, .Pe, .Resh, .TsadiFinal],
    [.Het, .Vav, .Mem, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 56 ∧ verseTotal .Hebrew v0_65 = 2794 := ⟨rfl, rfl⟩

/-- Nehemiah 3:36 (Pym 51, 3406). -/
def v0_66 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Bet, .Vav, .Zayin, .He],
    [.Vav, .He, .Shin, .Bet],
    [.Het, .Resh, .Pe, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Vav, .Tav, .Nun, .MemFinal],
    [.Lamed, .Bet, .Zayin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Yod, .He]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 51 ∧ verseTotal .Hebrew v0_66 = 3406 := ⟨rfl, rfl⟩

/-- Nehemiah 3:37 (Pym 48, 2362). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Kaf, .Samekh],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Het, .He],
    [.Kaf, .Yod],
    [.He, .Kaf, .Ayin, .Yod, .Samekh, .Vav],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.He, .Bet, .Vav, .Nun, .Yod, .MemFinal]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 48 ∧ verseTotal .Hebrew v0_67 = 2362 := ⟨rfl, rfl⟩

/-- Nehemiah 3:38 (Pym 44, 2894). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Tav, .Qof, .Shin, .Resh],
    [.Kaf, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Ayin, .Dalet],
    [.Het, .Tsadi, .Yod, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Bet],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 44 ∧ verseTotal .Hebrew v0_68 = 2894 := ⟨rfl, rfl⟩

/-- Nehemiah 4:1 (Pym 94, 5301). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.Vav, .Tet, .Vav, .Bet, .Yod, .He],
    [.Vav, .He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Shin, .Dalet, .Vav, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Tav, .He],
    [.Alef, .Resh, .Vav, .Kaf, .He],
    [.Lamed, .Het, .Mem, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Het, .Lamed, .Vav],
    [.He, .Pe, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .He, .Samekh, .Tav, .MemFinal],
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 94 ∧ verseTotal .Hebrew v0_69 = 5301 := ⟨rfl, rfl⟩

/-- Nehemiah 4:2 (Pym 41, 2809). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh, .Vav],
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Tav, .Vav, .Ayin, .He]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 41 ∧ verseTotal .Hebrew v0_70 = 2809 := ⟨rfl, rfl⟩

/-- Nehemiah 4:3 (Pym 44, 2046). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Ayin, .Mem, .Yod, .Dalet],
    [.Mem, .Shin, .Mem, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 44 ∧ verseTotal .Hebrew v0_71 = 2046 := ⟨rfl, rfl⟩

/-- Nehemiah 4:4 (Pym 50, 2142). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Shin, .Lamed],
    [.Kaf, .Het],
    [.He, .Samekh, .Bet, .Lamed],
    [.Vav, .He, .Ayin, .Pe, .Resh],
    [.He, .Resh, .Bet, .He],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Het, .Vav, .Mem, .He]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 50 ∧ verseTotal .Hebrew v0_72 = 2142 := ⟨rfl, rfl⟩

/-- Nehemiah 4:5 (Pym 61, 3706). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tsadi, .Resh, .Yod, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Kaf, .MemFinal],
    [.Vav, .He, .Resh, .Gimel, .Nun, .Vav, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 61 ∧ verseTotal .Hebrew v0_73 = 3706 := ⟨rfl, rfl⟩

/-- Nehemiah 4:6 (Pym 67, 4390). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Lamed, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Ayin, .Shin, .Resh],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Vav, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 67 ∧ verseTotal .Hebrew v0_74 = 4390 := ⟨rfl, rfl⟩

/-- Nehemiah 4:7 (Pym 76, 5977). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Mem, .Yod, .Dalet],
    [.Mem, .Tav, .Het, .Tav, .Yod, .Vav, .Tav],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Lamed, .Het, .Vav, .Mem, .He],
    [.Bet, .Tsadi, .Het, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Ayin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Het, .Resh, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Resh, .Mem, .Het, .Yod, .He, .MemFinal],
    [.Vav, .Qof, .Shin, .Tav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 76 ∧ verseTotal .Hebrew v0_75 = 5977 := ⟨rfl, rfl⟩

/-- Nehemiah 4:8 (Pym 108, 5579). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Vav, .Alef, .Qof, .Vav, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef],
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Vav, .He, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Nun, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 108 ∧ verseTotal .Hebrew v0_76 = 5579 := ⟨rfl, rfl⟩

/-- Nehemiah 4:9 (Pym 71, 4091). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Pe, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Tav, .MemFinal],
    [.Vav, .Nun, .Shin, .Vav, .Bet],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 71 ∧ verseTotal .Hebrew v0_77 = 4091 := ⟨rfl, rfl⟩

/-- Nehemiah 4:10 (Pym 91, 5091). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Het, .Tsadi, .Yod],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Het, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Het, .Zayin, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Mem, .Het, .Yod, .MemFinal],
    [.He, .Mem, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .He, .Shin, .Resh, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 91 ∧ verseTotal .Hebrew v0_78 = 5091 := ⟨rfl, rfl⟩

/-- Nehemiah 4:11 (Pym 56, 3357). -/
def v0_79 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Het, .Vav, .Mem, .He],
    [.Vav, .He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Bet, .Samekh, .Bet, .Lamed],
    [.Ayin, .Mem, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Het, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Shin, .He],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Alef, .Het, .Tav],
    [.Mem, .Het, .Zayin, .Qof, .Tav],
    [.He, .Shin, .Lamed, .Het]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 56 ∧ verseTotal .Hebrew v0_79 = 3357 := ⟨rfl, rfl⟩

/-- Nehemiah 4:12 (Pym 48, 2989). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Het, .Resh, .Bet, .Vav],
    [.Alef, .Samekh, .Vav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Vav, .Qof, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Alef, .Tsadi, .Lamed, .Yod]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 48 ∧ verseTotal .Hebrew v0_80 = 2989 := ⟨rfl, rfl⟩

/-- Nehemiah 4:13 (Pym 77, 3451). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Resh, .Bet, .He],
    [.Vav, .Resh, .Het, .Bet, .He],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Pe, .Resh, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Resh, .Het, .Vav, .Qof, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Het, .Yod, .Vav]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 77 ∧ verseTotal .Hebrew v0_81 = 3451 := ⟨rfl, rfl⟩

/-- Nehemiah 4:14 (Pym 49, 3949). -/
def v0_82 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Shin, .Vav, .Pe, .Resh],
    [.Shin, .Mem, .He],
    [.Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Yod, .Lamed, .Het, .MemFinal],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 49 ∧ verseTotal .Hebrew v0_82 = 3949 := ⟨rfl, rfl⟩

/-- Nehemiah 4:15 (Pym 55, 3035). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Het, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Het, .Zayin, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Resh, .Mem, .Het, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Shin, .Het, .Resh],
    [.Ayin, .Dalet],
    [.Tsadi, .Alef, .Tav],
    [.He, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 55 ∧ verseTotal .Hebrew v0_83 = 3035 := ⟨rfl, rfl⟩

/-- Nehemiah 4:16 (Pym 66, 4026). -/
def v0_84 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Nun, .Ayin, .Resh, .Vav],
    [.Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Nun, .Vav],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Mem, .Shin, .Mem, .Resh],
    [.Vav, .He, .Yod, .Vav, .MemFinal],
    [.Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 66 ∧ verseTotal .Hebrew v0_84 = 4026 := ⟨rfl, rfl⟩

/-- Nehemiah 4:17 (Pym 63, 3601). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Het, .Yod],
    [.Vav, .Nun, .Ayin, .Resh, .Yod],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Shin, .Mem, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Pe, .Shin, .Tet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Dalet, .Yod, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Shin, .Lamed, .Het, .Vav],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 63 ∧ verseTotal .Hebrew v0_85 = 3601 := ⟨rfl, rfl⟩

/-- Nehemiah 5:1 (Pym 36, 1830). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Tsadi, .Ayin, .Qof, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 36 ∧ verseTotal .Hebrew v0_86 = 1830 := ⟨rfl, rfl⟩

/-- Nehemiah 5:2 (Pym 51, 2534). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Nun, .Qof, .Het, .He],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Nun, .Alef, .Kaf, .Lamed, .He],
    [.Vav, .Nun, .Het, .Yod, .He]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 51 ∧ verseTotal .Hebrew v0_87 = 2534 := ⟨rfl, rfl⟩

/-- Nehemiah 5:3 (Pym 52, 3621). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Shin, .Dalet, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Nun, .Qof, .Het, .He],
    [.Dalet, .Gimel, .NunFinal],
    [.Bet, .Resh, .Ayin, .Bet]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 52 ∧ verseTotal .Hebrew v0_88 = 3621 := ⟨rfl, rfl⟩

/-- Nehemiah 5:4 (Pym 40, 3041). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Vav, .Yod, .Nun, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Mem, .Dalet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Dalet, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 40 ∧ verseTotal .Hebrew v0_89 = 3041 := ⟨rfl, rfl⟩

/-- Nehemiah 5:5 (Pym 112, 7281). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Bet, .Shin, .Resh],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Bet, .Shin, .Resh, .Nun, .Vav],
    [.Kaf, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Nun, .Kaf, .Bet, .Shin, .Vav, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Alef, .Lamed],
    [.Yod, .Dalet, .Nun, .Vav],
    [.Vav, .Shin, .Dalet, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 112 ∧ verseTotal .Hebrew v0_90 = 7281 := ⟨rfl, rfl⟩

/-- Nehemiah 5:6 (Pym 38, 3377). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Ayin, .Qof, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 38 ∧ verseTotal .Hebrew v0_91 = 3377 := ⟨rfl, rfl⟩

/-- Nehemiah 5:7 (Pym 78, 4369). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Alef, .Resh, .Yod, .Bet, .He],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .Alef],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Qof, .He, .Lamed, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 78 ∧ verseTotal .Hebrew v0_92 = 4369 := ⟨rfl, rfl⟩

/-- Nehemiah 5:8 (Pym 94, 4724). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Qof, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Nun, .Mem, .Kaf, .Resh, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Dalet, .Yod],
    [.Bet, .Nun, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Mem, .Kaf, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Mem, .Kaf, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Het, .Resh, .Yod, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 94 ∧ verseTotal .Hebrew v0_93 = 4724 := ⟨rfl, rfl⟩

/-- Nehemiah 5:9 (Pym 60, 3968). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .Yod, .Resh, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Mem, .Het, .Resh, .Pe, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Nun, .Vav]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 60 ∧ verseTotal .Hebrew v0_94 = 3968 := ⟨rfl, rfl⟩

/-- Nehemiah 5:10 (Pym 44, 2084). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Het, .Yod],
    [.Vav, .Nun, .Ayin, .Resh, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Dalet, .Gimel, .NunFinal],
    [.Nun, .Ayin, .Zayin, .Bet, .He],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Alef],
    [.He, .Zayin, .He]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 44 ∧ verseTotal .Hebrew v0_95 = 2084 := ⟨rfl, rfl⟩

/-- Nehemiah 5:11 (Pym 77, 5845). -/
def v0_96 : VerseOf .Hebrew := [
    [.He, .Shin, .Yod, .Bet, .Vav],
    [.Nun, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .He, .Yod, .Vav, .MemFinal],
    [.Shin, .Dalet, .Tav, .Yod, .He, .MemFinal],
    [.Kaf, .Resh, .Mem, .Yod, .He, .MemFinal],
    [.Zayin, .Yod, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Dalet, .Gimel, .NunFinal],
    [.He, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .He, .Yod, .Tsadi, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 77 ∧ verseTotal .Hebrew v0_96 = 5845 := ⟨rfl, rfl⟩

/-- Nehemiah 5:12 (Pym 69, 5185). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Shin, .Yod, .Bet],
    [.Vav, .Mem, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Bet, .Qof, .Shin],
    [.Kaf, .NunFinal],
    [.Nun, .Ayin, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Alef, .Vav, .Mem, .Resh],
    [.Vav, .Alef, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Bet, .Yod, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 69 ∧ verseTotal .Hebrew v0_97 = 5185 := ⟨rfl, rfl⟩

/-- Nehemiah 5:13 (Pym 123, 6855). -/
def v0_98 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Het, .Tsadi, .Nun, .Yod],
    [.Nun, .Ayin, .Resh, .Tav, .Yod],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Kaf, .Kaf, .He],
    [.Yod, .Nun, .Ayin, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Mem, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Mem, .Yod, .Gimel, .Yod, .Ayin, .Vav],
    [.Vav, .Kaf, .Kaf, .He],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Ayin, .Vav, .Resh],
    [.Vav, .Resh, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Alef, .Mem, .NunFinal],
    [.Vav, .Yod, .He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 123 ∧ verseTotal .Hebrew v0_98 = 6855 := ⟨rfl, rfl⟩

/-- Nehemiah 5:14 (Pym 103, 9704). -/
def v0_99 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Yod],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Pe, .Het, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Resh, .Tav, .Het, .Shin, .Samekh, .Tav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Het, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.He, .Pe, .Het, .He],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 103 ∧ verseTotal .Hebrew v0_99 = 9704 := ⟨rfl, rfl⟩

/-- Nehemiah 5:15 (Pym 107, 6400). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Het, .Vav, .Tav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .Bet, .Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Mem, .He, .MemFinal],
    [.Bet, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Alef, .Het, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Nun, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Tet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .Resh, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 107 ∧ verseTotal .Hebrew v0_100 = 6400 := ⟨rfl, rfl⟩

/-- Nehemiah 5:16 (Pym 58, 3286). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.He, .Het, .Vav, .Mem, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Het, .Zayin, .Qof, .Tav, .Yod],
    [.Vav, .Shin, .Dalet, .He],
    [.Lamed, .Alef],
    [.Qof, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Qof, .Bet, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 58 ∧ verseTotal .Hebrew v0_101 = 3286 := ⟨rfl, rfl⟩

/-- Nehemiah 5:17 (Pym 63, 2875). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .He, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Het, .Nun, .Yod]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 63 ∧ verseTotal .Hebrew v0_102 = 2875 := ⟨rfl, rfl⟩

/-- Nehemiah 5:18 (Pym 107, 7039). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Shin, .Vav, .Resh],
    [.Alef, .Het, .Dalet],
    [.Tsadi, .Alef, .NunFinal],
    [.Shin, .Shin],
    [.Bet, .Resh, .Resh, .Vav, .Tav],
    [.Vav, .Tsadi, .Pe, .Resh, .Yod, .MemFinal],
    [.Nun, .Ayin, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Yod, .NunFinal],
    [.Lamed, .He, .Resh, .Bet, .He],
    [.Vav, .Ayin, .MemFinal],
    [.Zayin, .He],
    [.Lamed, .Het, .MemFinal],
    [.He, .Pe, .Het, .He],
    [.Lamed, .Alef],
    [.Bet, .Qof, .Shin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet, .He],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 107 ∧ verseTotal .Hebrew v0_103 = 7039 := ⟨rfl, rfl⟩

/-- Nehemiah 5:19 (Pym 33, 1943). -/
def v0_104 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 33 ∧ verseTotal .Hebrew v0_104 = 1943 := ⟨rfl, rfl⟩

/-- Nehemiah 6:1 (Pym 101, 7294). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Lamed, .Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.Vav, .Tet, .Vav, .Bet, .Yod, .He],
    [.Vav, .Lamed, .Gimel, .Shin, .MemFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod],
    [.Vav, .Lamed, .Yod, .Tav, .Resh],
    [.Alef, .Yod, .Bet, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Vav, .Tav, .Resh],
    [.Bet, .He],
    [.Pe, .Resh, .TsadiFinal],
    [.Gimel, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Lamed, .Alef],
    [.He, .Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 101 ∧ verseTotal .Hebrew v0_105 = 7294 := ⟨rfl, rfl⟩

/-- Nehemiah 6:2 (Pym 69, 3926). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.Vav, .Gimel, .Shin, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .He],
    [.Vav, .Nun, .Vav, .Ayin, .Dalet, .He],
    [.Yod, .Het, .Dalet, .Vav],
    [.Bet, .Kaf, .Pe, .Yod, .Resh, .Yod, .MemFinal],
    [.Bet, .Bet, .Qof, .Ayin, .Tav],
    [.Alef, .Vav, .Nun, .Vav],
    [.Vav, .He, .Mem, .He],
    [.Het, .Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Yod],
    [.Resh, .Ayin, .He]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 69 ∧ verseTotal .Hebrew v0_106 = 3926 := ⟨rfl, rfl⟩

/-- Nehemiah 6:3 (Pym 80, 5041). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Lamed, .Mem, .He],
    [.Tav, .Shin, .Bet, .Tav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Resh, .Pe, .He],
    [.Vav, .Yod, .Resh, .Dalet, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 80 ∧ verseTotal .Hebrew v0_107 = 5041 := ⟨rfl, rfl⟩

/-- Nehemiah 6:4 (Pym 41, 2166). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Yod, .Bet],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 41 ∧ verseTotal .Hebrew v0_108 = 2166 := ⟨rfl, rfl⟩

/-- Nehemiah 6:5 (Pym 49, 3605). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod],
    [.Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Pe, .Ayin, .MemFinal],
    [.Het, .Mem, .Yod, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Vav, .Alef, .Gimel, .Resh, .Tav],
    [.Pe, .Tav, .Vav, .Het, .He],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 49 ∧ verseTotal .Hebrew v0_109 = 3605 := ⟨rfl, rfl⟩

/-- Nehemiah 6:6 (Pym 84, 4327). -/
def v0_110 : VerseOf .Hebrew := [
    [.Kaf, .Tav, .Vav, .Bet],
    [.Bet, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Vav, .Gimel, .Shin, .Mem, .Vav],
    [.Alef, .Mem, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Het, .Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Resh, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Vav, .Nun, .He],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Alef, .Tav, .He],
    [.He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 84 ∧ verseTotal .Hebrew v0_110 = 4327 := ⟨rfl, rfl⟩

/-- Nehemiah 6:7 (Pym 81, 4252). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Ayin, .Mem, .Dalet, .Tav],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .He],
    [.Vav, .Nun, .Vav, .Ayin, .Tsadi, .He],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 81 ∧ verseTotal .Hebrew v0_111 = 4252 := ⟨rfl, rfl⟩

/-- Nehemiah 6:8 (Pym 54, 2821). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Nun, .He, .Yod, .He],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Alef, .Vav, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Bet, .KafFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Vav, .Dalet, .Alef, .MemFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 54 ∧ verseTotal .Hebrew v0_112 = 2821 := ⟨rfl, rfl⟩

/-- Nehemiah 6:9 (Pym 56, 3544). -/
def v0_113 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .MemFinal],
    [.Mem, .Yod, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Pe, .Vav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 56 ∧ verseTotal .Hebrew v0_113 = 3544 := ⟨rfl, rfl⟩

/-- Nehemiah 6:10 (Pym 110, 5366). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Alef, .Tav, .Yod],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Dalet, .Lamed, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .He, .Yod, .Tet, .Bet, .Alef, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Tsadi, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Vav, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Vav, .Nun, .Samekh, .Gimel, .Resh, .He],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .He, .Resh, .Gimel, .KafFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .He, .Resh, .Gimel, .KafFinal]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 110 ∧ verseTotal .Hebrew v0_114 = 5366 := ⟨rfl, rfl⟩

/-- Nehemiah 6:11 (Pym 49, 1782). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Yod, .Bet, .Resh, .Het],
    [.Vav, .Mem, .Yod],
    [.Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Vav, .Het, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Vav, .Alef]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 49 ∧ verseTotal .Hebrew v0_115 = 1782 := ⟨rfl, rfl⟩

/-- Nehemiah 6:12 (Pym 51, 1905). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Yod, .Resh, .He],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het, .Vav],
    [.Kaf, .Yod],
    [.He, .Nun, .Bet, .Vav, .Alef, .He],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Tet, .Vav, .Bet, .Yod, .He],
    [.Vav, .Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.Shin, .Kaf, .Resh, .Vav]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 51 ∧ verseTotal .Hebrew v0_116 = 1905 := ⟨rfl, rfl⟩

/-- Nehemiah 6:13 (Pym 55, 3311). -/
def v0_117 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Kaf, .Vav, .Resh],
    [.He, .Vav, .Alef],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Yod, .Resh, .Alef],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .Yod],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Shin, .MemFinal],
    [.Resh, .Ayin],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Het, .Resh, .Pe, .Vav, .Nun, .Yod]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 55 ∧ verseTotal .Hebrew v0_117 = 3311 := ⟨rfl, rfl⟩

/-- Nehemiah 6:14 (Pym 74, 3310). -/
def v0_118 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Tet, .Vav, .Bet, .Yod, .He],
    [.Vav, .Lamed, .Samekh, .Nun, .Bet, .Lamed, .Tet],
    [.Kaf, .Mem, .Ayin, .Shin, .Yod, .Vav],
    [.Alef, .Lamed, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Nun, .Vav, .Ayin, .Dalet, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef, .He],
    [.Vav, .Lamed, .Yod, .Tav, .Resh],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Mem, .Yod, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 74 ∧ verseTotal .Hebrew v0_118 = 3310 := ⟨rfl, rfl⟩

/-- Nehemiah 6:15 (Pym 40, 2808). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Lamed, .MemFinal],
    [.He, .Het, .Vav, .Mem, .He],
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Lamed, .Alef, .Lamed, .Vav, .Lamed],
    [.Lamed, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 40 ∧ verseTotal .Hebrew v0_119 = 2808 := ⟨rfl, rfl⟩

/-- Nehemiah 6:16 (Pym 90, 4853). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Nun, .Ayin, .Shin, .Tav, .He],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 90 ∧ verseTotal .Hebrew v0_120 = 4853 := ⟨rfl, rfl⟩

/-- Nehemiah 6:17 (Pym 62, 3057). -/
def v0_121 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Mem, .Resh, .Bet, .Yod, .MemFinal],
    [.Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Gimel, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.He, .Vav, .Lamed, .Kaf, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Tet, .Vav, .Bet, .Yod, .He],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Tet, .Vav, .Bet, .Yod, .He],
    [.Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 62 ∧ verseTotal .Hebrew v0_121 = 3057 := ⟨rfl, rfl⟩

/-- Nehemiah 6:18 (Pym 70, 3854). -/
def v0_122 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Bet, .Vav, .Ayin, .He],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Het, .Tav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Shin, .Kaf, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Resh, .Het],
    [.Vav, .Yod, .He, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Bet, .Tav],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Kaf, .Yod, .He]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 70 ∧ verseTotal .Hebrew v0_122 = 3854 := ⟨rfl, rfl⟩

/-- Nehemiah 6:19 (Pym 56, 2715). -/
def v0_123 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Tet, .Vav, .Bet, .Tav, .Yod, .Vav],
    [.He, .Yod, .Vav],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Vav],
    [.Mem, .Vav, .Tsadi, .Yod, .Alef, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Alef, .Gimel, .Resh, .Vav, .Tav],
    [.Shin, .Lamed, .Het],
    [.Tet, .Vav, .Bet, .Yod, .He],
    [.Lamed, .Yod, .Resh, .Alef, .Nun, .Yod]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 56 ∧ verseTotal .Hebrew v0_123 = 2715 := ⟨rfl, rfl⟩

/-- Nehemiah 7:1 (Pym 57, 3834). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Bet, .Nun, .Tav, .He],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Alef, .Ayin, .Mem, .Yod, .Dalet],
    [.He, .Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .Vav],
    [.He, .Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 57 ∧ verseTotal .Hebrew v0_124 = 3834 := ⟨rfl, rfl⟩

/-- Nehemiah 7:2 (Pym 66, 4399). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Het, .Yod],
    [.Vav, .Alef, .Tav],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Shin, .Resh],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Mem, .Tav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 66 ∧ verseTotal .Hebrew v0_125 = 4399 := ⟨rfl, rfl⟩

/-- Nehemiah 7:3 (Pym 101, 7791). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Tav, .Het, .Vav],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Dalet],
    [.Het, .MemFinal],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.He, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Yod, .Gimel, .Yod, .Pe, .Vav],
    [.He, .Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Het, .Zayin, .Vav],
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Mem, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Nun, .Gimel, .Dalet],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 101 ∧ verseTotal .Hebrew v0_126 = 7791 := ⟨rfl, rfl⟩

/-- Nehemiah 7:4 (Pym 44, 2319). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Resh, .Het, .Bet, .Tav],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Mem, .Ayin, .Tet],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav, .Yod, .MemFinal]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 44 ∧ verseTotal .Hebrew v0_127 = 2319 := ⟨rfl, rfl⟩

/-- Nehemiah 7:5 (Pym 83, 5403). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Alef, .Qof, .Bet, .Tsadi, .He],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .He, .Tav, .Yod, .Het, .Shin],
    [.Vav, .Alef, .Mem, .Tsadi, .Alef],
    [.Samekh, .Pe, .Resh],
    [.He, .Yod, .Het, .Shin],
    [.He, .Ayin, .Vav, .Lamed, .Yod, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Vav, .Alef, .Mem, .Tsadi, .Alef],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Vav]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 83 ∧ verseTotal .Hebrew v0_128 = 5403 := ⟨rfl, rfl⟩

/-- Nehemiah 7:6 (Pym 75, 3497). -/
def v0_129 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .He],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Shin, .Bet, .Yod],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Ayin, .Yod, .Resh, .Vav]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 75 ∧ verseTotal .Hebrew v0_129 = 3497 := ⟨rfl, rfl⟩

/-- Nehemiah 7:7 (Pym 77, 4763). -/
def v0_130 : VerseOf .Hebrew := [
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Nun, .Het, .Mem, .Yod, .He],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Resh, .Ayin, .Mem, .Yod, .He],
    [.Nun, .Het, .Mem, .Nun, .Yod],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Bet, .Lamed, .Shin, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh, .Tav],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Nun, .Het, .Vav, .MemFinal],
    [.Bet, .Ayin, .Nun, .He],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 77 ∧ verseTotal .Hebrew v0_130 = 4763 := ⟨rfl, rfl⟩

/-- Nehemiah 7:8 (Pym 26, 1753). -/
def v0_131 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .Shin],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 26 ∧ verseTotal .Hebrew v0_131 = 1753 := ⟨rfl, rfl⟩

/-- Nehemiah 7:9 (Pym 25, 2371). -/
def v0_132 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 25 ∧ verseTotal .Hebrew v0_132 = 2371 := ⟨rfl, rfl⟩

/-- Nehemiah 7:10 (Pym 22, 2122). -/
def v0_133 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Resh, .Het],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 22 ∧ verseTotal .Hebrew v0_133 = 2122 := ⟨rfl, rfl⟩

/-- Nehemiah 7:11 (Pym 44, 3076). -/
def v0_134 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Pe, .Het, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 44 ∧ verseTotal .Hebrew v0_134 = 3076 := ⟨rfl, rfl⟩

/-- Nehemiah 7:12 (Pym 26, 1496). -/
def v0_135 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 26 ∧ verseTotal .Hebrew v0_135 = 1496 := ⟨rfl, rfl⟩

/-- Nehemiah 7:13 (Pym 26, 2000). -/
def v0_136 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Zayin, .Tav, .Vav, .Alef],
    [.Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 26 ∧ verseTotal .Hebrew v0_136 = 2000 := ⟨rfl, rfl⟩

/-- Nehemiah 7:14 (Pym 18, 1574). -/
def v0_137 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Zayin, .Kaf, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 18 ∧ verseTotal .Hebrew v0_137 = 1574 := ⟨rfl, rfl⟩

/-- Nehemiah 7:15 (Pym 24, 1901). -/
def v0_138 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Vav, .Yod],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 24 ∧ verseTotal .Hebrew v0_138 = 1901 := ⟨rfl, rfl⟩

/-- Nehemiah 7:16 (Pym 22, 2144). -/
def v0_139 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Bet, .Yod],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 22 ∧ verseTotal .Hebrew v0_139 = 2144 := ⟨rfl, rfl⟩

/-- Nehemiah 7:17 (Pym 29, 2410). -/
def v0_140 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Gimel, .Dalet],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 29 ∧ verseTotal .Hebrew v0_140 = 2410 := ⟨rfl, rfl⟩

/-- Nehemiah 7:18 (Pym 24, 2347). -/
def v0_141 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Qof, .MemFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 24 ∧ verseTotal .Hebrew v0_141 = 2347 := ⟨rfl, rfl⟩

/-- Nehemiah 7:19 (Pym 21, 1277). -/
def v0_142 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 21 ∧ verseTotal .Hebrew v0_142 = 1277 := ⟨rfl, rfl⟩

/-- Nehemiah 7:20 (Pym 23, 2000). -/
def v0_143 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Dalet, .Yod, .NunFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 23 ∧ verseTotal .Hebrew v0_143 = 2000 := ⟨rfl, rfl⟩

/-- Nehemiah 7:21 (Pym 22, 1653). -/
def v0_144 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Tet, .Resh],
    [.Lamed, .Het, .Zayin, .Qof, .Yod, .He],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 22 ∧ verseTotal .Hebrew v0_144 = 1653 := ⟨rfl, rfl⟩

/-- Nehemiah 7:22 (Pym 23, 2508). -/
def v0_145 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Shin, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 23 ∧ verseTotal .Hebrew v0_145 = 2508 := ⟨rfl, rfl⟩

/-- Nehemiah 7:23 (Pym 24, 2145). -/
def v0_146 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Tsadi, .Yod],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 24 ∧ verseTotal .Hebrew v0_146 = 2145 := ⟨rfl, rfl⟩

/-- Nehemiah 7:24 (Pym 17, 1376). -/
def v0_147 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Resh, .Yod, .PeFinal],
    [.Mem, .Alef, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 17 ∧ verseTotal .Hebrew v0_147 = 1376 := ⟨rfl, rfl⟩

/-- Nehemiah 7:25 (Pym 18, 1372). -/
def v0_148 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 18 ∧ verseTotal .Hebrew v0_148 = 1372 := ⟨rfl, rfl⟩

/-- Nehemiah 7:26 (Pym 28, 1888). -/
def v0_149 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Nun, .Tet, .Pe, .He],
    [.Mem, .Alef, .He],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 28 ∧ verseTotal .Hebrew v0_149 = 1888 := ⟨rfl, rfl⟩

/-- Nehemiah 7:27 (Pym 22, 2354). -/
def v0_150 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Mem, .Alef, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 22 ∧ verseTotal .Hebrew v0_150 = 2354 := ⟨rfl, rfl⟩

/-- Nehemiah 7:28 (Pym 23, 2025). -/
def v0_151 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Zayin, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 23 ∧ verseTotal .Hebrew v0_151 = 2025 := ⟨rfl, rfl⟩

/-- Nehemiah 7:29 (Pym 42, 4114). -/
def v0_152 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Pe, .Yod, .Resh, .He],
    [.Vav, .Bet, .Alef, .Resh, .Vav, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 42 ∧ verseTotal .Hebrew v0_152 = 4114 := ⟨rfl, rfl⟩

/-- Nehemiah 7:30 (Pym 27, 2378). -/
def v0_153 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Resh, .Mem, .He],
    [.Vav, .Gimel, .Bet, .Ayin],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Dalet]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 27 ∧ verseTotal .Hebrew v0_153 = 2378 := ⟨rfl, rfl⟩

/-- Nehemiah 7:31 (Pym 22, 1599). -/
def v0_154 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Kaf, .Mem, .Samekh],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 22 ∧ verseTotal .Hebrew v0_154 = 1599 := ⟨rfl, rfl⟩

/-- Nehemiah 7:32 (Pym 26, 2202). -/
def v0_155 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .He, .Ayin, .Yod],
    [.Mem, .Alef, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 26 ∧ verseTotal .Hebrew v0_155 = 2202 := ⟨rfl, rfl⟩

/-- Nehemiah 7:33 (Pym 20, 1432). -/
def v0_156 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Nun, .Bet, .Vav],
    [.Alef, .Het, .Resh],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 20 ∧ verseTotal .Hebrew v0_156 = 1432 := ⟨rfl, rfl⟩

/-- Nehemiah 7:34 (Pym 29, 1705). -/
def v0_157 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 29 ∧ verseTotal .Hebrew v0_157 = 1705 := ⟨rfl, rfl⟩

/-- Nehemiah 7:35 (Pym 19, 2013). -/
def v0_158 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Resh, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 19 ∧ verseTotal .Hebrew v0_158 = 2013 := ⟨rfl, rfl⟩

/-- Nehemiah 7:36 (Pym 25, 2045). -/
def v0_159 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Resh, .Het, .Vav],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 25 ∧ verseTotal .Hebrew v0_159 = 2045 := ⟨rfl, rfl⟩

/-- Nehemiah 7:37 (Pym 31, 1655). -/
def v0_160 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Dalet],
    [.Het, .Dalet, .Yod, .Dalet],
    [.Vav, .Alef, .Vav, .Nun, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Dalet]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 31 ∧ verseTotal .Hebrew v0_160 = 1655 := ⟨rfl, rfl⟩

/-- Nehemiah 7:38 (Pym 29, 3272). -/
def v0_161 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Samekh, .Nun, .Alef, .He],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 29 ∧ verseTotal .Hebrew v0_161 = 3272 := ⟨rfl, rfl⟩

/-- Nehemiah 7:39 (Pym 39, 3399). -/
def v0_162 : VerseOf .Hebrew := [
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Yod, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 39 ∧ verseTotal .Hebrew v0_162 = 3399 := ⟨rfl, rfl⟩

/-- Nehemiah 7:40 (Pym 19, 1218). -/
def v0_163 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 19 ∧ verseTotal .Hebrew v0_163 = 1218 := ⟨rfl, rfl⟩

/-- Nehemiah 7:41 (Pym 27, 1964). -/
def v0_164 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 27 ∧ verseTotal .Hebrew v0_164 = 1964 := ⟨rfl, rfl⟩

/-- Nehemiah 7:42 (Pym 16, 1368). -/
def v0_165 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Resh, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 16 ∧ verseTotal .Hebrew v0_165 = 1368 := ⟨rfl, rfl⟩

/-- Nehemiah 7:43 (Pym 40, 1608). -/
def v0_166 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Lamed, .Qof, .Dalet, .Mem, .Yod, .Alef, .Lamed],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .He, .Vav, .Dalet, .Vav, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 40 ∧ verseTotal .Hebrew v0_166 = 1608 := ⟨rfl, rfl⟩

/-- Nehemiah 7:44 (Pym 27, 1768). -/
def v0_167 : VerseOf .Hebrew := [
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 27 ∧ verseTotal .Hebrew v0_167 = 1768 := ⟨rfl, rfl⟩

/-- Nehemiah 7:45 (Pym 60, 3366). -/
def v0_168 : VerseOf .Hebrew := [
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Tet, .Resh],
    [.Bet, .Nun, .Yod],
    [.Tet, .Lamed, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Qof, .Vav, .Bet],
    [.Bet, .Nun, .Yod],
    [.Het, .Tet, .Yod, .Tet, .Alef],
    [.Bet, .Nun, .Yod],
    [.Shin, .Bet, .Yod],
    [.Mem, .Alef, .He],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 60 ∧ verseTotal .Hebrew v0_168 = 3366 := ⟨rfl, rfl⟩

/-- Nehemiah 7:46 (Pym 28, 1726). -/
def v0_169 : VerseOf .Hebrew := [
    [.He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Het, .Alef],
    [.Bet, .Nun, .Yod],
    [.Het, .Shin, .Pe, .Alef],
    [.Bet, .Nun, .Yod],
    [.Tet, .Bet, .Ayin, .Vav, .Tav]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 28 ∧ verseTotal .Hebrew v0_169 = 1726 := ⟨rfl, rfl⟩

/-- Nehemiah 7:47 (Pym 21, 837). -/
def v0_170 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Qof, .Yod, .Resh, .Samekh],
    [.Bet, .Nun, .Yod],
    [.Samekh, .Yod, .Ayin, .Alef],
    [.Bet, .Nun, .Yod],
    [.Pe, .Dalet, .Vav, .NunFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 21 ∧ verseTotal .Hebrew v0_170 = 837 := ⟨rfl, rfl⟩

/-- Nehemiah 7:48 (Pym 21, 671). -/
def v0_171 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Bet, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Het, .Gimel, .Bet, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .Yod]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 21 ∧ verseTotal .Hebrew v0_171 = 671 := ⟨rfl, rfl⟩

/-- Nehemiah 7:49 (Pym 18, 542). -/
def v0_172 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Nun, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Het, .Resh]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 18 ∧ verseTotal .Hebrew v0_172 = 542 := ⟨rfl, rfl⟩

/-- Nehemiah 7:50 (Pym 22, 913). -/
def v0_173 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Nun, .Qof, .Vav, .Dalet, .Alef]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 22 ∧ verseTotal .Hebrew v0_173 = 913 := ⟨rfl, rfl⟩

/-- Nehemiah 7:51 (Pym 18, 462). -/
def v0_174 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Gimel, .Zayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Alef],
    [.Bet, .Nun, .Yod],
    [.Pe, .Samekh, .Het]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 18 ∧ verseTotal .Hebrew v0_174 = 462 := ⟨rfl, rfl⟩

/-- Nehemiah 7:52 (Pym 25, 1020). -/
def v0_175 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Samekh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Mem, .Ayin, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Nun, .Pe, .Vav, .Shin, .Samekh, .Yod, .MemFinal]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 25 ∧ verseTotal .Hebrew v0_175 = 1020 := ⟨rfl, rfl⟩

/-- Nehemiah 7:53 (Pym 24, 1013). -/
def v0_176 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Qof, .Bet, .Vav, .Qof],
    [.Bet, .Nun, .Yod],
    [.Het, .Qof, .Vav, .Pe, .Alef],
    [.Bet, .Nun, .Yod],
    [.Het, .Resh, .Het, .Vav, .Resh]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 24 ∧ verseTotal .Hebrew v0_176 = 1013 := ⟨rfl, rfl⟩

/-- Nehemiah 7:54 (Pym 23, 1290). -/
def v0_177 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Tsadi, .Lamed, .Yod, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Het, .Yod, .Dalet, .Alef],
    [.Bet, .Nun, .Yod],
    [.Het, .Resh, .Shin, .Alef]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 23 ∧ verseTotal .Hebrew v0_177 = 1290 := ⟨rfl, rfl⟩

/-- Nehemiah 7:55 (Pym 22, 1333). -/
def v0_178 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Resh, .Qof, .Vav, .Samekh],
    [.Bet, .Nun, .Yod],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Bet, .Nun, .Yod],
    [.Tav, .Mem, .Het]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 22 ∧ verseTotal .Hebrew v0_178 = 1333 := ⟨rfl, rfl⟩

/-- Nehemiah 7:56 (Pym 15, 390). -/
def v0_179 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Tsadi, .Yod, .Het],
    [.Bet, .Nun, .Yod],
    [.Het, .Tet, .Yod, .Pe, .Alef]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 15 ∧ verseTotal .Hebrew v0_179 = 390 := ⟨rfl, rfl⟩

/-- Nehemiah 7:57 (Pym 34, 1835). -/
def v0_180 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.Samekh, .Vav, .Tet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Samekh, .Vav, .Pe, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .Yod, .Dalet, .Alef]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 34 ∧ verseTotal .Hebrew v0_180 = 1835 := ⟨rfl, rfl⟩

/-- Nehemiah 7:58 (Pym 21, 694). -/
def v0_181 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Lamed, .Alef],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Resh, .Qof, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet, .Lamed]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 21 ∧ verseTotal .Hebrew v0_181 = 694 := ⟨rfl, rfl⟩

/-- Nehemiah 7:59 (Pym 35, 1663). -/
def v0_182 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Het, .Tet, .Yod, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Pe, .Kaf, .Resh, .Tav],
    [.He, .Tsadi, .Bet, .Yod, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Mem, .Vav, .NunFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 35 ∧ verseTotal .Hebrew v0_182 = 1663 := ⟨rfl, rfl⟩

/-- Nehemiah 7:60 (Pym 38, 3447). -/
def v0_183 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 38 ∧ verseTotal .Hebrew v0_183 = 3447 := ⟨rfl, rfl⟩

/-- Nehemiah 7:61 (Pym 69, 4232). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Ayin, .Vav, .Lamed, .Yod, .MemFinal],
    [.Mem, .Tav, .Lamed],
    [.Mem, .Lamed, .Het],
    [.Tav, .Lamed],
    [.Het, .Resh, .Shin, .Alef],
    [.Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Zayin, .Resh, .Ayin, .MemFinal],
    [.Alef, .MemFinal],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .MemFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 69 ∧ verseTotal .Hebrew v0_184 = 4232 := ⟨rfl, rfl⟩

/-- Nehemiah 7:62 (Pym 41, 2210). -/
def v0_185 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Dalet, .Lamed, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Tet, .Vav, .Bet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Nun, .Qof, .Vav, .Dalet, .Alef],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 41 ∧ verseTotal .Hebrew v0_185 = 2210 := ⟨rfl, rfl⟩

/-- Nehemiah 7:63 (Pym 66, 3498). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Bet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Qof, .Vav, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Shin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .MemFinal]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 66 ∧ verseTotal .Hebrew v0_186 = 3498 := ⟨rfl, rfl⟩

/-- Nehemiah 7:64 (Pym 39, 2168). -/
def v0_187 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Qof, .Shin, .Vav],
    [.Kaf, .Tav, .Bet, .MemFinal],
    [.He, .Mem, .Tav, .Yod, .Het, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Vav, .Yod, .Gimel, .Alef, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.He, .Kaf, .He, .Nun, .He]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 39 ∧ verseTotal .Hebrew v0_187 = 2168 := ⟨rfl, rfl⟩

/-- Nehemiah 7:65 (Pym 55, 4197). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Tav, .Resh, .Shin, .Tav, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Mem, .Dalet],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Alef, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 55 ∧ verseTotal .Hebrew v0_188 = 4197 := ⟨rfl, rfl⟩

/-- Nehemiah 7:66 (Pym 35, 2599). -/
def v0_189 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 35 ∧ verseTotal .Hebrew v0_189 = 2599 := ⟨rfl, rfl⟩

/-- Nehemiah 7:67 (Pym 81, 7025). -/
def v0_190 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Mem, .He, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Vav, .Lamed, .He, .MemFinal],
    [.Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Resh, .Resh, .Vav, .Tav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 81 ∧ verseTotal .Hebrew v0_190 = 7025 := ⟨rfl, rfl⟩

/-- Nehemiah 7:68 (Pym 49, 4786). -/
def v0_191 : VerseOf .Hebrew := [
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Shin, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 49 ∧ verseTotal .Hebrew v0_191 = 4786 := ⟨rfl, rfl⟩

/-- Nehemiah 7:69 (Pym 85, 8448). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Qof, .Tsadi, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Tav, .Resh, .Shin, .Tav, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Vav, .Tsadi, .Resh],
    [.Zayin, .He, .Bet],
    [.Dalet, .Resh, .Kaf, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Kaf, .Tav, .Nun, .Vav, .Tav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 85 ∧ verseTotal .Hebrew v0_192 = 8448 := ⟨rfl, rfl⟩

/-- Nehemiah 7:70 (Pym 63, 4571). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Vav, .Tsadi, .Resh],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Zayin, .He, .Bet],
    [.Dalet, .Resh, .Kaf, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 63 ∧ verseTotal .Hebrew v0_193 = 4571 := ⟨rfl, rfl⟩

/-- Nehemiah 7:71 (Pym 66, 5843). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Dalet, .Resh, .Kaf, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod],
    [.Resh, .Bet, .Vav, .Alef],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Kaf, .Tav, .Nun, .Tav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 66 ∧ verseTotal .Hebrew v0_194 = 5843 := ⟨rfl, rfl⟩

/-- Nehemiah 7:72 (Pym 90, 5434). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 90 ∧ verseTotal .Hebrew v0_195 = 5434 := ⟨rfl, rfl⟩

/-- Nehemiah 8:1 (Pym 88, 6886). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Lamed],
    [.He, .Resh, .Het, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Ayin, .Zayin, .Resh, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 88 ∧ verseTotal .Hebrew v0_196 = 6886 := ⟨rfl, rfl⟩

/-- Nehemiah 8:2 (Pym 66, 3859). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Qof, .He, .Lamed],
    [.Mem, .Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .He],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 66 ∧ verseTotal .Hebrew v0_197 = 3859 := ⟨rfl, rfl⟩

/-- Nehemiah 8:3 (Pym 90, 5300). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Resh, .Het, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Vav, .Resh],
    [.Ayin, .Dalet],
    [.Mem, .Het, .Tsadi, .Yod, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Nun, .Gimel, .Dalet],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Bet, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 90 ∧ verseTotal .Hebrew v0_198 = 5300 := ⟨rfl, rfl⟩

/-- Nehemiah 8:4 (Pym 122, 7307). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Tsadi, .Lamed, .Vav],
    [.Mem, .Tav, .Tav, .Yod, .He],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Vav, .Ayin, .Nun, .Yod, .He],
    [.Vav, .Alef, .Vav, .Resh, .Yod, .He],
    [.Vav, .Het, .Lamed, .Qof, .Yod, .He],
    [.Vav, .Mem, .Ayin, .Shin, .Yod, .He],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Shin, .Mem, .Alef, .Lamed, .Vav],
    [.Pe, .Dalet, .Yod, .He],
    [.Vav, .Mem, .Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .He],
    [.Vav, .Het, .Shin, .MemFinal],
    [.Vav, .Het, .Shin, .Bet, .Dalet, .Nun, .He],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Mem, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 122 ∧ verseTotal .Hebrew v0_199 = 7307 := ⟨rfl, rfl⟩

/-- Nehemiah 8:5 (Pym 51, 2622). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .He],
    [.Vav, .Kaf, .Pe, .Tav, .Het, .Vav],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 51 ∧ verseTotal .Hebrew v0_200 = 2622 := ⟨rfl, rfl⟩

/-- Nehemiah 8:6 (Pym 75, 3121). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal],
    [.Alef, .Mem, .NunFinal],
    [.Bet, .Mem, .Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Dalet, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 75 ∧ verseTotal .Hebrew v0_201 = 3121 := ⟨rfl, rfl⟩

/-- Nehemiah 8:7 (Pym 92, 4924). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Bet, .Nun, .Yod],
    [.Vav, .Shin, .Resh, .Bet, .Yod, .He],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Ayin, .Qof, .Vav, .Bet],
    [.Shin, .Bet, .Tav, .Yod],
    [.He, .Vav, .Dalet, .Yod, .He],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.Qof, .Lamed, .Yod, .Tet, .Alef],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Het, .Nun, .NunFinal],
    [.Pe, .Lamed, .Alef, .Yod, .He],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Tav, .Vav, .Resh, .He],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Dalet, .MemFinal]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 92 ∧ verseTotal .Hebrew v0_202 = 4924 := ⟨rfl, rfl⟩

/-- Nehemiah 8:8 (Pym 43, 3513). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Pe, .Resh, .Shin],
    [.Vav, .Shin, .Vav, .MemFinal],
    [.Shin, .Kaf, .Lamed],
    [.Vav, .Yod, .Bet, .Yod, .Nun, .Vav],
    [.Bet, .Mem, .Qof, .Resh, .Alef]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 43 ∧ verseTotal .Hebrew v0_203 = 3513 := ⟨rfl, rfl⟩

/-- Nehemiah 8:9 (Pym 120, 7312). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Het, .Mem, .Yod, .He],
    [.He, .Vav, .Alef],
    [.He, .Tav, .Resh, .Shin, .Tav, .Alef],
    [.Vav, .Ayin, .Zayin, .Resh, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Mem, .Bet, .Yod, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Alef, .Bet, .Lamed, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Bet, .Kaf, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Vav, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Shin, .Mem, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 120 ∧ verseTotal .Hebrew v0_204 = 7312 := ⟨rfl, rfl⟩

/-- Nehemiah 8:10 (Pym 93, 5290). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Vav],
    [.Mem, .Mem, .Tav, .Qof, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het, .Vav],
    [.Mem, .Nun, .Vav, .Tav],
    [.Lamed, .Alef, .Yod, .NunFinal],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Vav, .Shin],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Tsadi, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Het, .Dalet, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Alef],
    [.Mem, .Ayin, .Zayin, .Kaf, .MemFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 93 ∧ verseTotal .Hebrew v0_205 = 5290 := ⟨rfl, rfl⟩

/-- Nehemiah 8:11 (Pym 41, 2132). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Het, .Shin, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Samekh, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Tsadi, .Bet, .Vav]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 41 ∧ verseTotal .Hebrew v0_206 = 2132 := ⟨rfl, rfl⟩

/-- Nehemiah 8:12 (Pym 69, 4581). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .Lamed, .Shin, .Lamed, .Het],
    [.Mem, .Nun, .Vav, .Tav],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Shin, .Mem, .Het, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Nun, .Vav],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Vav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 69 ∧ verseTotal .Hebrew v0_207 = 4581 := ⟨rfl, rfl⟩

/-- Nehemiah 8:13 (Pym 69, 3891). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Lamed, .He, .Shin, .Kaf, .Yod, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 69 ∧ verseTotal .Hebrew v0_208 = 3891 := ⟨rfl, rfl⟩

/-- Nehemiah 8:14 (Pym 64, 4817). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Samekh, .Kaf, .Vav, .Tav],
    [.Bet, .Het, .Gimel],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 64 ∧ verseTotal .Hebrew v0_209 = 4817 := ⟨rfl, rfl⟩

/-- Nehemiah 8:15 (Pym 104, 7622). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Yod, .Resh, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tsadi, .Alef, .Vav],
    [.He, .He, .Resh],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Zayin, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Ayin, .TsadiFinal],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.He, .Dalet, .Samekh],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Ayin, .TsadiFinal],
    [.Ayin, .Bet, .Tav],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Samekh, .Kaf, .Tav],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 104 ∧ verseTotal .Hebrew v0_210 = 7622 := ⟨rfl, rfl⟩

/-- Nehemiah 8:16 (Pym 86, 5629). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Gimel, .Gimel, .Vav],
    [.Vav, .Bet, .Het, .Tsadi, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Het, .Vav, .Bet],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Het, .Vav, .Bet],
    [.Shin, .Ayin, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 86 ∧ verseTotal .Hebrew v0_211 = 5629 := ⟨rfl, rfl⟩

/-- Nehemiah 8:17 (Pym 92, 5417). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.He, .Shin, .Bet, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Bet, .Yod],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Samekh, .Kaf, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Mem, .Yod, .Mem, .Yod],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Tav, .He, .Yod],
    [.Shin, .Mem, .Het, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 92 ∧ verseTotal .Hebrew v0_212 = 5417 := ⟨rfl, rfl⟩

/-- Nehemiah 8:18 (Pym 85, 5951). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Het, .Gimel],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Ayin, .Tsadi, .Resh, .Tav],
    [.Kaf, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 85 ∧ verseTotal .Hebrew v0_213 = 5951 := ⟨rfl, rfl⟩

/-- Nehemiah 9:1 (Pym 56, 2934). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Zayin, .He],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Bet, .Shin, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Mem, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 56 ∧ verseTotal .Hebrew v0_214 = 2934 := ⟨rfl, rfl⟩

/-- Nehemiah 9:2 (Pym 56, 3435). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Dalet, .Lamed, .Vav],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Yod, .Tav, .Vav, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Vav, .Nun, .Vav, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 56 ∧ verseTotal .Hebrew v0_215 = 3435 := ⟨rfl, rfl⟩

/-- Nehemiah 9:3 (Pym 76, 5098). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Dalet, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Resh, .Bet, .Ayin, .Yod, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Resh, .Bet, .Ayin, .Yod, .Tav],
    [.Mem, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Tav, .Het, .Vav, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 76 ∧ verseTotal .Hebrew v0_216 = 5098 := ⟨rfl, rfl⟩

/-- Nehemiah 9:4 (Pym 75, 2797). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed, .He],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .Dalet, .Mem, .Yod, .Alef, .Lamed],
    [.Shin, .Bet, .Nun, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Resh, .Bet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Kaf, .Nun, .Nun, .Yod],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 75 ∧ verseTotal .Hebrew v0_217 = 2797 := ⟨rfl, rfl⟩

/-- Nehemiah 9:5 (Pym 117, 5955). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Qof, .Dalet, .Mem, .Yod, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Het, .Shin, .Bet, .Nun, .Yod, .He],
    [.Shin, .Resh, .Bet, .Yod, .He],
    [.He, .Vav, .Dalet, .Yod, .He],
    [.Shin, .Bet, .Nun, .Yod, .He],
    [.Pe, .Tav, .Het, .Yod, .He],
    [.Qof, .Vav, .Mem, .Vav],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Vav],
    [.Shin, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet, .KafFinal],
    [.Vav, .Mem, .Resh, .Vav, .Mem, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Resh, .Kaf, .He],
    [.Vav, .Tav, .He, .Lamed, .He]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 117 ∧ verseTotal .Hebrew v0_218 = 5955 := ⟨rfl, rfl⟩

/-- Nehemiah 9:6 (Pym 101, 7402). -/
def v0_219 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Shin, .Mem, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .He, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Mem, .Het, .Yod, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Shin, .Tav, .Het, .Vav, .Yod, .MemFinal]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 101 ∧ verseTotal .Hebrew v0_219 = 7402 := ⟨rfl, rfl⟩

/-- Nehemiah 9:7 (Pym 56, 4366). -/
def v0_220 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav],
    [.Bet, .Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Vav],
    [.Mem, .Alef, .Vav, .Resh],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Tav],
    [.Shin, .Mem, .Vav],
    [.Alef, .Bet, .Resh, .He, .MemFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 56 ∧ verseTotal .Hebrew v0_220 = 4366 := ⟨rfl, rfl⟩

/-- Nehemiah 9:8 (Pym 104, 8980). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .Alef, .Tav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Kaf, .Resh, .Vav, .Tav],
    [.Ayin, .Mem, .Vav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Het, .Tav, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Vav, .He, .Gimel, .Resh, .Gimel, .Shin, .Yod],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Tav, .He]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 104 ∧ verseTotal .Hebrew v0_221 = 8980 := ⟨rfl, rfl⟩

/-- Nehemiah 9:9 (Pym 40, 4119). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Ayin, .Qof, .Tav, .MemFinal],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 40 ∧ verseTotal .Hebrew v0_222 = 4119 := ⟨rfl, rfl⟩

/-- Nehemiah 9:10 (Pym 71, 5200). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Alef, .Tav, .Tav],
    [.Vav, .Mem, .Pe, .Tav, .Yod, .MemFinal],
    [.Bet, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.He, .Zayin, .Yod, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Tav, .Ayin, .Shin],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Kaf, .He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 71 ∧ verseTotal .Hebrew v0_223 = 5200 := ⟨rfl, rfl⟩

/-- Nehemiah 9:11 (Pym 66, 4351). -/
def v0_224 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .MemFinal],
    [.Bet, .Qof, .Ayin, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal],
    [.Bet, .Yod, .Bet, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Resh, .Dalet, .Pe, .Yod, .He, .MemFinal],
    [.He, .Shin, .Lamed, .Kaf, .Tav],
    [.Bet, .Mem, .Tsadi, .Vav, .Lamed, .Tav],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Bet, .NunFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Yod, .MemFinal]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 66 ∧ verseTotal .Hebrew v0_224 = 4351 := ⟨rfl, rfl⟩

/-- Nehemiah 9:12 (Pym 54, 2936). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Mem, .Vav, .Dalet],
    [.Ayin, .Nun, .NunFinal],
    [.He, .Nun, .Het, .Yod, .Tav, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Bet, .Ayin, .Mem, .Vav, .Dalet],
    [.Alef, .Shin],
    [.Lamed, .Yod, .Lamed, .He],
    [.Lamed, .He, .Alef, .Yod, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .He]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 54 ∧ verseTotal .Hebrew v0_225 = 2936 := ⟨rfl, rfl⟩

/-- Nehemiah 9:13 (Pym 67, 6048). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Yod, .Resh, .Dalet, .Tav],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .He, .MemFinal],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Resh, .Vav, .Tav],
    [.Alef, .Mem, .Tav],
    [.Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 67 ∧ verseTotal .Hebrew v0_226 = 6048 := ⟨rfl, rfl⟩

/-- Nehemiah 9:14 (Pym 51, 4460). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tav],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.He, .Vav, .Dalet, .Ayin, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Vav, .Vav, .Tav],
    [.Vav, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Resh, .He],
    [.Tsadi, .Vav, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 51 ∧ verseTotal .Hebrew v0_227 = 4460 := ⟨rfl, rfl⟩

/-- Nehemiah 9:15 (Pym 82, 7840). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Resh, .Ayin, .Bet, .MemFinal],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Mem, .Samekh, .Lamed, .Ayin],
    [.He, .Vav, .Tsadi, .Alef, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Tsadi, .Mem, .Alef, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 82 ∧ verseTotal .Hebrew v0_228 = 7840 := ⟨rfl, rfl⟩

/-- Nehemiah 9:16 (Pym 41, 2821). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .He, .MemFinal],
    [.Vav, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.He, .Zayin, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Pe, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 41 ∧ verseTotal .Hebrew v0_229 = 2821 := ⟨rfl, rfl⟩

/-- Nehemiah 9:17 (Pym 114, 8748). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .Nun, .Vav],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Nun, .Pe, .Lamed, .Alef, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Mem, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Pe, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Resh, .Alef, .Shin],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Bet, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Lamed, .Vav, .He],
    [.Samekh, .Lamed, .Yod, .Het, .Vav, .Tav],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Het, .Vav, .MemFinal],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Vav, .Het, .Samekh, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 114 ∧ verseTotal .Hebrew v0_230 = 8748 := ⟨rfl, rfl⟩

/-- Nehemiah 9:18 (Pym 58, 3559). -/
def v0_231 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Gimel, .Lamed],
    [.Mem, .Samekh, .Kaf, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Zayin, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .KafFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Nun, .Alef, .Tsadi, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 58 ∧ verseTotal .Hebrew v0_231 = 3559 := ⟨rfl, rfl⟩

/-- Nehemiah 9:19 (Pym 102, 6232). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .Resh, .Het, .Mem, .Yod, .KafFinal],
    [.He, .Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav, .Dalet],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .MemFinal],
    [.Lamed, .He, .Nun, .Het, .Tav, .MemFinal],
    [.Bet, .He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav, .Dalet],
    [.He, .Alef, .Shin],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .He, .Alef, .Yod, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .He]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 102 ∧ verseTotal .Hebrew v0_232 = 6232 := ⟨rfl, rfl⟩

/-- Nehemiah 9:20 (Pym 51, 3661). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het, .KafFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Nun, .Tav, .Tav],
    [.Lamed, .He, .Shin, .Kaf, .Yod, .Lamed, .MemFinal],
    [.Vav, .Mem, .Nun, .KafFinal],
    [.Lamed, .Alef],
    [.Mem, .Nun, .Ayin, .Tav],
    [.Mem, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Tsadi, .Mem, .Alef, .MemFinal]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 51 ∧ verseTotal .Hebrew v0_233 = 3661 := ⟨rfl, rfl⟩

/-- Nehemiah 9:21 (Pym 52, 3194). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Kaf, .Lamed, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Het, .Samekh, .Resh, .Vav],
    [.Shin, .Lamed, .Mem, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Lamed, .Vav],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Tsadi, .Qof, .Vav]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 52 ∧ verseTotal .Hebrew v0_234 = 3194 := ⟨rfl, rfl⟩

/-- Nehemiah 9:22 (Pym 75, 6109). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .Ayin, .Mem, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Het, .Lamed, .Qof, .MemFinal],
    [.Lamed, .Pe, .Alef, .He],
    [.Vav, .Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 75 ∧ verseTotal .Hebrew v0_235 = 6109 := ⟨rfl, rfl⟩

/-- Nehemiah 9:23 (Pym 55, 4582). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .Tav],
    [.Kaf, .Kaf, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Bet, .Yod, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Resh, .Shin, .Tav]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 55 ∧ verseTotal .Hebrew v0_236 = 4582 := ⟨rfl, rfl⟩

/-- Nehemiah 9:24 (Pym 93, 7012). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Kaf, .Nun, .Ayin],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .He, .MemFinal],
    [.Kaf, .Resh, .Tsadi, .Vav, .Nun, .MemFinal]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 93 ∧ verseTotal .Hebrew v0_237 = 7012 := ⟨rfl, rfl⟩

/-- Nehemiah 9:25 (Pym 111, 6275). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Dalet, .Mem, .He],
    [.Shin, .Mem, .Nun, .He],
    [.Vav, .Yod, .Yod, .Resh, .Shin, .Vav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Bet, .Resh, .Vav, .Tav],
    [.Het, .Tsadi, .Vav, .Bet, .Yod, .MemFinal],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .TsadiFinal],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Tav, .Ayin, .Dalet, .Nun, .Vav],
    [.Bet, .Tet, .Vav, .Bet, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 111 ∧ verseTotal .Hebrew v0_238 = 6275 := ⟨rfl, rfl⟩

/-- Nehemiah 9:26 (Pym 81, 5799). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Resh, .Vav],
    [.Vav, .Yod, .Mem, .Resh, .Dalet, .Vav],
    [.Bet, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Gimel, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .KafFinal],
    [.He, .Resh, .Gimel, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Yod, .Dalet, .Vav],
    [.Bet, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Nun, .Alef, .Tsadi, .Vav, .Tav],
    [.Gimel, .Dalet, .Vav, .Lamed, .Tav]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 81 ∧ verseTotal .Hebrew v0_239 = 5799 := ⟨rfl, rfl⟩

/-- Nehemiah 9:27 (Pym 92, 7650). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tav],
    [.Tsadi, .Resh, .Tav, .MemFinal],
    [.Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Vav, .Kaf, .Resh, .Het, .Mem, .Yod, .KafFinal],
    [.He, .Resh, .Bet, .Yod, .MemFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .Vav, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Tsadi, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 92 ∧ verseTotal .Hebrew v0_240 = 7650 := ⟨rfl, rfl⟩

/-- Nehemiah 9:28 (Pym 94, 6840). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Nun, .Vav, .Het],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Ayin],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Tav, .Ayin, .Zayin, .Bet, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Bet, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Mem, .Shin, .Mem, .Yod, .MemFinal],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Vav, .Tav, .Tsadi, .Yod, .Lamed, .MemFinal],
    [.Kaf, .Resh, .Het, .Mem, .Yod, .KafFinal],
    [.Resh, .Bet, .Vav, .Tav],
    [.Ayin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 94 ∧ verseTotal .Hebrew v0_241 = 6840 := ⟨rfl, rfl⟩

/-- Nehemiah 9:29 (Pym 103, 7746). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Dalet],
    [.Bet, .He, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Vav, .He, .Mem, .He],
    [.He, .Zayin, .Yod, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Bet, .Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Het, .Tet, .Alef, .Vav],
    [.Bet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Het, .Yod, .He],
    [.Bet, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Kaf, .Tav, .PeFinal],
    [.Samekh, .Vav, .Resh, .Resh, .Tav],
    [.Vav, .Ayin, .Resh, .Pe, .MemFinal],
    [.He, .Qof, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 103 ∧ verseTotal .Hebrew v0_242 = 7746 := ⟨rfl, rfl⟩

/-- Nehemiah 9:30 (Pym 63, 4640). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Shin, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Tav, .Ayin, .Dalet],
    [.Bet, .MemFinal],
    [.Bet, .Resh, .Vav, .Het, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Vav, .Tav, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Tav]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 63 ∧ verseTotal .Hebrew v0_243 = 4640 := ⟨rfl, rfl⟩

/-- Nehemiah 9:31 (Pym 46, 2846). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Het, .Mem, .Yod, .KafFinal],
    [.He, .Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Het, .Vav, .MemFinal],
    [.Alef, .Tav, .He]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 46 ∧ verseTotal .Hebrew v0_244 = 2846 := ⟨rfl, rfl⟩

/-- Nehemiah 9:32 (Pym 137, 7421). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Alef, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Gimel, .Bet, .Vav, .Resh],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef],
    [.Shin, .Vav, .Mem, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .He, .Het, .Samekh, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Mem, .Ayin, .Tet],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Lamed, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef, .Tav, .Nun, .Vav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .Shin, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Kaf, .He, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Nun, .Bet, .Yod, .Alef, .Nun, .Vav],
    [.Vav, .Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Mem, .Yod, .Mem, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 137 ∧ verseTotal .Hebrew v0_245 = 7421 := ⟨rfl, rfl⟩

/-- Nehemiah 9:33 (Pym 41, 2943). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.He, .Resh, .Shin, .Ayin, .Nun, .Vav]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 41 ∧ verseTotal .Hebrew v0_246 = 2943 := ⟨rfl, rfl⟩

/-- Nehemiah 9:34 (Pym 73, 5818). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .Nun, .Vav],
    [.Shin, .Resh, .Yod, .Nun, .Vav],
    [.Kaf, .He, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Yod, .Dalet, .Tav],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 73 ∧ verseTotal .Hebrew v0_247 = 5818 := ⟨rfl, rfl⟩

/-- Nehemiah 9:35 (Pym 82, 5826). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .He, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .MemFinal],
    [.Vav, .Bet, .Tet, .Vav, .Bet, .KafFinal],
    [.He, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Resh, .Het, .Bet, .He],
    [.Vav, .He, .Shin, .Mem, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Dalet, .Vav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Vav],
    [.Mem, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 82 ∧ verseTotal .Hebrew v0_248 = 5826 := ⟨rfl, rfl⟩

/-- Nehemiah 9:36 (Pym 70, 4141). -/
def v0_249 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Tet, .Vav, .Bet, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 70 ∧ verseTotal .Hebrew v0_249 = 4141 := ⟨rfl, rfl⟩

/-- Nehemiah 9:37 (Pym 82, 5645). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Vav, .Alef, .Tav, .He],
    [.Mem, .Resh, .Bet, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Het, .Tet, .Alef, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Vav, .Yod, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .Tav, .Nun, .Vav],
    [.Kaf, .Resh, .Tsadi, .Vav, .Nun, .MemFinal],
    [.Vav, .Bet, .Tsadi, .Resh, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 82 ∧ verseTotal .Hebrew v0_250 = 5645 := ⟨rfl, rfl⟩

/-- Nehemiah 10:1 (Pym 51, 3199). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Kaf, .Resh, .Tav, .Yod, .MemFinal],
    [.Alef, .Mem, .Nun, .He],
    [.Vav, .Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Het, .Tav, .Vav, .MemFinal],
    [.Shin, .Resh, .Yod, .Nun, .Vav],
    [.Lamed, .Vav, .Yod, .Nun, .Vav],
    [.Kaf, .He, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 51 ∧ verseTotal .Hebrew v0_251 = 3199 := ⟨rfl, rfl⟩

/-- Nehemiah 10:2 (Pym 34, 2374). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Het, .Tav, .Vav, .Mem, .Yod, .MemFinal],
    [.Nun, .Het, .Mem, .Yod, .He],
    [.He, .Tav, .Resh, .Shin, .Tav, .Alef],
    [.Bet, .NunFinal],
    [.Het, .Kaf, .Lamed, .Yod, .He],
    [.Vav, .Tsadi, .Dalet, .Qof, .Yod, .He]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 34 ∧ verseTotal .Hebrew v0_252 = 2374 := ⟨rfl, rfl⟩

/-- Nehemiah 10:3 (Pym 14, 1072). -/
def v0_253 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod, .He],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Yod, .Resh, .Mem, .Yod, .He]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 14 ∧ verseTotal .Hebrew v0_253 = 1072 := ⟨rfl, rfl⟩

/-- Nehemiah 10:4 (Pym 15, 955). -/
def v0_254 : VerseOf .Hebrew := [
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .He]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 15 ∧ verseTotal .Hebrew v0_254 = 955 := ⟨rfl, rfl⟩

/-- Nehemiah 10:5 (Pym 13, 786). -/
def v0_255 : VerseOf .Hebrew := [
    [.Het, .Tet, .Vav, .Shin],
    [.Shin, .Bet, .Nun, .Yod, .He],
    [.Mem, .Lamed, .Vav, .KafFinal]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 13 ∧ verseTotal .Hebrew v0_255 = 786 := ⟨rfl, rfl⟩

/-- Nehemiah 10:6 (Pym 13, 1025). -/
def v0_256 : VerseOf .Hebrew := [
    [.Het, .Resh, .MemFinal],
    [.Mem, .Resh, .Mem, .Vav, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .He]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 13 ∧ verseTotal .Hebrew v0_256 = 1025 := ⟨rfl, rfl⟩

/-- Nehemiah 10:7 (Pym 14, 832). -/
def v0_257 : VerseOf .Hebrew := [
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Gimel, .Nun, .Tav, .Vav, .NunFinal],
    [.Bet, .Resh, .Vav, .KafFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 14 ∧ verseTotal .Hebrew v0_257 = 832 := ⟨rfl, rfl⟩

/-- Nehemiah 10:8 (Pym 12, 568). -/
def v0_258 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Mem, .Yod, .Mem, .NunFinal]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 12 ∧ verseTotal .Hebrew v0_258 = 568 := ⟨rfl, rfl⟩

/-- Nehemiah 10:9 (Pym 23, 768). -/
def v0_259 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Zayin, .Yod, .He],
    [.Bet, .Lamed, .Gimel, .Yod],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Alef, .Lamed, .He],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 23 ∧ verseTotal .Hebrew v0_259 = 768 := ⟨rfl, rfl⟩

/-- Nehemiah 10:10 (Pym 36, 1035). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Alef, .Zayin, .Nun, .Yod, .He],
    [.Bet, .Nun, .Vav, .Yod],
    [.Mem, .Bet, .Nun, .Yod],
    [.Het, .Nun, .Dalet, .Dalet],
    [.Qof, .Dalet, .Mem, .Yod, .Alef, .Lamed]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 36 ∧ verseTotal .Hebrew v0_260 = 1035 := ⟨rfl, rfl⟩

/-- Nehemiah 10:11 (Pym 29, 851). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Shin, .Bet, .Nun, .Yod, .He],
    [.He, .Vav, .Dalet, .Yod, .He],
    [.Qof, .Lamed, .Yod, .Tet, .Alef],
    [.Pe, .Lamed, .Alef, .Yod, .He],
    [.Het, .Nun, .NunFinal]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 29 ∧ verseTotal .Hebrew v0_261 = 851 := ⟨rfl, rfl⟩

/-- Nehemiah 10:12 (Pym 13, 612). -/
def v0_262 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Kaf, .Alef],
    [.Resh, .Het, .Vav, .Bet],
    [.Het, .Shin, .Bet, .Yod, .He]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 13 ∧ verseTotal .Hebrew v0_262 = 612 := ⟨rfl, rfl⟩

/-- Nehemiah 10:13 (Pym 14, 1117). -/
def v0_263 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Shin, .Resh, .Bet, .Yod, .He],
    [.Shin, .Bet, .Nun, .Yod, .He]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 14 ∧ verseTotal .Hebrew v0_263 = 1117 := ⟨rfl, rfl⟩

/-- Nehemiah 10:14 (Pym 13, 210). -/
def v0_264 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 13 ∧ verseTotal .Hebrew v0_264 = 210 := ⟨rfl, rfl⟩

/-- Nehemiah 10:15 (Pym 29, 2439). -/
def v0_265 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Pe, .Resh, .Ayin, .Shin],
    [.Pe, .Het, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Zayin, .Tav, .Vav, .Alef],
    [.Bet, .Nun, .Yod]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 29 ∧ verseTotal .Hebrew v0_265 = 2439 := ⟨rfl, rfl⟩

/-- Nehemiah 10:16 (Pym 10, 160). -/
def v0_266 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Gimel, .Dalet],
    [.Bet, .Bet, .Yod]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 10 ∧ verseTotal .Hebrew v0_266 = 160 := ⟨rfl, rfl⟩

/-- Nehemiah 10:17 (Pym 13, 225). -/
def v0_267 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Ayin, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 13 ∧ verseTotal .Hebrew v0_267 = 225 := ⟨rfl, rfl⟩

/-- Nehemiah 10:18 (Pym 12, 623). -/
def v0_268 : VerseOf .Hebrew := [
    [.Alef, .Tet, .Resh],
    [.Het, .Zayin, .Qof, .Yod, .He],
    [.Ayin, .Zayin, .Vav, .Resh]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 12 ∧ verseTotal .Hebrew v0_268 = 623 := ⟨rfl, rfl⟩

/-- Nehemiah 10:19 (Pym 11, 480). -/
def v0_269 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Yod, .He],
    [.Het, .Shin, .MemFinal],
    [.Bet, .Tsadi, .Yod]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 11 ∧ verseTotal .Hebrew v0_269 = 480 := ⟨rfl, rfl⟩

/-- Nehemiah 10:20 (Pym 13, 1292). -/
def v0_270 : VerseOf .Hebrew := [
    [.Het, .Resh, .Yod, .PeFinal],
    [.Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Nun, .Vav, .Bet, .Yod]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 13 ∧ verseTotal .Hebrew v0_270 = 1292 := ⟨rfl, rfl⟩

/-- Nehemiah 10:21 (Pym 14, 1138). -/
def v0_271 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Pe, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Het, .Zayin, .Yod, .Resh]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 14 ∧ verseTotal .Hebrew v0_271 = 1138 := ⟨rfl, rfl⟩

/-- Nehemiah 10:22 (Pym 15, 680). -/
def v0_272 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Yod, .Zayin, .Bet, .Alef, .Lamed],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Yod, .Dalet, .Vav, .Ayin]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 15 ∧ verseTotal .Hebrew v0_272 = 680 := ⟨rfl, rfl⟩

/-- Nehemiah 10:23 (Pym 12, 377). -/
def v0_273 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Tet, .Yod, .He],
    [.Het, .Nun, .NunFinal],
    [.Ayin, .Nun, .Yod, .He]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 12 ∧ verseTotal .Hebrew v0_273 = 377 := ⟨rfl, rfl⟩

/-- Nehemiah 10:24 (Pym 13, 820). -/
def v0_274 : VerseOf .Hebrew := [
    [.He, .Vav, .Shin, .Ayin],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Het, .Shin, .Vav, .Bet]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 13 ∧ verseTotal .Hebrew v0_274 = 820 := ⟨rfl, rfl⟩

/-- Nehemiah 10:25 (Pym 13, 876). -/
def v0_275 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Het, .Shin],
    [.Pe, .Lamed, .Het, .Alef],
    [.Shin, .Vav, .Bet, .Qof]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 13 ∧ verseTotal .Hebrew v0_275 = 876 := ⟨rfl, rfl⟩

/-- Nehemiah 10:26 (Pym 14, 1044). -/
def v0_276 : VerseOf .Hebrew := [
    [.Resh, .Het, .Vav, .MemFinal],
    [.Het, .Shin, .Bet, .Nun, .He],
    [.Mem, .Ayin, .Shin, .Yod, .He]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 14 ∧ verseTotal .Hebrew v0_276 = 1044 := ⟨rfl, rfl⟩

/-- Nehemiah 10:27 (Pym 11, 308). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He],
    [.Het, .Nun, .NunFinal],
    [.Ayin, .Nun, .NunFinal]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 11 ∧ verseTotal .Hebrew v0_277 = 308 := ⟨rfl, rfl⟩

/-- Nehemiah 10:28 (Pym 11, 471). -/
def v0_278 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Vav, .KafFinal],
    [.Het, .Resh, .MemFinal],
    [.Bet, .Ayin, .Nun, .He]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 11 ∧ verseTotal .Hebrew v0_278 = 471 := ⟨rfl, rfl⟩

/-- Nehemiah 10:29 (Pym 96, 6238). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh],
    [.He, .Ayin, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Bet, .Dalet, .Lamed],
    [.Mem, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Mem, .Bet, .Yod, .NunFinal]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 96 ∧ verseTotal .Hebrew v0_279 = 6238 := ⟨rfl, rfl⟩

/-- Nehemiah 10:30 (Pym 116, 7359). -/
def v0_280 : VerseOf .Hebrew := [
    [.Mem, .Het, .Zayin, .Yod, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Alef, .Dalet, .Yod, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Alef, .Lamed, .He],
    [.Vav, .Bet, .Shin, .Bet, .Vav, .Ayin, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Mem, .Vav, .Resh],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Vav, .Het, .Qof, .Yod, .Vav]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 116 ∧ verseTotal .Hebrew v0_280 = 7359 := ⟨rfl, rfl⟩

/-- Nehemiah 10:31 (Pym 43, 3253). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Qof, .Het],
    [.Lamed, .Bet, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 43 ∧ verseTotal .Hebrew v0_281 = 3253 := ⟨rfl, rfl⟩

/-- Nehemiah 10:32 (Pym 87, 6889). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Het, .Vav, .Tav],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Bet, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Lamed, .Mem, .Kaf, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Qof, .Het],
    [.Mem, .He, .MemFinal],
    [.Bet, .Shin, .Bet, .Tav],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Nun, .Tet, .Shin],
    [.Alef, .Tav],
    [.He, .Shin, .Nun, .He],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Vav, .Mem, .Shin, .Alef],
    [.Kaf, .Lamed],
    [.Yod, .Dalet]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 87 ∧ verseTotal .Hebrew v0_282 = 6889 := ⟨rfl, rfl⟩

/-- Nehemiah 10:33 (Pym 51, 4731). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Dalet, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Lamed, .Tav, .Tav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Shin, .Lamed, .Shin, .Yod, .Tav],
    [.He, .Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Nun, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 51 ∧ verseTotal .Hebrew v0_283 = 4731 := ⟨rfl, rfl⟩

/-- Nehemiah 10:34 (Pym 92, 7469). -/
def v0_284 : VerseOf .Hebrew := [
    [.Lamed, .Lamed, .Het, .MemFinal],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Vav, .Mem, .Nun, .Het, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Lamed, .Ayin, .Vav, .Lamed, .Tav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.He, .Shin, .Bet, .Tav, .Vav, .Tav],
    [.He, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Tet, .Alef, .Vav, .Tav],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 92 ∧ verseTotal .Hebrew v0_284 = 7469 := ⟨rfl, rfl⟩

/-- Nehemiah 10:35 (Pym 112, 6436). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.He, .Pe, .Lamed, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Tav, .Yod, .MemFinal],
    [.Mem, .Zayin, .Mem, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Lamed, .Bet, .Ayin, .Resh],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .He]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 112 ∧ verseTotal .Hebrew v0_285 = 6436 := ⟨rfl, rfl⟩

/-- Nehemiah 10:36 (Pym 49, 3168). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .Nun, .Vav],
    [.Vav, .Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Pe, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 49 ∧ verseTotal .Hebrew v0_286 = 3168 := ⟨rfl, rfl⟩

/-- Nehemiah 10:37 (Pym 90, 6217). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Kaf, .Resh, .Vav, .Tav],
    [.Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .He, .Mem, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Bet, .Qof, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Tsadi, .Alef, .Nun, .Yod, .Nun, .Vav],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 90 ∧ verseTotal .Hebrew v0_287 = 6217 := ⟨rfl, rfl⟩

/-- Nehemiah 10:38 (Pym 112, 9398). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Ayin, .Resh, .Yod, .Samekh, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Tav, .Resh, .Vav, .Mem, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Pe, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .Yod, .Tsadi, .He, .Resh],
    [.Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Ayin, .Shin, .Resh],
    [.Alef, .Dalet, .Mem, .Tav, .Nun, .Vav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Mem, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav, .Nun, .Vav]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 112 ∧ verseTotal .Hebrew v0_288 = 9398 := ⟨rfl, rfl⟩

/-- Nehemiah 10:39 (Pym 78, 5197). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Ayin, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Ayin, .Shin, .Resh],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Resh],
    [.He, .Mem, .Ayin, .Shin, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Alef, .Vav, .Tsadi, .Resh]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 78 ∧ verseTotal .Hebrew v0_289 = 5197 := ⟨rfl, rfl⟩

/-- Nehemiah 10:40 (Pym 113, 8824). -/
def v0_290 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Yod, .Bet, .Yod, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Yod],
    [.He, .Lamed, .Vav, .Yod],
    [.Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Dalet, .Gimel, .NunFinal],
    [.He, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .He, .Yod, .Tsadi, .He, .Resh],
    [.Vav, .Shin, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 113 ∧ verseTotal .Hebrew v0_290 = 8824 := ⟨rfl, rfl⟩

/-- Nehemiah 11:1 (Pym 83, 7198). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .Alef, .Resh],
    [.He, .Ayin, .MemFinal],
    [.He, .Pe, .Yod, .Lamed, .Vav],
    [.Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Shin, .Resh, .He],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Tav, .Shin, .Ayin],
    [.He, .Yod, .Dalet, .Vav, .Tav],
    [.Bet, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 83 ∧ verseTotal .Hebrew v0_291 = 7198 := ⟨rfl, rfl⟩

/-- Nehemiah 11:2 (Pym 37, 2716). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Mem, .Tav, .Nun, .Dalet, .Bet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 37 ∧ verseTotal .Hebrew v0_292 = 2716 := ⟨rfl, rfl⟩

/-- Nehemiah 11:3 (Pym 94, 5640). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Shin, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Het, .Zayin, .Tav, .Vav],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 94 ∧ verseTotal .Hebrew v0_293 = 5640 := ⟨rfl, rfl⟩

/-- Nehemiah 11:4 (Pym 86, 3783). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Tav, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .He, .Lamed, .Lamed, .Alef, .Lamed],
    [.Mem, .Bet, .Nun, .Yod],
    [.Pe, .Resh, .TsadiFinal]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 86 ∧ verseTotal .Hebrew v0_294 = 3783 := ⟨rfl, rfl⟩

/-- Nehemiah 11:5 (Pym 53, 2087). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Shin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Kaf, .Lamed],
    [.Het, .Zayin, .He],
    [.Bet, .NunFinal],
    [.Het, .Zayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Yod, .Resh, .Yod, .Bet],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.He, .Shin, .Lamed, .Nun, .Yod]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 53 ∧ verseTotal .Hebrew v0_295 = 2087 := ⟨rfl, rfl⟩

/-- Nehemiah 11:6 (Pym 45, 3617). -/
def v0_296 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .TsadiFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 45 ∧ verseTotal .Hebrew v0_296 = 3617 := ⟨rfl, rfl⟩

/-- Nehemiah 11:7 (Pym 62, 2733). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Samekh, .Lamed, .Alef],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Pe, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Qof, .Vav, .Lamed, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Yod, .Tav, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Ayin, .Yod, .He]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 62 ∧ verseTotal .Hebrew v0_297 = 2733 := ⟨rfl, rfl⟩

/-- Nehemiah 11:8 (Pym 29, 2584). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Gimel, .Bet, .Yod],
    [.Samekh, .Lamed, .Yod],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 29 ∧ verseTotal .Hebrew v0_298 = 2584 := ⟨rfl, rfl⟩

/-- Nehemiah 11:9 (Pym 44, 1686). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod],
    [.Pe, .Qof, .Yod, .Dalet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .NunFinal],
    [.He, .Samekh, .Nun, .Vav, .Alef, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Shin, .Nun, .He]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 44 ∧ verseTotal .Hebrew v0_299 = 1686 := ⟨rfl, rfl⟩

/-- Nehemiah 11:10 (Pym 25, 699). -/
def v0_300 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Yod, .Resh, .Yod, .Bet],
    [.Yod, .Kaf, .Yod, .NunFinal]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 25 ∧ verseTotal .Hebrew v0_300 = 699 := ⟨rfl, rfl⟩

/-- Nehemiah 11:11 (Pym 50, 2790). -/
def v0_301 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Bet, .NunFinal],
    [.Mem, .Resh, .Yod, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet],
    [.Nun, .Gimel, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 50 ∧ verseTotal .Hebrew v0_301 = 2790 := ⟨rfl, rfl⟩

/-- Nehemiah 11:12 (Pym 82, 4763). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Bet, .NunFinal],
    [.Pe, .Lamed, .Lamed, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tsadi, .Yod],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .He]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 82 ∧ verseTotal .Hebrew v0_302 = 4763 := ⟨rfl, rfl⟩

/-- Nehemiah 11:13 (Pym 63, 4326). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef, .Bet, .Vav, .Tav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .Shin, .Samekh, .Yod],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Zayin, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Resh]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 63 ∧ verseTotal .Hebrew v0_303 = 4326 := ⟨rfl, rfl⟩

/-- Nehemiah 11:14 (Pym 52, 1965). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Mem, .Alef, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Vav, .Pe, .Qof, .Yod, .Dalet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Zayin, .Bet, .Dalet, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 52 ∧ verseTotal .Hebrew v0_304 = 1965 := ⟨rfl, rfl⟩

/-- Nehemiah 11:15 (Pym 40, 1956). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Shin, .Vav, .Bet],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Bet, .Vav, .Nun, .Yod]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 40 ∧ verseTotal .Hebrew v0_305 = 1956 := ⟨rfl, rfl⟩

/-- Nehemiah 11:16 (Pym 45, 2297). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Vav, .Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Het, .Yod, .Tsadi, .Nun, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 45 ∧ verseTotal .Hebrew v0_306 = 2297 := ⟨rfl, rfl⟩

/-- Nehemiah 11:17 (Pym 81, 4313). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .He],
    [.Bet, .NunFinal],
    [.Zayin, .Bet, .Dalet, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .PeFinal],
    [.Resh, .Alef, .Shin],
    [.He, .Tav, .Het, .Lamed, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Tav, .Pe, .Lamed, .He],
    [.Vav, .Bet, .Qof, .Bet, .Qof, .Yod, .He],
    [.Mem, .Shin, .Nun, .He],
    [.Mem, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet, .Alef],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Gimel, .Lamed, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .Dalet, .Yod, .Tav, .Vav, .NunFinal]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 81 ∧ verseTotal .Hebrew v0_307 = 4313 := ⟨rfl, rfl⟩

/-- Nehemiah 11:18 (Pym 31, 2047). -/
def v0_308 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Qof, .Dalet, .Shin],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 31 ∧ verseTotal .Hebrew v0_308 = 2047 := ⟨rfl, rfl⟩

/-- Nehemiah 11:19 (Pym 48, 3111). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Qof, .Vav, .Bet],
    [.Tet, .Lamed, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 48 ∧ verseTotal .Hebrew v0_309 = 3111 := ⟨rfl, rfl⟩

/-- Nehemiah 11:20 (Pym 40, 2438). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Yod, .Shin],
    [.Bet, .Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 40 ∧ verseTotal .Hebrew v0_310 = 2438 := ⟨rfl, rfl⟩

/-- Nehemiah 11:21 (Pym 36, 2285). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Pe, .Lamed],
    [.Vav, .Tsadi, .Yod, .Het, .Alef],
    [.Vav, .Gimel, .Shin, .Pe, .Alef],
    [.Ayin, .Lamed],
    [.He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 36 ∧ verseTotal .Hebrew v0_311 = 2285 := ⟨rfl, rfl⟩

/-- Nehemiah 11:22 (Pym 77, 4256). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Yod, .Dalet],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Zayin, .Yod],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .Alef],
    [.Mem, .Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 77 ∧ verseTotal .Hebrew v0_312 = 4256 := ⟨rfl, rfl⟩

/-- Nehemiah 11:23 (Pym 40, 2139). -/
def v0_313 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Mem, .Nun, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 40 ∧ verseTotal .Hebrew v0_313 = 2139 := ⟨rfl, rfl⟩

/-- Nehemiah 11:24 (Pym 45, 1915). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Tav, .Het, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Yod, .Zayin, .Bet, .Alef, .Lamed],
    [.Mem, .Bet, .Nun, .Yod],
    [.Zayin, .Resh, .Het],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Ayin, .MemFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 45 ∧ verseTotal .Hebrew v0_314 = 1915 := ⟨rfl, rfl⟩

/-- Nehemiah 11:25 (Pym 69, 4156). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Dalet, .Tav, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Qof, .Resh, .Yod, .Tav],
    [.He, .Alef, .Resh, .Bet, .Ayin],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Bet, .Dalet, .Yod, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Bet, .Yod, .Qof, .Bet, .Tsadi, .Alef, .Lamed],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 69 ∧ verseTotal .Hebrew v0_315 = 4156 := ⟨rfl, rfl⟩

/-- Nehemiah 11:26 (Pym 21, 1026). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Bet, .Mem, .Vav, .Lamed, .Dalet, .He],
    [.Vav, .Bet, .Bet, .Yod, .Tav],
    [.Pe, .Lamed, .Tet]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 21 ∧ verseTotal .Hebrew v0_316 = 1026 := ⟨rfl, rfl⟩

/-- Nehemiah 11:27 (Pym 23, 1768). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Tsadi, .Resh],
    [.Shin, .Vav, .Ayin, .Lamed],
    [.Vav, .Bet, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 23 ∧ verseTotal .Hebrew v0_317 = 1768 := ⟨rfl, rfl⟩

/-- Nehemiah 11:28 (Pym 19, 829). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tsadi, .Qof, .Lamed, .Gimel],
    [.Vav, .Bet, .Mem, .Kaf, .Nun, .He],
    [.Vav, .Bet, .Bet, .Nun, .Tav, .Yod, .He]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 19 ∧ verseTotal .Hebrew v0_318 = 829 := ⟨rfl, rfl⟩

/-- Nehemiah 11:29 (Pym 22, 1471). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Yod, .NunFinal],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Bet, .Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Yod, .Resh, .Mem, .Vav, .Tav]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 22 ∧ verseTotal .Hebrew v0_319 = 1471 := ⟨rfl, rfl⟩

/-- Nehemiah 11:30 (Pym 54, 3186). -/
def v0_320 : VerseOf .Hebrew := [
    [.Zayin, .Nun, .Het],
    [.Ayin, .Dalet, .Lamed, .MemFinal],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Vav, .Shin, .Dalet, .Tav, .Yod, .He],
    [.Ayin, .Zayin, .Qof, .He],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Mem, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Dalet],
    [.Gimel, .Yod, .Alef],
    [.He, .Nun, .MemFinal]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 54 ∧ verseTotal .Hebrew v0_320 = 3186 := ⟨rfl, rfl⟩

/-- Nehemiah 11:31 (Pym 33, 1748). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .Gimel, .Bet, .Ayin],
    [.Mem, .Kaf, .Mem, .Shin],
    [.Vav, .Ayin, .Yod, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 33 ∧ verseTotal .Hebrew v0_321 = 1748 := ⟨rfl, rfl⟩

/-- Nehemiah 11:32 (Pym 12, 1163). -/
def v0_322 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Nun, .Bet],
    [.Ayin, .Nun, .Nun, .Yod, .He]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 12 ∧ verseTotal .Hebrew v0_322 = 1163 := ⟨rfl, rfl⟩

/-- Nehemiah 11:33 (Pym 11, 1002). -/
def v0_323 : VerseOf .Hebrew := [
    [.Het, .Tsadi, .Vav, .Resh],
    [.Resh, .Mem, .He],
    [.Gimel, .Tav, .Yod, .MemFinal]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 11 ∧ verseTotal .Hebrew v0_323 = 1002 := ⟨rfl, rfl⟩

/-- Nehemiah 11:34 (Pym 13, 329). -/
def v0_324 : VerseOf .Hebrew := [
    [.Het, .Dalet, .Yod, .Dalet],
    [.Tsadi, .Bet, .Ayin, .Yod, .MemFinal],
    [.Nun, .Bet, .Lamed, .Tet]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 13 ∧ verseTotal .Hebrew v0_324 = 329 := ⟨rfl, rfl⟩

/-- Nehemiah 11:35 (Pym 15, 679). -/
def v0_325 : VerseOf .Hebrew := [
    [.Lamed, .Dalet],
    [.Vav, .Alef, .Vav, .Nun, .Vav],
    [.Gimel, .Yod],
    [.He, .Het, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 15 ∧ verseTotal .Hebrew v0_325 = 679 := ⟨rfl, rfl⟩

/-- Nehemiah 11:36 (Pym 26, 993). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 26 ∧ verseTotal .Hebrew v0_326 = 993 := ⟨rfl, rfl⟩

/-- Nehemiah 12:1 (Pym 56, 3501). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Ayin, .MemFinal],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Vav, .Ayin],
    [.Shin, .Resh, .Yod, .He],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.Ayin, .Zayin, .Resh, .Alef]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 56 ∧ verseTotal .Hebrew v0_327 = 3501 := ⟨rfl, rfl⟩

/-- Nehemiah 12:2 (Pym 13, 675). -/
def v0_328 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Mem, .Lamed, .Vav, .KafFinal],
    [.Het, .Tet, .Vav, .Shin]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 13 ∧ verseTotal .Hebrew v0_328 = 675 := ⟨rfl, rfl⟩

/-- Nehemiah 12:3 (Pym 12, 1313). -/
def v0_329 : VerseOf .Hebrew := [
    [.Shin, .Kaf, .Nun, .Yod, .He],
    [.Resh, .Het, .MemFinal],
    [.Mem, .Resh, .Mem, .Tav]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 12 ∧ verseTotal .Hebrew v0_329 = 1313 := ⟨rfl, rfl⟩

/-- Nehemiah 12:4 (Pym 13, 568). -/
def v0_330 : VerseOf .Hebrew := [
    [.Ayin, .Dalet, .Vav, .Alef],
    [.Gimel, .Nun, .Tav, .Vav, .Yod],
    [.Alef, .Bet, .Yod, .He]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 13 ∧ verseTotal .Hebrew v0_330 = 568 := ⟨rfl, rfl⟩

/-- Nehemiah 12:5 (Pym 14, 319). -/
def v0_331 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Mem, .Ayin, .Dalet, .Yod, .He],
    [.Bet, .Lamed, .Gimel, .He]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 14 ∧ verseTotal .Hebrew v0_331 = 319 := ⟨rfl, rfl⟩

/-- Nehemiah 12:6 (Pym 17, 768). -/
def v0_332 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Yod, .Vav, .Yod, .Resh, .Yod, .Bet],
    [.Yod, .Dalet, .Ayin, .Yod, .He]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 17 ∧ verseTotal .Hebrew v0_332 = 768 := ⟨rfl, rfl⟩

/-- Nehemiah 12:7 (Pym 44, 1759). -/
def v0_333 : VerseOf .Hebrew := [
    [.Samekh, .Lamed, .Vav],
    [.Ayin, .Mem, .Vav, .Qof],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.Yod, .Dalet, .Ayin, .Yod, .He],
    [.Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Shin, .Vav, .Ayin]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 44 ∧ verseTotal .Hebrew v0_333 = 1759 := ⟨rfl, rfl⟩

/-- Nehemiah 12:8 (Pym 50, 2356). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Bet, .Nun, .Vav, .Yod],
    [.Qof, .Dalet, .Mem, .Yod, .Alef, .Lamed],
    [.Shin, .Resh, .Bet, .Yod, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Ayin, .Lamed],
    [.He, .Yod, .Dalet, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Het, .Yod, .Vav]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 50 ∧ verseTotal .Hebrew v0_334 = 2356 := ⟨rfl, rfl⟩

/-- Nehemiah 12:9 (Pym 28, 1564). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Bet, .Qof, .Yod, .He],
    [.Vav, .Ayin, .Nun, .Vav],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Nun, .Gimel, .Dalet, .MemFinal],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Vav, .Tav]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 28 ∧ verseTotal .Hebrew v0_335 = 1564 := ⟨rfl, rfl⟩

/-- Nehemiah 12:10 (Pym 52, 2875). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Vav, .Ayin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Yod, .Vav, .Yod, .Dalet, .Ayin]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 52 ∧ verseTotal .Hebrew v0_336 = 2875 := ⟨rfl, rfl⟩

/-- Nehemiah 12:11 (Pym 35, 2146). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav, .Ayin]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 35 ∧ verseTotal .Hebrew v0_337 = 2146 := ⟨rfl, rfl⟩

/-- Nehemiah 12:12 (Pym 48, 2533). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Yod, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Shin, .Resh, .Yod, .He],
    [.Mem, .Resh, .Yod, .He],
    [.Lamed, .Yod, .Resh, .Mem, .Yod, .He],
    [.Het, .Nun, .Nun, .Yod, .He]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 48 ∧ verseTotal .Hebrew v0_338 = 2533 := ⟨rfl, rfl⟩

/-- Nehemiah 12:13 (Pym 21, 1133). -/
def v0_339 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Zayin, .Resh, .Alef],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh, .Yod, .He],
    [.Yod, .He, .Vav, .Het, .Nun, .NunFinal]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 21 ∧ verseTotal .Hebrew v0_339 = 1133 := ⟨rfl, rfl⟩

/-- Nehemiah 12:14 (Pym 21, 1205). -/
def v0_340 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Lamed, .Vav, .Kaf, .Yod],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Shin, .Bet, .Nun, .Yod, .He],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 21 ∧ verseTotal .Hebrew v0_340 = 1205 := ⟨rfl, rfl⟩

/-- Nehemiah 12:15 (Pym 18, 1237). -/
def v0_341 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Resh, .MemFinal],
    [.Ayin, .Dalet, .Nun, .Alef],
    [.Lamed, .Mem, .Resh, .Yod, .Vav, .Tav],
    [.Het, .Lamed, .Qof, .Yod]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 18 ∧ verseTotal .Hebrew v0_341 = 1237 := ⟨rfl, rfl⟩

/-- Nehemiah 12:16 (Pym 20, 1306). -/
def v0_342 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Dalet, .Yod, .Alef],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Lamed, .Gimel, .Nun, .Tav, .Vav, .NunFinal],
    [.Mem, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 20 ∧ verseTotal .Hebrew v0_342 = 1306 := ⟨rfl, rfl⟩

/-- Nehemiah 12:17 (Pym 27, 809). -/
def v0_343 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Bet, .Yod, .He],
    [.Zayin, .Kaf, .Resh, .Yod],
    [.Lamed, .Mem, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet, .Yod, .He],
    [.Pe, .Lamed, .Tet, .Yod]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 27 ∧ verseTotal .Hebrew v0_343 = 809 := ⟨rfl, rfl⟩

/-- Nehemiah 12:18 (Pym 21, 1462). -/
def v0_344 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Lamed, .Gimel, .He],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Lamed, .Shin, .Mem, .Ayin, .Yod, .He],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 21 ∧ verseTotal .Hebrew v0_344 = 1462 := ⟨rfl, rfl⟩

/-- Nehemiah 12:19 (Pym 21, 990). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Yod, .Vav, .Yod, .Resh, .Yod, .Bet],
    [.Mem, .Tav, .Nun, .Yod],
    [.Lamed, .Yod, .Dalet, .Ayin, .Yod, .He],
    [.Ayin, .Zayin, .Yod]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 21 ∧ verseTotal .Hebrew v0_345 = 990 := ⟨rfl, rfl⟩

/-- Nehemiah 12:20 (Pym 15, 788). -/
def v0_346 : VerseOf .Hebrew := [
    [.Lamed, .Samekh, .Lamed, .Yod],
    [.Qof, .Lamed, .Yod],
    [.Lamed, .Ayin, .Mem, .Vav, .Qof],
    [.Ayin, .Bet, .Resh]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 15 ∧ verseTotal .Hebrew v0_346 = 788 := ⟨rfl, rfl⟩

/-- Nehemiah 12:21 (Pym 22, 1168). -/
def v0_347 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Lamed, .Qof, .Yod, .He],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Lamed, .Yod, .Dalet, .Ayin, .Yod, .He],
    [.Nun, .Tav, .Nun, .Alef, .Lamed]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 22 ∧ verseTotal .Hebrew v0_347 = 1168 := ⟨rfl, rfl⟩

/-- Nehemiah 12:22 (Pym 69, 3837). -/
def v0_348 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Yod, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Vav, .Yod, .Dalet, .Vav, .Ayin],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.He, .Pe, .Resh, .Samekh, .Yod]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 69 ∧ verseTotal .Hebrew v0_348 = 3837 := ⟨rfl, rfl⟩

/-- Nehemiah 12:23 (Pym 54, 2941). -/
def v0_349 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .Mem, .Yod],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 54 ∧ verseTotal .Hebrew v0_349 = 2941 := ⟨rfl, rfl⟩

/-- Nehemiah 12:24 (Pym 84, 5486). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Shin, .Resh, .Bet, .Yod, .He],
    [.Vav, .Yod, .Shin, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Qof, .Dalet, .Mem, .Yod, .Alef, .Lamed],
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Nun, .Gimel, .Dalet, .MemFinal],
    [.Lamed, .He, .Lamed, .Lamed],
    [.Lamed, .He, .Vav, .Dalet, .Vav, .Tav],
    [.Bet, .Mem, .Tsadi, .Vav, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Mem, .Shin, .Mem, .Resh]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 84 ∧ verseTotal .Hebrew v0_350 = 5486 := ⟨rfl, rfl⟩

/-- Nehemiah 12:25 (Pym 56, 4118). -/
def v0_351 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Vav, .Bet, .Qof, .Bet, .Qof, .Yod, .He],
    [.Ayin, .Bet, .Dalet, .Yod, .He],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Tet, .Lamed, .Mem, .Vav, .NunFinal],
    [.Ayin, .Qof, .Vav, .Bet],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Resh],
    [.Bet, .Alef, .Samekh, .Pe, .Yod],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 56 ∧ verseTotal .Hebrew v0_351 = 4118 := ⟨rfl, rfl⟩

/-- Nehemiah 12:26 (Pym 54, 1968). -/
def v0_352 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Tsadi, .Dalet, .Qof],
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Nun, .Het, .Mem, .Yod, .He],
    [.He, .Pe, .Het, .He],
    [.Vav, .Ayin, .Zayin, .Resh, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Samekh, .Vav, .Pe, .Resh]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 54 ∧ verseTotal .Hebrew v0_352 = 1968 := ⟨rfl, rfl⟩

/-- Nehemiah 12:27 (Pym 92, 7856). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Nun, .Kaf, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Tav, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef, .MemFinal],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Tav],
    [.Het, .Nun, .Kaf, .He],
    [.Vav, .Shin, .Mem, .Het, .He],
    [.Vav, .Bet, .Tav, .Vav, .Dalet, .Vav, .Tav],
    [.Vav, .Bet, .Shin, .Yod, .Resh],
    [.Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Nun, .Resh, .Vav, .Tav]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 92 ∧ verseTotal .Hebrew v0_353 = 7856 := ⟨rfl, rfl⟩

/-- Nehemiah 12:28 (Pym 47, 3380). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Kaf, .Kaf, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.Het, .Tsadi, .Resh, .Yod],
    [.Nun, .Tet, .Pe, .Tav, .Yod]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 47 ∧ verseTotal .Hebrew v0_354 = 3380 := ⟨rfl, rfl⟩

/-- Nehemiah 12:29 (Pym 57, 4261). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Yod, .Tav],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Mem, .Shin, .Dalet, .Vav, .Tav],
    [.Gimel, .Bet, .Ayin],
    [.Vav, .Ayin, .Zayin, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Het, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 57 ∧ verseTotal .Hebrew v0_355 = 4261 := ⟨rfl, rfl⟩

/-- Nehemiah 12:30 (Pym 46, 2718). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .He, .Resh, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet, .He, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Vav, .Mem, .He]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 46 ∧ verseTotal .Hebrew v0_356 = 2718 := ⟨rfl, rfl⟩

/-- Nehemiah 12:31 (Pym 70, 5997). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Het, .Vav, .Mem, .He],
    [.Vav, .Alef, .Ayin, .Mem, .Yod, .Dalet, .He],
    [.Shin, .Tav, .Yod],
    [.Tav, .Vav, .Dalet, .Tav],
    [.Gimel, .Dalet, .Vav, .Lamed, .Tav],
    [.Vav, .Tav, .He, .Lamed, .Kaf, .Tav],
    [.Lamed, .Yod, .Mem, .Yod, .NunFinal],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Het, .Vav, .Mem, .He],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.He, .Alef, .Shin, .Pe, .Tav]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 70 ∧ verseTotal .Hebrew v0_357 = 5997 := ⟨rfl, rfl⟩

/-- Nehemiah 12:32 (Pym 28, 1380). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.He, .Vav, .Shin, .Ayin, .Yod, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 28 ∧ verseTotal .Hebrew v0_358 = 1380 := ⟨rfl, rfl⟩

/-- Nehemiah 12:33 (Pym 15, 992). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 15 ∧ verseTotal .Hebrew v0_359 = 992 := ⟨rfl, rfl⟩

/-- Nehemiah 12:34 (Pym 23, 890). -/
def v0_360 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Yod, .Resh, .Mem, .Yod, .He]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 23 ∧ verseTotal .Hebrew v0_360 = 890 := ⟨rfl, rfl⟩

/-- Nehemiah 12:35 (Pym 62, 3493). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .Yod, .He],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .PeFinal]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 62 ∧ verseTotal .Hebrew v0_361 = 3493 := ⟨rfl, rfl⟩

/-- Nehemiah 12:36 (Pym 78, 3606). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Ayin, .Zayin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Lamed, .Yod],
    [.Gimel, .Lamed, .Lamed, .Yod],
    [.Mem, .Ayin, .Yod],
    [.Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Het, .Nun, .Nun, .Yod],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Shin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Zayin, .Resh, .Alef],
    [.He, .Samekh, .Vav, .Pe, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 78 ∧ verseTotal .Hebrew v0_362 = 3606 := ⟨rfl, rfl⟩

/-- Nehemiah 12:37 (Pym 67, 3812). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .NunFinal],
    [.Vav, .Nun, .Gimel, .Dalet, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Het, .Vav, .Mem, .He],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Zayin, .Resh, .Het]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 67 ∧ verseTotal .Hebrew v0_363 = 3812 := ⟨rfl, rfl⟩

/-- Nehemiah 12:38 (Pym 75, 3840). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Vav, .Dalet, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.He, .He, .Vav, .Lamed, .Kaf, .Tav],
    [.Lamed, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Yod, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .He, .Het, .Vav, .Mem, .He],
    [.Mem, .Ayin, .Lamed],
    [.Lamed, .Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Tav, .Nun, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Het, .Vav, .Mem, .He],
    [.He, .Resh, .Het, .Bet, .He]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 75 ∧ verseTotal .Hebrew v0_364 = 3840 := ⟨rfl, rfl⟩

/-- Nehemiah 12:39 (Pym 78, 4970). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Lamed],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Yod, .Shin, .Nun, .He],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Dalet, .Gimel, .Yod, .MemFinal],
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed],
    [.Het, .Nun, .Nun, .Alef, .Lamed],
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Mem, .Alef, .He],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Ayin, .Mem, .Dalet, .Vav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Tet, .Resh, .He]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 78 ∧ verseTotal .Hebrew v0_365 = 4970 := ⟨rfl, rfl⟩

/-- Nehemiah 12:40 (Pym 42, 3074). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Mem, .Dalet, .Nun, .He],
    [.Shin, .Tav, .Yod],
    [.He, .Tav, .Vav, .Dalet, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 42 ∧ verseTotal .Hebrew v0_366 = 3074 := ⟨rfl, rfl⟩

/-- Nehemiah 12:41 (Pym 54, 2385). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.Mem, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Mem, .Yod, .Kaf, .Yod, .He],
    [.Alef, .Lamed, .Yod, .Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 54 ∧ verseTotal .Hebrew v0_367 = 2385 := ⟨rfl, rfl⟩

/-- Nehemiah 12:42 (Pym 70, 3636). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Shin, .Yod, .He],
    [.Vav, .Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Ayin, .Zayin, .Yod],
    [.Vav, .Yod, .He, .Vav, .Het, .Nun, .NunFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .He],
    [.Vav, .Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Zayin, .Resh, .Het, .Yod, .He],
    [.He, .Pe, .Qof, .Yod, .Dalet]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 70 ∧ verseTotal .Hebrew v0_368 = 3636 := ⟨rfl, rfl⟩

/-- Nehemiah 12:43 (Pym 91, 4971). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.Kaf, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Mem, .Het, .MemFinal],
    [.Shin, .Mem, .Het, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Shin, .Mem, .Het, .Vav],
    [.Vav, .Tav, .Shin, .Mem, .Ayin],
    [.Shin, .Mem, .Het, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Resh, .Het, .Vav, .Qof]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 91 ∧ verseTotal .Hebrew v0_369 = 4971 := ⟨rfl, rfl⟩

/-- Nehemiah 12:44 (Pym 127, 9047). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Nun, .Shin, .Kaf, .Vav, .Tav],
    [.Lamed, .Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Lamed, .Tav, .Resh, .Vav, .Mem, .Vav, .Tav],
    [.Lamed, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Vav, .Lamed, .Mem, .Ayin, .Shin, .Resh, .Vav, .Tav],
    [.Lamed, .Kaf, .Nun, .Vav, .Samekh],
    [.Bet, .He, .MemFinal],
    [.Lamed, .Shin, .Dalet, .Yod],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Nun, .Alef, .Vav, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 127 ∧ verseTotal .Hebrew v0_370 = 9047 := ⟨rfl, rfl⟩

/-- Nehemiah 12:45 (Pym 59, 5288). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Resh, .Vav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Tet, .He, .Resh, .He],
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Mem, .Tsadi, .Vav, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 59 ∧ verseTotal .Hebrew v0_371 = 5288 := ⟨rfl, rfl⟩

/-- Nehemiah 12:46 (Pym 47, 3236). -/
def v0_372 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Alef, .Samekh, .PeFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Resh, .Alef, .Shin],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Yod, .Resh],
    [.Tav, .He, .Lamed, .He],
    [.Vav, .He, .Dalet, .Vav, .Tav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 47 ∧ verseTotal .Hebrew v0_372 = 3236 := ⟨rfl, rfl⟩

/-- Nehemiah 12:47 (Pym 94, 5444). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Mem, .Yod],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Nun, .Het, .Mem, .Yod, .He],
    [.Nun, .Tav, .Nun, .Yod, .MemFinal],
    [.Mem, .Nun, .Yod, .Vav, .Tav],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav],
    [.Vav, .Mem, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 94 ∧ verseTotal .Hebrew v0_373 = 5444 := ⟨rfl, rfl⟩

/-- Nehemiah 13:1 (Pym 72, 3149). -/
def v0_374 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Qof, .Resh, .Alef],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Mem, .Shin, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Nun, .Mem, .Tsadi, .Alef],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Mem, .Nun, .Yod],
    [.Vav, .Mem, .Alef, .Bet, .Yod],
    [.Bet, .Qof, .He, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 72 ∧ verseTotal .Hebrew v0_374 = 3149 := ⟨rfl, rfl⟩

/-- Nehemiah 13:2 (Pym 68, 3434). -/
def v0_375 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Qof, .Dalet, .Mem, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Lamed, .Het, .MemFinal],
    [.Vav, .Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Lamed, .Qof, .Lamed, .Lamed, .Vav],
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Qof, .Lamed, .Lamed, .He],
    [.Lamed, .Bet, .Resh, .Kaf, .He]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 68 ∧ verseTotal .Hebrew v0_375 = 3434 := ⟨rfl, rfl⟩

/-- Nehemiah 13:3 (Pym 34, 2489). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Vav, .Yod, .Bet, .Dalet, .Yod, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Bet],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 34 ∧ verseTotal .Hebrew v0_376 = 2489 := ⟨rfl, rfl⟩

/-- Nehemiah 13:4 (Pym 46, 2803). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Zayin, .He],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.He, .Kaf, .He, .NunFinal],
    [.Nun, .Tav, .Vav, .NunFinal],
    [.Bet, .Lamed, .Shin, .Kaf, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Qof, .Resh, .Vav, .Bet],
    [.Lamed, .Tet, .Vav, .Bet, .Yod, .He]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 46 ∧ verseTotal .Hebrew v0_377 = 2803 := ⟨rfl, rfl⟩

/-- Nehemiah 13:5 (Pym 107, 7826). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Lamed, .Shin, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.He, .Lamed, .Bet, .Vav, .Nun, .He],
    [.Vav, .He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Shin, .Resh],
    [.He, .Dalet, .Gimel, .NunFinal],
    [.He, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .He, .Yod, .Tsadi, .He, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 107 ∧ verseTotal .Hebrew v0_378 = 7826 := ⟨rfl, rfl⟩

/-- Nehemiah 13:6 (Pym 81, 6707). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Zayin, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Resh, .Tav, .Het, .Shin, .Samekh, .Tav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Qof, .TsadiFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 81 ∧ verseTotal .Hebrew v0_379 = 6707 := ⟨rfl, rfl⟩

/-- Nehemiah 13:7 (Pym 65, 4304). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Vav, .Alef],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Bet, .Yod, .Nun, .He],
    [.Bet, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Tet, .Vav, .Bet, .Yod, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Nun, .Shin, .Kaf, .He],
    [.Bet, .Het, .Tsadi, .Resh, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 65 ∧ verseTotal .Hebrew v0_380 = 4304 := ⟨rfl, rfl⟩

/-- Nehemiah 13:8 (Pym 42, 2257). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Shin, .Lamed, .Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Tet, .Vav, .Bet, .Yod, .He],
    [.He, .Het, .Vav, .TsadiFinal],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Shin, .Kaf, .He]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 42 ∧ verseTotal .Hebrew v0_381 = 2257 := ⟨rfl, rfl⟩

/-- Nehemiah 13:9 (Pym 51, 3089). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Vav, .Yod, .Tet, .He, .Resh, .Vav],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .Yod, .Bet, .He],
    [.Shin, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .He, .Lamed, .Bet, .Vav, .Nun, .He]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 51 ∧ verseTotal .Hebrew v0_382 = 3089 := ⟨rfl, rfl⟩

/-- Nehemiah 13:10 (Pym 59, 3510). -/
def v0_383 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Ayin, .He],
    [.Kaf, .Yod],
    [.Mem, .Nun, .Yod, .Vav, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Nun, .He],
    [.Vav, .Yod, .Bet, .Resh, .Het, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Shin, .Dalet, .He, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 59 ∧ verseTotal .Hebrew v0_383 = 3510 := ⟨rfl, rfl⟩

/-- Nehemiah 13:11 (Pym 54, 2451). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Yod, .Bet, .He],
    [.Alef, .Tav],
    [.He, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Nun, .Ayin, .Zayin, .Bet],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Qof, .Bet, .Tsadi, .MemFinal],
    [.Vav, .Alef, .Ayin, .Mem, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Dalet, .MemFinal]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 54 ∧ verseTotal .Hebrew v0_384 = 2451 := ⟨rfl, rfl⟩

/-- Nehemiah 13:12 (Pym 41, 2758). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Mem, .Ayin, .Shin, .Resh],
    [.He, .Dalet, .Gimel, .NunFinal],
    [.Vav, .He, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .He, .Yod, .Tsadi, .He, .Resh],
    [.Lamed, .Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 41 ∧ verseTotal .Hebrew v0_385 = 2758 := ⟨rfl, rfl⟩

/-- Nehemiah 13:13 (Pym 96, 4539). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Tsadi, .Resh, .He],
    [.Ayin, .Lamed],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Samekh, .Vav, .Pe, .Resh],
    [.Vav, .Pe, .Dalet, .Yod, .He],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Kaf, .Yod],
    [.Nun, .Alef, .Mem, .Nun, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Bet, .Vav],
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Het, .Lamed, .Qof],
    [.Lamed, .Alef, .Het, .Yod, .He, .MemFinal]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 96 ∧ verseTotal .Hebrew v0_386 = 4539 := ⟨rfl, rfl⟩

/-- Nehemiah 13:14 (Pym 49, 3748). -/
def v0_387 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Mem, .Het],
    [.Het, .Samekh, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Vav, .Bet, .Mem, .Shin, .Mem, .Resh, .Yod, .Vav]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 49 ∧ verseTotal .Hebrew v0_387 = 3748 := ⟨rfl, rfl⟩

/-- Nehemiah 13:15 (Pym 120, 7302). -/
def v0_388 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Gimel, .Tav, .Vav, .Tav],
    [.Bet, .Shin, .Bet, .Tav],
    [.Vav, .Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Ayin, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Ayin, .Mem, .Samekh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .PeFinal],
    [.Yod, .Yod, .NunFinal],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Shin, .Alef],
    [.Vav, .Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Alef, .Ayin, .Yod, .Dalet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Kaf, .Resh, .MemFinal],
    [.Tsadi, .Yod, .Dalet]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 120 ∧ verseTotal .Hebrew v0_388 = 7302 := ⟨rfl, rfl⟩

/-- Nehemiah 13:16 (Pym 54, 2839). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Dalet, .Alef, .Gimel],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Kaf, .Resh],
    [.Vav, .Mem, .Kaf, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Bet, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 54 ∧ verseTotal .Hebrew v0_389 = 2839 := ⟨rfl, rfl⟩

/-- Nehemiah 13:17 (Pym 62, 4438). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Yod, .Bet, .He],
    [.Alef, .Tav],
    [.Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Resh, .Ayin],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 62 ∧ verseTotal .Hebrew v0_390 = 4438 := ⟨rfl, rfl⟩

/-- Nehemiah 13:18 (Pym 85, 5955). -/
def v0_391 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Kaf, .He],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Mem, .Vav, .Samekh, .Yod, .Pe, .Yod, .MemFinal],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Het, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Tav]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 85 ∧ verseTotal .Hebrew v0_391 = 5955 := ⟨rfl, rfl⟩

/-- Nehemiah 13:19 (Pym 109, 9237). -/
def v0_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Lamed, .Lamed, .Vav],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Vav, .Yod, .Samekh, .Gimel, .Resh, .Vav],
    [.He, .Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Tav, .Het, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Het, .Resh],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Mem, .Nun, .Ayin, .Resh, .Yod],
    [.He, .Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Mem, .Shin, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 109 ∧ verseTotal .Hebrew v0_392 = 9237 := ⟨rfl, rfl⟩

/-- Nehemiah 13:20 (Pym 42, 2749). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Resh, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Mem, .Kaf, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Kaf, .Resh],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Pe, .Ayin, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 42 ∧ verseTotal .Hebrew v0_393 = 2749 := ⟨rfl, rfl⟩

/-- Nehemiah 13:21 (Pym 71, 3835). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Yod, .Dalet, .He],
    [.Bet, .He, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Nun, .Yod, .MemFinal],
    [.Nun, .Gimel, .Dalet],
    [.He, .Het, .Vav, .Mem, .He],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Nun, .Vav],
    [.Yod, .Dalet],
    [.Alef, .Shin, .Lamed, .Het],
    [.Bet, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Lamed, .Alef],
    [.Bet, .Alef, .Vav],
    [.Bet, .Shin, .Bet, .Tav]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 71 ∧ verseTotal .Hebrew v0_394 = 3835 := ⟨rfl, rfl⟩

/-- Nehemiah 13:22 (Pym 82, 5354). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .Vav],
    [.Mem, .Tet, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Gimel, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.Zayin, .Kaf, .Resh, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Vav, .Het, .Vav, .Samekh, .He],
    [.Ayin, .Lamed, .Yod],
    [.Kaf, .Resh, .Bet],
    [.Het, .Samekh, .Dalet, .KafFinal]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 82 ∧ verseTotal .Hebrew v0_395 = 5354 := ⟨rfl, rfl⟩

/-- Nehemiah 13:23 (Pym 55, 3798). -/
def v0_396 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Shin, .Yod, .Bet, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet, .Yod, .Vav, .Tav],
    [.Ayin, .Mem, .Vav, .Nun, .Yod, .Vav, .Tav],
    [.Mem, .Vav, .Alef, .Bet, .Yod, .Vav, .Tav]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 55 ∧ verseTotal .Hebrew v0_396 = 3798 := ⟨rfl, rfl⟩

/-- Nehemiah 13:24 (Pym 52, 2928). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Het, .Tsadi, .Yod],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet, .Yod, .Tav],
    [.Vav, .Alef, .Yod, .Nun, .MemFinal],
    [.Mem, .Kaf, .Yod, .Resh, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Tav],
    [.Vav, .Kaf, .Lamed, .Shin, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Vav, .Ayin, .MemFinal]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 52 ∧ verseTotal .Hebrew v0_397 = 2928 := ⟨rfl, rfl⟩

/-- Nehemiah 13:25 (Pym 87, 5012). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Yod, .Bet],
    [.Ayin, .Mem, .MemFinal],
    [.Vav, .Alef, .Qof, .Lamed, .Lamed, .MemFinal],
    [.Vav, .Alef, .Kaf, .He],
    [.Mem, .He, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tet, .MemFinal],
    [.Vav, .Alef, .Shin, .Bet, .Yod, .Ayin, .MemFinal],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Bet, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Shin, .Alef, .Vav],
    [.Mem, .Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Kaf, .MemFinal]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 87 ∧ verseTotal .Hebrew v0_398 = 5012 := ⟨rfl, rfl⟩

/-- Nehemiah 13:26 (Pym 108, 4795). -/
def v0_399 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Het, .Tet, .Alef],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Mem, .He, .Vav],
    [.Vav, .Alef, .He, .Vav, .Bet],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Vav],
    [.He, .Yod, .He],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .MemFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.He, .Het, .Tet, .Yod, .Alef, .Vav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Nun, .Kaf, .Resh, .Yod, .Vav, .Tav]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 108 ∧ verseTotal .Hebrew v0_399 = 4795 := ⟨rfl, rfl⟩
