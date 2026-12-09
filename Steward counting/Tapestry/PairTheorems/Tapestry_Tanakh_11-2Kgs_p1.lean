/-!
# The Tapestry — Tanakh 11-2Kgs, part 1 of 2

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


/-- 2 Kings 1:1 (Pym 26, 1735). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Shin, .Ayin],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Alef, .Het, .Alef, .Bet]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 26 ∧ verseTotal .Hebrew v0_0 = 1735 := ⟨rfl, rfl⟩

/-- 2 Kings 1:2 (Pym 92, 4388). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.Alef, .Het, .Zayin, .Yod, .He],
    [.Bet, .Ayin, .Dalet],
    [.He, .Shin, .Bet, .Kaf, .He],
    [.Bet, .Ayin, .Lamed, .Yod, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Het, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Zayin, .Bet, .Vav, .Bet],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Alef, .MemFinal],
    [.Alef, .Het, .Yod, .He],
    [.Mem, .Het, .Lamed, .Yod],
    [.Zayin, .He]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 92 ∧ verseTotal .Hebrew v0_1 = 4388 := ⟨rfl, rfl⟩

/-- 2 Kings 1:3 (Pym 103, 5630). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Tav, .Shin, .Bet, .Yod],
    [.Qof, .Vav, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.He, .Mem, .Bet, .Lamed, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Zayin, .Bet, .Vav, .Bet],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 103 ∧ verseTotal .Hebrew v0_2 = 5630 := ⟨rfl, rfl⟩

/-- 2 Kings 1:4 (Pym 52, 4012). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Dalet],
    [.Mem, .Mem, .Nun, .He],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .He]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 52 ∧ verseTotal .Hebrew v0_3 = 4012 := ⟨rfl, rfl⟩

/-- 2 Kings 1:5 (Pym 35, 1665). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .He],
    [.Zayin, .He],
    [.Shin, .Bet, .Tav, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 35 ∧ verseTotal .Hebrew v0_4 = 1665 := ⟨rfl, rfl⟩

/-- 2 Kings 1:6 (Pym 155, 10904). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .Kaf, .Vav],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Bet, .Lamed, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .He],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Zayin, .Bet, .Vav, .Bet],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Dalet],
    [.Mem, .Mem, .Nun, .He],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 155 ∧ verseTotal .Hebrew v0_5 = 10904 := ⟨rfl, rfl⟩

/-- 2 Kings 1:7 (Pym 54, 3511). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 54 ∧ verseTotal .Hebrew v0_6 = 3511 := ⟨rfl, rfl⟩

/-- 2 Kings 1:8 (Pym 54, 3543). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.Vav, .Alef, .Zayin, .Vav, .Resh],
    [.Ayin, .Vav, .Resh],
    [.Alef, .Zayin, .Vav, .Resh],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Tav, .Shin, .Bet, .Yod],
    [.He, .Vav, .Alef]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 54 ∧ verseTotal .Hebrew v0_7 = 3543 := ⟨rfl, rfl⟩

/-- 2 Kings 1:9 (Pym 73, 4202). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Shin, .Resh],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Resh, .Dalet, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 73 ∧ verseTotal .Hebrew v0_8 = 4202 := ⟨rfl, rfl⟩

/-- 2 Kings 1:10 (Pym 96, 7938). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Resh],
    [.He, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Tav, .Resh, .Dalet],
    [.Alef, .Shin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Shin, .Yod, .KafFinal],
    [.Vav, .Tav, .Resh, .Dalet],
    [.Alef, .Shin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Shin, .Yod, .Vav]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 96 ∧ verseTotal .Hebrew v0_9 = 7938 := ⟨rfl, rfl⟩

/-- 2 Kings 1:11 (Pym 67, 3823). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Shin, .Resh],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Vav, .Het, .Mem, .Shin, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He, .Resh, .He],
    [.Resh, .Dalet, .He]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 67 ∧ verseTotal .Hebrew v0_10 = 3823 := ⟨rfl, rfl⟩

/-- 2 Kings 1:12 (Pym 94, 7164). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Tav, .Resh, .Dalet],
    [.Alef, .Shin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Shin, .Yod, .KafFinal],
    [.Vav, .Tav, .Resh, .Dalet],
    [.Alef, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Shin, .Yod, .Vav]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 94 ∧ verseTotal .Hebrew v0_11 = 7164 := ⟨rfl, rfl⟩

/-- 2 Kings 1:13 (Pym 131, 8677). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Resh],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Resh],
    [.He, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Yod, .Kaf, .Resh, .Ayin],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .Vav],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Tav, .Het, .Nun, .NunFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Yod, .Qof, .Resh],
    [.Nun, .Alef],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Nun, .Pe, .Shin],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 131 ∧ verseTotal .Hebrew v0_12 = 8677 := ⟨rfl, rfl⟩

/-- 2 Kings 1:14 (Pym 69, 6405). -/
def v0_13 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Resh, .Dalet, .He],
    [.Alef, .Shin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Tav, .Yod, .Qof, .Resh],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 69 ∧ verseTotal .Hebrew v0_13 = 6405 := ⟨rfl, rfl⟩

/-- 2 Kings 1:15 (Pym 55, 2782). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Resh, .Dalet],
    [.Alef, .Vav, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Vav, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 55 ∧ verseTotal .Hebrew v0_14 = 2782 := ⟨rfl, rfl⟩

/-- 2 Kings 1:16 (Pym 117, 8325). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Zayin, .Bet, .Vav, .Bet],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.He, .Mem, .Bet, .Lamed, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Bet, .Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Dalet],
    [.Mem, .Mem, .Nun, .He],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 117 ∧ verseTotal .Hebrew v0_15 = 8325 := ⟨rfl, rfl⟩

/-- 2 Kings 1:17 (Pym 79, 5202). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Vav],
    [.Bet, .NunFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 79 ∧ verseTotal .Hebrew v0_16 = 5202 := ⟨rfl, rfl⟩

/-- 2 Kings 1:18 (Pym 57, 3747). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Mem, .He],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 57 ∧ verseTotal .Hebrew v0_17 = 3747 := ⟨rfl, rfl⟩

/-- 2 Kings 2:1 (Pym 53, 2451). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Bet, .Samekh, .Ayin, .Resh, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 53 ∧ verseTotal .Hebrew v0_18 = 2451 := ⟨rfl, rfl⟩

/-- 2 Kings 2:2 (Pym 81, 4156). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Shin, .Bet],
    [.Nun, .Alef],
    [.Pe, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .MemFinal],
    [.Alef, .Ayin, .Zayin, .Bet, .KafFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 81 ∧ verseTotal .Hebrew v0_19 = 4156 := ⟨rfl, rfl⟩

/-- 2 Kings 2:3 (Pym 91, 5054). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.He, .Het, .Shin, .Vav]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 91 ∧ verseTotal .Hebrew v0_20 = 5054 := ⟨rfl, rfl⟩

/-- 2 Kings 2:4 (Pym 74, 3057). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Shin, .Bet],
    [.Nun, .Alef],
    [.Pe, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .MemFinal],
    [.Alef, .Ayin, .Zayin, .Bet, .KafFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Yod, .Resh, .Yod, .Het, .Vav]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 74 ∧ verseTotal .Hebrew v0_21 = 3057 := ⟨rfl, rfl⟩

/-- 2 Kings 2:5 (Pym 92, 5059). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.He, .Het, .Shin, .Vav]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 92 ∧ verseTotal .Hebrew v0_22 = 5059 := ⟨rfl, rfl⟩

/-- 2 Kings 2:6 (Pym 70, 2904). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Shin, .Bet],
    [.Nun, .Alef],
    [.Pe, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.He, .Yod, .Resh, .Dalet, .Nun, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .MemFinal],
    [.Alef, .Ayin, .Zayin, .Bet, .KafFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 70 ∧ verseTotal .Hebrew v0_23 = 2904 := ⟨rfl, rfl⟩

/-- 2 Kings 2:7 (Pym 56, 2483). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Shin, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 56 ∧ verseTotal .Hebrew v0_24 = 2483 := ⟨rfl, rfl⟩

/-- 2 Kings 2:8 (Pym 59, 2976). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Resh, .Tav, .Vav],
    [.Vav, .Yod, .Gimel, .Lamed, .MemFinal],
    [.Vav, .Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Tsadi, .Vav],
    [.He, .Nun, .He],
    [.Vav, .He, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Het, .Resh, .Bet, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 59 ∧ verseTotal .Hebrew v0_25 = 2976 := ⟨rfl, rfl⟩

/-- 2 Kings 2:9 (Pym 78, 3983). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Ayin, .Bet, .Resh, .MemFinal],
    [.Vav, .Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Shin, .Alef, .Lamed],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Alef, .Lamed, .Qof, .Het],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .He, .Yod],
    [.Nun, .Alef],
    [.Pe, .Yod],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Resh, .Vav, .Het, .KafFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 78 ∧ verseTotal .Hebrew v0_26 = 3983 := ⟨rfl, rfl⟩

/-- 2 Kings 2:10 (Pym 50, 3410). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Qof, .Shin, .Yod, .Tav],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Alef, .MemFinal],
    [.Tav, .Resh, .Alef, .He],
    [.Alef, .Tav, .Yod],
    [.Lamed, .Qof, .Het],
    [.Mem, .Alef, .Tav, .KafFinal],
    [.Yod, .He, .Yod],
    [.Lamed, .KafFinal],
    [.Kaf, .NunFinal],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 50 ∧ verseTotal .Hebrew v0_27 = 3410 := ⟨rfl, rfl⟩

/-- 2 Kings 2:11 (Pym 69, 3164). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .He],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Kaf, .Bet],
    [.Alef, .Shin],
    [.Vav, .Samekh, .Vav, .Samekh, .Yod],
    [.Alef, .Shin],
    [.Vav, .Yod, .Pe, .Resh, .Dalet, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Bet, .Samekh, .Ayin, .Resh, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 69 ∧ verseTotal .Hebrew v0_28 = 3164 := ⟨rfl, rfl⟩

/-- 2 Kings 2:12 (Pym 74, 4095). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Resh, .Alef, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Tsadi, .Ayin, .Qof],
    [.Alef, .Bet, .Yod],
    [.Alef, .Bet, .Yod],
    [.Resh, .Kaf, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Alef, .He, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Bet, .Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Ayin, .MemFinal],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Qof, .Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 74 ∧ verseTotal .Hebrew v0_29 = 4095 := ⟨rfl, rfl⟩

/-- 2 Kings 2:13 (Pym 46, 3733). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Lamed, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 46 ∧ verseTotal .Hebrew v0_30 = 3733 := ⟨rfl, rfl⟩

/-- 2 Kings 2:14 (Pym 95, 4513). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Lamed, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .PeFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Tsadi, .Vav],
    [.He, .Nun, .He],
    [.Vav, .He, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 95 ∧ verseTotal .Hebrew v0_31 = 4513 := ⟨rfl, rfl⟩

/-- 2 Kings 2:15 (Pym 77, 4175). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .He, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Het, .He],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 77 ∧ verseTotal .Hebrew v0_32 = 4175 := ⟨rfl, rfl⟩

/-- 2 Kings 2:16 (Pym 112, 6428). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Yod, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Nun, .Alef],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Pe, .NunFinal],
    [.Nun, .Shin, .Alef, .Vav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Kaf, .He, .Vav],
    [.Bet, .Alef, .Het, .Dalet],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Alef, .Het, .Tav],
    [.He, .Gimel, .Yod, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Lamed, .Het, .Vav]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 112 ∧ verseTotal .Hebrew v0_33 = 6428 := ⟨rfl, rfl⟩

/-- 2 Kings 2:17 (Pym 57, 3784). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tsadi, .Resh, .Vav],
    [.Bet, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Shin, .Lamed, .Shin, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .He, .Vav]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 57 ∧ verseTotal .Hebrew v0_34 = 3784 := ⟨rfl, rfl⟩

/-- 2 Kings 2:18 (Pym 51, 2551). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .Kaf, .Vav]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 51 ∧ verseTotal .Hebrew v0_35 = 2551 := ⟨rfl, rfl⟩

/-- 2 Kings 2:19 (Pym 67, 4417). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Mem, .Vav, .Shin, .Bet],
    [.He, .Ayin, .Yod, .Resh],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Resh, .Alef, .He],
    [.Vav, .He, .Mem, .Yod, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Shin, .Kaf, .Lamed, .Tav]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 67 ∧ verseTotal .Hebrew v0_36 = 4417 := ⟨rfl, rfl⟩

/-- 2 Kings 2:20 (Pym 38, 2223). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Het, .Vav],
    [.Lamed, .Yod],
    [.Tsadi, .Lamed, .Het, .Yod, .Tav],
    [.Het, .Dalet, .Shin, .He],
    [.Vav, .Shin, .Yod, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Lamed, .Het],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 38 ∧ verseTotal .Hebrew v0_37 = 2223 := ⟨rfl, rfl⟩

/-- 2 Kings 2:21 (Pym 72, 4318). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Tsadi, .Alef],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Mem, .Lamed, .Het],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Pe, .Alef, .Tav, .Yod],
    [.Lamed, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Shin, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Vav, .Tav],
    [.Vav, .Mem, .Shin, .Kaf, .Lamed, .Tav]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 72 ∧ verseTotal .Hebrew v0_38 = 4318 := ⟨rfl, rfl⟩

/-- 2 Kings 2:22 (Pym 33, 1893). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Pe, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 33 ∧ verseTotal .Hebrew v0_39 = 1893 := ⟨rfl, rfl⟩

/-- 2 Kings 2:23 (Pym 73, 4100). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Lamed, .He],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Qof, .Tet, .Nun, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Tav, .Qof, .Lamed, .Samekh, .Vav],
    [.Bet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Ayin, .Lamed, .He],
    [.Qof, .Resh, .Het],
    [.Ayin, .Lamed, .He],
    [.Qof, .Resh, .Het]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 73 ∧ verseTotal .Hebrew v0_40 = 4100 := ⟨rfl, rfl⟩

/-- 2 Kings 2:24 (Pym 72, 4446). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .MemFinal],
    [.Vav, .Yod, .Qof, .Lamed, .Lamed, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Tsadi, .Alef, .Nun, .He],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Dalet, .Bet, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Ayin, .Resh],
    [.Vav, .Tav, .Bet, .Qof, .Ayin, .Nun, .He],
    [.Mem, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod],
    [.Yod, .Lamed, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 72 ∧ verseTotal .Hebrew v0_41 = 4446 := ⟨rfl, rfl⟩

/-- 2 Kings 2:25 (Pym 27, 2261). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Mem, .Shin, .MemFinal],
    [.Shin, .Bet],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 27 ∧ verseTotal .Hebrew v0_42 = 2261 := ⟨rfl, rfl⟩

/-- 2 Kings 3:1 (Pym 71, 5728). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 71 ∧ verseTotal .Hebrew v0_43 = 5728 := ⟨rfl, rfl⟩

/-- 2 Kings 3:2 (Pym 55, 3488). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .He],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Qof],
    [.Lamed, .Alef],
    [.Kaf, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Kaf, .Alef, .Mem, .Vav],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Bet, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 55 ∧ verseTotal .Hebrew v0_44 = 3488 := ⟨rfl, rfl⟩

/-- 2 Kings 3:3 (Pym 44, 3169). -/
def v0_45 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Bet, .Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Bet, .Qof],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 44 ∧ verseTotal .Hebrew v0_45 = 3169 := ⟨rfl, rfl⟩

/-- 2 Kings 3:4 (Pym 57, 2734). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod, .Shin, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.He, .Yod, .He],
    [.Nun, .Qof, .Dalet],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Tsadi, .Mem, .Resh]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 57 ∧ verseTotal .Hebrew v0_46 = 2734 := ⟨rfl, rfl⟩

/-- 2 Kings 3:5 (Pym 33, 1747). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Mem, .Vav, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Yod, .Pe, .Shin, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 33 ∧ verseTotal .Hebrew v0_47 = 1747 := ⟨rfl, rfl⟩

/-- 2 Kings 3:6 (Pym 41, 2366). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 41 ∧ verseTotal .Hebrew v0_48 = 2366 := ⟨rfl, rfl⟩

/-- 2 Kings 3:7 (Pym 97, 4149). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Pe, .Shin, .Ayin],
    [.Bet, .Yod],
    [.He, .Tav, .Lamed, .KafFinal],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Ayin, .Lamed, .He],
    [.Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Kaf, .Ayin, .Mem, .Yod],
    [.Kaf, .Ayin, .Mem, .KafFinal],
    [.Kaf, .Samekh, .Vav, .Samekh, .Yod],
    [.Kaf, .Samekh, .Vav, .Samekh, .Yod, .KafFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 97 ∧ verseTotal .Hebrew v0_49 = 4149 := ⟨rfl, rfl⟩

/-- 2 Kings 3:8 (Pym 33, 1442). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Nun, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 33 ∧ verseTotal .Hebrew v0_50 = 1442 := ⟨rfl, rfl⟩

/-- 2 Kings 3:9 (Pym 75, 3309). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Lamed, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 75 ∧ verseTotal .Hebrew v0_51 = 3309 := ⟨rfl, rfl⟩

/-- 2 Kings 3:10 (Pym 54, 3844). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .He, .He],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Lamed, .Shin, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 54 ∧ verseTotal .Hebrew v0_52 = 3844 := ⟨rfl, rfl⟩

/-- 2 Kings 3:11 (Pym 99, 5449). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Alef, .Yod, .NunFinal],
    [.Pe, .He],
    [.Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Dalet, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .He],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .Tet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Qof],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 99 ∧ verseTotal .Hebrew v0_53 = 5449 := ⟨rfl, rfl⟩

/-- 2 Kings 3:12 (Pym 56, 3089). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Yod, .Shin],
    [.Alef, .Vav, .Tav, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 56 ∧ verseTotal .Hebrew v0_54 = 3089 := ⟨rfl, rfl⟩

/-- 2 Kings 3:13 (Pym 106, 5729). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .He],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .KafFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.Alef, .Mem, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Lamed, .Shin, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 106 ∧ verseTotal .Hebrew v0_55 = 5729 := ⟨rfl, rfl⟩

/-- 2 Kings 3:14 (Pym 80, 3993). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Nun, .Yod],
    [.Nun, .Shin, .Alef],
    [.Alef, .MemFinal],
    [.Alef, .Bet, .Yod, .Tet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Resh, .Alef, .KafFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 80 ∧ verseTotal .Hebrew v0_56 = 3993 := ⟨rfl, rfl⟩

/-- 2 Kings 3:15 (Pym 40, 1652). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Het, .Vav],
    [.Lamed, .Yod],
    [.Mem, .Nun, .Gimel, .NunFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Nun, .Gimel, .NunFinal],
    [.He, .Mem, .Nun, .Gimel, .NunFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 40 ∧ verseTotal .Hebrew v0_57 = 1652 := ⟨rfl, rfl⟩

/-- 2 Kings 3:16 (Pym 32, 1144). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.He, .Nun, .Het, .Lamed],
    [.He, .Zayin, .He],
    [.Gimel, .Bet, .Yod, .MemFinal],
    [.Gimel, .Bet, .Yod, .MemFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 32 ∧ verseTotal .Hebrew v0_58 = 1144 := ⟨rfl, rfl⟩

/-- 2 Kings 3:17 (Pym 69, 4824). -/
def v0_59 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Vav],
    [.Resh, .Vav, .Het],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Vav],
    [.Gimel, .Shin, .MemFinal],
    [.Vav, .He, .Nun, .Het, .Lamed],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Mem, .Qof, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 69 ∧ verseTotal .Hebrew v0_59 = 4824 := ⟨rfl, rfl⟩

/-- 2 Kings 3:18 (Pym 31, 1794). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 31 ∧ verseTotal .Hebrew v0_60 = 1794 := ⟨rfl, rfl⟩

/-- 2 Kings 3:19 (Pym 79, 4491). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Yod, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Het, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Tet, .Vav, .Bet],
    [.Tav, .Pe, .Yod, .Lamed, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Samekh, .Tav, .Mem, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Het, .Lamed, .Qof, .He],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Tav, .Kaf, .Alef, .Bet, .Vav],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 79 ∧ verseTotal .Hebrew v0_61 = 4491 := ⟨rfl, rfl⟩

/-- 2 Kings 3:20 (Pym 52, 2762). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Kaf, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 52 ∧ verseTotal .Hebrew v0_62 = 2762 := ⟨rfl, rfl⟩

/-- 2 Kings 3:21 (Pym 63, 2189). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Vav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Het, .Gimel, .Resh],
    [.Het, .Gimel, .Resh, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Vav, .Lamed]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 63 ∧ verseTotal .Hebrew v0_63 = 2189 := ⟨rfl, rfl⟩

/-- 2 Kings 3:22 (Pym 53, 2786). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Shin, .Mem, .Shin],
    [.Zayin, .Resh, .Het, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Kaf, .Dalet, .MemFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 53 ∧ verseTotal .Hebrew v0_64 = 2786 := ⟨rfl, rfl⟩

/-- 2 Kings 3:23 (Pym 50, 2900). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Dalet, .MemFinal],
    [.Zayin, .He],
    [.He, .Het, .Resh, .Bet],
    [.Nun, .Het, .Resh, .Bet, .Vav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 50 ∧ verseTotal .Hebrew v0_65 = 2900 := ⟨rfl, rfl⟩

/-- 2 Kings 3:24 (Pym 64, 3170). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Vav],
    [.Bet, .He],
    [.Vav, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 64 ∧ verseTotal .Hebrew v0_66 = 3170 := ⟨rfl, rfl⟩

/-- 2 Kings 3:25 (Pym 105, 5132). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Yod, .He, .Resh, .Samekh, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Lamed, .Qof, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Bet, .Nun, .Vav],
    [.Vav, .Mem, .Lamed, .Alef, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Samekh, .Tav, .Mem, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Tet, .Vav, .Bet],
    [.Yod, .Pe, .Yod, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Alef, .Bet, .Nun, .Yod, .He],
    [.Bet, .Qof, .Yod, .Resh],
    [.Het, .Resh, .Shin, .Tav],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.He, .Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav, .He]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 105 ∧ verseTotal .Hebrew v0_67 = 5132 := ⟨rfl, rfl⟩

/-- 2 Kings 3:26 (Pym 72, 3544). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof],
    [.Mem, .Mem, .Nun, .Vav],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Vav, .Tav, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet],
    [.Lamed, .He, .Bet, .Qof, .Yod, .Ayin],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 72 ∧ verseTotal .Hebrew v0_68 = 3544 := ⟨rfl, rfl⟩

/-- 2 Kings 3:27 (Pym 78, 4569). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .He, .Vav],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .Tsadi, .PeFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 78 ∧ verseTotal .Hebrew v0_69 = 4569 := ⟨rfl, rfl⟩

/-- 2 Kings 4:1 (Pym 100, 6730). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Mem, .Nun, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Tsadi, .Ayin, .Qof, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Yod, .Shin, .Yod],
    [.Mem, .Tav],
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.He, .Yod, .He],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .Shin, .He],
    [.Bet, .Alef],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Yod, .Lamed, .Dalet, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 100 ∧ verseTotal .Hebrew v0_70 = 6730 := ⟨rfl, rfl⟩

/-- 2 Kings 4:2 (Pym 71, 4644). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.He, .Gimel, .Yod, .Dalet, .Yod],
    [.Lamed, .Yod],
    [.Mem, .He],
    [.Yod, .Shin],
    [.Lamed, .Kaf, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Kaf, .Lamed],
    [.Bet, .Bet, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Samekh, .Vav, .KafFinal],
    [.Shin, .Mem, .NunFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 71 ∧ verseTotal .Hebrew v0_71 = 4644 := ⟨rfl, rfl⟩

/-- 2 Kings 4:3 (Pym 50, 2918). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Yod],
    [.Shin, .Alef, .Lamed, .Yod],
    [.Lamed, .KafFinal],
    [.Kaf, .Lamed, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Het, .Vav, .TsadiFinal],
    [.Mem, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Kaf, .Nun, .Kaf, .Yod],
    [.Kaf, .Lamed, .Yod, .MemFinal],
    [.Resh, .Qof, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Ayin, .Yod, .Tet, .Yod]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 50 ∧ verseTotal .Hebrew v0_72 = 2918 := ⟨rfl, rfl⟩

/-- 2 Kings 4:4 (Pym 53, 3311). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Tav],
    [.Vav, .Samekh, .Gimel, .Resh, .Tav],
    [.He, .Dalet, .Lamed, .Tav],
    [.Bet, .Ayin, .Dalet, .KafFinal],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Qof, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .He, .Mem, .Lamed, .Alef],
    [.Tav, .Samekh, .Yod, .Ayin, .Yod]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 53 ∧ verseTotal .Hebrew v0_73 = 3311 := ⟨rfl, rfl⟩

/-- 2 Kings 4:5 (Pym 49, 3387). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Mem, .Alef, .Tav, .Vav],
    [.Vav, .Tav, .Samekh, .Gimel, .Resh],
    [.He, .Dalet, .Lamed, .Tav],
    [.Bet, .Ayin, .Dalet, .He],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Bet, .Nun, .Yod, .He],
    [.He, .MemFinal],
    [.Mem, .Gimel, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Yod, .Tsadi, .Qof, .Tav]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 49 ∧ verseTotal .Hebrew v0_74 = 3387 := ⟨rfl, rfl⟩

/-- 2 Kings 4:6 (Pym 65, 2895). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Mem, .Lamed, .Alef, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .He],
    [.He, .Gimel, .Yod, .Shin, .He],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Lamed, .Yod],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Shin, .Mem, .NunFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 65 ∧ verseTotal .Hebrew v0_75 = 2895 := ⟨rfl, rfl⟩

/-- 2 Kings 4:7 (Pym 65, 5399). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Yod],
    [.Mem, .Kaf, .Resh, .Yod],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .NunFinal],
    [.Vav, .Shin, .Lamed, .Mem, .Yod],
    [.Alef, .Tav],
    [.Nun, .Shin, .Yod, .Kaf, .Yod],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Kaf, .Yod],
    [.Tav, .Het, .Yod, .Yod],
    [.Bet, .Nun, .Vav, .Tav, .Resh]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 65 ∧ verseTotal .Hebrew v0_76 = 5399 := ⟨rfl, rfl⟩

/-- 2 Kings 4:8 (Pym 73, 3743). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Shin, .Vav, .Nun, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Tav, .Het, .Zayin, .Qof],
    [.Bet, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Yod, .Samekh, .Resh],
    [.Shin, .Mem, .He],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 73 ∧ verseTotal .Hebrew v0_77 = 3743 := ⟨rfl, rfl⟩

/-- 2 Kings 4:9 (Pym 50, 3340). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin, .He],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.He, .Vav, .Alef],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 50 ∧ verseTotal .Hebrew v0_78 = 3340 := ⟨rfl, rfl⟩

/-- 2 Kings 4:10 (Pym 64, 3839). -/
def v0_79 : VerseOf .Hebrew := [
    [.Nun, .Ayin, .Shin, .He],
    [.Nun, .Alef],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Qof, .Yod, .Resh],
    [.Qof, .Tet, .Nun, .He],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Tet, .He],
    [.Vav, .Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .Kaf, .Samekh, .Alef],
    [.Vav, .Mem, .Nun, .Vav, .Resh, .He],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Shin, .Mem, .He]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 64 ∧ verseTotal .Hebrew v0_79 = 3839 := ⟨rfl, rfl⟩

/-- 2 Kings 4:11 (Pym 34, 1566). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Shin, .Mem, .He]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 34 ∧ verseTotal .Hebrew v0_80 = 1566 := ⟨rfl, rfl⟩

/-- 2 Kings 4:12 (Pym 46, 3240). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Het, .Zayin, .Yod],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Shin, .Vav, .Nun, .Mem, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 46 ∧ verseTotal .Hebrew v0_81 = 3240 := ⟨rfl, rfl⟩

/-- 2 Kings 4:13 (Pym 95, 6738). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Mem, .Resh],
    [.Nun, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Nun, .He],
    [.Het, .Resh, .Dalet, .Tav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Het, .Resh, .Dalet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Mem, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.He, .Yod, .Shin],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Resh],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Shin, .Bet, .Tav]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 95 ∧ verseTotal .Hebrew v0_82 = 6738 := ⟨rfl, rfl⟩

/-- 2 Kings 4:14 (Pym 43, 2104). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Vav, .Mem, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Yod, .Het, .Zayin, .Yod],
    [.Alef, .Bet, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Vav, .Alef, .Yod, .Shin, .He],
    [.Zayin, .Qof, .NunFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 43 ∧ verseTotal .Hebrew v0_83 = 2104 := ⟨rfl, rfl⟩

/-- 2 Kings 4:15 (Pym 26, 1955). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef],
    [.Lamed, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Bet, .Pe, .Tav, .Het]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 26 ∧ verseTotal .Hebrew v0_84 = 1955 := ⟨rfl, rfl⟩

/-- 2 Kings 4:16 (Pym 60, 4325). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.He, .Zayin, .He],
    [.Kaf, .Ayin, .Tav],
    [.Het, .Yod, .He],
    [.Alef, .Tav, .Yod],
    [.Het, .Bet, .Qof, .Tav],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Kaf, .Zayin, .Bet],
    [.Bet, .Shin, .Pe, .Het, .Tav, .KafFinal]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 60 ∧ verseTotal .Hebrew v0_85 = 4325 := ⟨rfl, rfl⟩

/-- 2 Kings 4:17 (Pym 43, 3258). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.He, .Zayin, .He],
    [.Kaf, .Ayin, .Tav],
    [.Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 43 ∧ verseTotal .Hebrew v0_86 = 3258 := ⟨rfl, rfl⟩

/-- 2 Kings 4:18 (Pym 35, 827). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Qof, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 35 ∧ verseTotal .Hebrew v0_87 = 827 := ⟨rfl, rfl⟩

/-- 2 Kings 4:19 (Pym 39, 2332). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Shin, .Alef, .He, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Vav]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 39 ∧ verseTotal .Hebrew v0_88 = 2332 := ⟨rfl, rfl⟩

/-- 2 Kings 4:20 (Pym 41, 1981). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .He, .Vav],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .He],
    [.Ayin, .Dalet],
    [.He, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 41 ∧ verseTotal .Hebrew v0_89 = 1981 := ⟨rfl, rfl⟩

/-- 2 Kings 4:21 (Pym 38, 3444). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Lamed],
    [.Vav, .Tav, .Shin, .Kaf, .Bet, .He, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .Tav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Tav, .Samekh, .Gimel, .Resh],
    [.Bet, .Ayin, .Dalet, .Vav],
    [.Vav, .Tav, .Tsadi, .Alef]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 38 ∧ verseTotal .Hebrew v0_90 = 3444 := ⟨rfl, rfl⟩

/-- 2 Kings 4:22 (Pym 68, 4994). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Het, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Alef, .Het, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.He, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Vav, .Tsadi, .He],
    [.Ayin, .Dalet],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Vav, .Bet, .He]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 68 ∧ verseTotal .Hebrew v0_91 = 4994 := ⟨rfl, rfl⟩

/-- 2 Kings 4:23 (Pym 45, 3466). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Tav, .Yod],
    [.He, .Lamed, .Kaf, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Dalet, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 45 ∧ verseTotal .Hebrew v0_92 = 3466 := ⟨rfl, rfl⟩

/-- 2 Kings 4:24 (Pym 50, 4150). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Bet, .Shin],
    [.He, .Alef, .Tav, .Vav, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Ayin, .Resh, .He],
    [.Nun, .He, .Gimel],
    [.Vav, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Lamed, .Resh, .Kaf, .Bet],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 50 ∧ verseTotal .Hebrew v0_93 = 4150 := ⟨rfl, rfl⟩

/-- 2 Kings 4:25 (Pym 83, 4963). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Yod, .Het, .Zayin, .Yod],
    [.Nun, .Ayin, .Resh, .Vav],
    [.He, .Nun, .He],
    [.He, .Shin, .Vav, .Nun, .Mem, .Yod, .Tav],
    [.He, .Lamed, .Zayin]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 83 ∧ verseTotal .Hebrew v0_94 = 4963 := ⟨rfl, rfl⟩

/-- 2 Kings 4:26 (Pym 55, 4491). -/
def v0_95 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Resh, .Vav, .TsadiFinal],
    [.Nun, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef, .Yod, .Shin, .KafFinal],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Yod, .Lamed, .Dalet],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 55 ∧ verseTotal .Hebrew v0_95 = 4491 := ⟨rfl, rfl⟩

/-- 2 Kings 4:27 (Pym 99, 4491). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .He, .Resh],
    [.Vav, .Tav, .Het, .Zayin, .Qof],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Gimel, .Yod, .Het, .Zayin, .Yod],
    [.Lamed, .He, .Dalet, .Pe, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Resh, .Pe, .He],
    [.Lamed, .He],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Shin, .He],
    [.Mem, .Resh, .He],
    [.Lamed, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Yod]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 99 ∧ verseTotal .Hebrew v0_96 = 4491 := ⟨rfl, rfl⟩

/-- 2 Kings 4:28 (Pym 37, 3815). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Lamed, .He],
    [.Alef, .Tav, .Yod]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 37 ∧ verseTotal .Hebrew v0_97 = 3815 := ⟨rfl, rfl⟩

/-- 2 Kings 4:29 (Pym 89, 7100). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Gimel, .Yod, .Het, .Zayin, .Yod],
    [.Het, .Gimel, .Resh],
    [.Mem, .Tav, .Nun, .Yod, .KafFinal],
    [.Vav, .Qof, .Het],
    [.Mem, .Shin, .Ayin, .Nun, .Tav, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Resh, .Kaf, .Nun, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Nun, .Nun, .Vav],
    [.Vav, .Shin, .Mem, .Tav],
    [.Mem, .Shin, .Ayin, .Nun, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Nun, .Ayin, .Resh]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 89 ∧ verseTotal .Hebrew v0_98 = 7100 := ⟨rfl, rfl⟩

/-- 2 Kings 4:30 (Pym 44, 2118). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.He, .Nun, .Ayin, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .MemFinal],
    [.Alef, .Ayin, .Zayin, .Bet, .KafFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .He]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 44 ∧ verseTotal .Hebrew v0_99 = 2118 := ⟨rfl, rfl⟩

/-- 2 Kings 4:31 (Pym 79, 5326). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Het, .Zayin, .Yod],
    [.Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Ayin, .Nun, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Vav, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Shin, .Bet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.He, .Qof, .Yod, .TsadiFinal],
    [.He, .Nun, .Ayin, .Resh]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 79 ∧ verseTotal .Hebrew v0_100 = 5326 := ⟨rfl, rfl⟩

/-- 2 Kings 4:32 (Pym 34, 2600). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .He, .Nun, .He],
    [.He, .Nun, .Ayin, .Resh],
    [.Mem, .Tav],
    [.Mem, .Shin, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .Tav, .Vav]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 34 ∧ verseTotal .Hebrew v0_101 = 2600 := ⟨rfl, rfl⟩

/-- 2 Kings 4:33 (Pym 33, 1831). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Samekh, .Gimel, .Resh],
    [.He, .Dalet, .Lamed, .Tav],
    [.Bet, .Ayin, .Dalet],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 33 ∧ verseTotal .Hebrew v0_102 = 1831 := ⟨rfl, rfl⟩

/-- 2 Kings 4:34 (Pym 70, 2932). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Pe, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Yod, .Vav],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Kaf, .Pe, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Pe, .Vav],
    [.Vav, .Yod, .Gimel, .He, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Het, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.He, .Yod, .Lamed, .Dalet]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 70 ∧ verseTotal .Hebrew v0_103 = 2932 := ⟨rfl, rfl⟩

/-- 2 Kings 4:35 (Pym 74, 4714). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Tav],
    [.He, .Nun, .He],
    [.Vav, .Alef, .Het, .Tav],
    [.He, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Gimel, .He, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Zayin, .Vav, .Resh, .Resh],
    [.He, .Nun, .Ayin, .Resh],
    [.Ayin, .Dalet],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Qof, .Het],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 74 ∧ verseTotal .Hebrew v0_104 = 4714 := ⟨rfl, rfl⟩

/-- 2 Kings 4:36 (Pym 58, 3617). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Gimel, .Yod, .Het, .Zayin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.He, .Shin, .Nun, .Mem, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .He],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Yod],
    [.Bet, .Nun, .KafFinal]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 58 ∧ verseTotal .Hebrew v0_105 = 3617 := ⟨rfl, rfl⟩

/-- 2 Kings 4:37 (Pym 38, 4352). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Tav, .Shin, .Tav, .Het, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Tav, .Shin, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .He],
    [.Vav, .Tav, .Tsadi, .Alef]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 38 ∧ verseTotal .Hebrew v0_106 = 4352 := ⟨rfl, rfl⟩

/-- 2 Kings 4:38 (Pym 86, 4435). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Shin, .Bet],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed, .He],
    [.Vav, .He, .Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Ayin, .Resh, .Vav],
    [.Shin, .Pe, .Tav],
    [.He, .Samekh, .Yod, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Bet, .Shin, .Lamed],
    [.Nun, .Zayin, .Yod, .Dalet],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 86 ∧ verseTotal .Hebrew v0_107 = 4435 := ⟨rfl, rfl⟩

/-- 2 Kings 4:39 (Pym 81, 3841). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Het, .Dalet],
    [.Alef, .Lamed],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Lamed, .Qof, .Tet],
    [.Alef, .Resh, .Tav],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Gimel, .Pe, .NunFinal],
    [.Shin, .Dalet, .He],
    [.Vav, .Yod, .Lamed, .Qof, .Tet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Pe, .Qof, .Ayin, .Tav],
    [.Shin, .Dalet, .He],
    [.Mem, .Lamed, .Alef],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Pe, .Lamed, .Het],
    [.Alef, .Lamed],
    [.Samekh, .Yod, .Resh],
    [.He, .Nun, .Zayin, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 81 ∧ verseTotal .Hebrew v0_108 = 3841 := ⟨rfl, rfl⟩

/-- 2 Kings 4:40 (Pym 72, 2877). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Qof, .Vav],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Mem, .He, .Nun, .Zayin, .Yod, .Dalet],
    [.Vav, .He, .Mem, .He],
    [.Tsadi, .Ayin, .Qof, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Vav, .Tav],
    [.Bet, .Samekh, .Yod, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 72 ∧ verseTotal .Hebrew v0_109 = 2877 := ⟨rfl, rfl⟩

/-- 2 Kings 4:41 (Pym 54, 2662). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Vav, .Qof, .Het, .Vav],
    [.Qof, .Mem, .Het],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Samekh, .Yod, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Qof],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Resh, .Ayin],
    [.Bet, .Samekh, .Yod, .Resh]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 54 ∧ verseTotal .Hebrew v0_110 = 2662 := ⟨rfl, rfl⟩

/-- 2 Kings 4:42 (Pym 77, 4716). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Bet, .Alef],
    [.Mem, .Bet, .Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Kaf, .Vav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Lamed],
    [.Bet, .Tsadi, .Qof, .Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tav, .NunFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 77 ∧ verseTotal .Hebrew v0_111 = 4716 := ⟨rfl, rfl⟩

/-- 2 Kings 4:43 (Pym 62, 4148). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .Resh, .Tav, .Vav],
    [.Mem, .He],
    [.Alef, .Tav, .NunFinal],
    [.Zayin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Alef, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tav, .NunFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .He, .Vav, .Tav, .Resh]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 62 ∧ verseTotal .Hebrew v0_112 = 4148 := ⟨rfl, rfl⟩

/-- 2 Kings 4:44 (Pym 30, 1634). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Vav, .Tav, .Resh, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 30 ∧ verseTotal .Hebrew v0_113 = 1634 := ⟨rfl, rfl⟩

/-- 2 Kings 5:1 (Pym 82, 4909). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Ayin, .Mem, .NunFinal],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.He, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Nun, .Shin, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Lamed, .Alef, .Resh, .MemFinal],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.He, .Yod, .He],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Mem, .Tsadi, .Resh, .Ayin]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 82 ∧ verseTotal .Hebrew v0_114 = 4909 := ⟨rfl, rfl⟩

/-- 2 Kings 5:2 (Pym 51, 3608). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Ayin, .Resh, .He],
    [.Qof, .Tet, .Nun, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Shin, .Tav],
    [.Nun, .Ayin, .Mem, .NunFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 51 ∧ verseTotal .Hebrew v0_115 = 3608 := ⟨rfl, rfl⟩

/-- 2 Kings 5:3 (Pym 53, 4111). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Resh, .Tav, .He],
    [.Alef, .Het, .Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .Zayin],
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Tav, .Vav],
    [.Mem, .Tsadi, .Resh, .Ayin, .Tav, .Vav]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 53 ∧ verseTotal .Hebrew v0_116 = 4111 := ⟨rfl, rfl⟩

/-- 2 Kings 5:4 (Pym 48, 3190). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Vav, .Kaf, .Zayin, .Alef, .Tav],
    [.Dalet, .Bet, .Resh, .He],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 48 ∧ verseTotal .Hebrew v0_117 = 3190 := ⟨rfl, rfl⟩

/-- 2 Kings 5:5 (Pym 83, 5535). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .KafFinal],
    [.Bet, .Alef],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He],
    [.Samekh, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Ayin, .Shin, .Resh],
    [.Kaf, .Kaf, .Resh, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Shin, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Ayin, .Shin, .Resh],
    [.Het, .Lamed, .Yod, .Pe, .Vav, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 83 ∧ verseTotal .Hebrew v0_118 = 5535 := ⟨rfl, rfl⟩

/-- 2 Kings 5:6 (Pym 75, 5155). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Bet, .Vav, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Mem, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Alef, .Samekh, .Pe, .Tav, .Vav],
    [.Mem, .Tsadi, .Resh, .Ayin, .Tav, .Vav]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 75 ∧ verseTotal .Hebrew v0_119 = 5155 := ⟨rfl, rfl⟩

/-- 2 Kings 5:7 (Pym 106, 6181). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Qof, .Resh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Vav, .Lamed, .He, .Het, .Yod, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tsadi, .Resh, .Ayin, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Alef, .KafFinal],
    [.Dalet, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Tav, .Alef, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 106 ∧ verseTotal .Hebrew v0_120 = 6181 := ⟨rfl, rfl⟩

/-- 2 Kings 5:8 (Pym 95, 5507). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Qof, .Resh, .Ayin, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Yod, .Bet, .Alef],
    [.Nun, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Nun, .Bet, .Yod, .Alef],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 95 ∧ verseTotal .Hebrew v0_121 = 5507 := ⟨rfl, rfl⟩

/-- 2 Kings 5:9 (Pym 37, 2075). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Nun, .Ayin, .Mem, .NunFinal],
    [.Bet, .Samekh, .Vav, .Samekh, .Vav],
    [.Vav, .Bet, .Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Pe, .Tav, .Het],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Alef, .Lamed, .Yod, .Shin, .Ayin]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 37 ∧ verseTotal .Hebrew v0_122 = 2075 := ⟨rfl, rfl⟩

/-- 2 Kings 5:10 (Pym 58, 3927). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Resh, .Het, .Tsadi, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Shin, .Resh, .KafFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 58 ∧ verseTotal .Hebrew v0_123 = 3927 := ⟨rfl, rfl⟩

/-- 2 Kings 5:11 (Pym 80, 3571). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tsadi, .PeFinal],
    [.Nun, .Ayin, .Mem, .NunFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Yod, .Tsadi, .Vav, .Alef],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Vav, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .He, .Nun, .Yod, .PeFinal],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Vav, .Alef, .Samekh, .PeFinal],
    [.He, .Mem, .Tsadi, .Resh, .Ayin]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 80 ∧ verseTotal .Hebrew v0_124 = 3571 := ⟨rfl, rfl⟩

/-- 2 Kings 5:12 (Pym 64, 3792). -/
def v0_125 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Alef, .Bet, .Nun, .He],
    [.Vav, .Pe, .Resh, .Pe, .Resh],
    [.Nun, .He, .Resh, .Vav, .Tav],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Yod, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Alef],
    [.Alef, .Resh, .Het, .TsadiFinal],
    [.Bet, .He, .MemFinal],
    [.Vav, .Tet, .He, .Resh, .Tav, .Yod],
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Het, .Mem, .He]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 64 ∧ verseTotal .Hebrew v0_125 = 3792 := ⟨rfl, rfl⟩

/-- 2 Kings 5:13 (Pym 75, 3306). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Bet, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Vav, .Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Resh, .Het, .TsadiFinal],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 75 ∧ verseTotal .Hebrew v0_126 = 3306 := ⟨rfl, rfl⟩

/-- 2 Kings 5:14 (Pym 58, 3840). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Vav, .Yod, .Tet, .Bet, .Lamed],
    [.Bet, .Yod, .Resh, .Dalet, .NunFinal],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Shin, .Resh, .Vav],
    [.Kaf, .Bet, .Shin, .Resh],
    [.Nun, .Ayin, .Resh],
    [.Qof, .Tet, .NunFinal],
    [.Vav, .Yod, .Tet, .He, .Resh]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 58 ∧ verseTotal .Hebrew v0_127 = 3840 := ⟨rfl, rfl⟩

/-- 2 Kings 5:15 (Pym 101, 4658). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Het, .Nun, .He, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Het],
    [.Nun, .Alef],
    [.Bet, .Resh, .Kaf, .He],
    [.Mem, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 101 ∧ verseTotal .Hebrew v0_128 = 4658 := ⟨rfl, rfl⟩

/-- 2 Kings 5:16 (Pym 45, 2691). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .MemFinal],
    [.Alef, .Qof, .Het],
    [.Vav, .Yod, .Pe, .Tsadi, .Resh],
    [.Bet, .Vav],
    [.Lamed, .Qof, .Het, .Tav],
    [.Vav, .Yod, .Mem, .Alef, .NunFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 45 ∧ verseTotal .Hebrew v0_129 = 2691 := ⟨rfl, rfl⟩

/-- 2 Kings 5:17 (Pym 80, 3258). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Mem, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Nun, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Mem, .Shin, .Alef],
    [.Tsadi, .Mem, .Dalet],
    [.Pe, .Resh, .Dalet, .Yod, .MemFinal],
    [.Alef, .Dalet, .Mem, .He],
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Ayin, .Lamed, .He],
    [.Vav, .Zayin, .Bet, .Het],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 80 ∧ verseTotal .Hebrew v0_130 = 3258 := ⟨rfl, rfl⟩

/-- 2 Kings 5:18 (Pym 110, 7629). -/
def v0_131 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Yod, .Samekh, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Bet, .Vav, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Shin, .Ayin, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Tav],
    [.Resh, .Mem, .NunFinal],
    [.Bet, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Tav],
    [.Resh, .Mem, .NunFinal],
    [.Yod, .Samekh, .Lamed, .Het],
    [.Nun, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 110 ∧ verseTotal .Hebrew v0_131 = 7629 := ⟨rfl, rfl⟩

/-- 2 Kings 5:19 (Pym 29, 2175). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Alef, .Tav, .Vav],
    [.Kaf, .Bet, .Resh, .Tav],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 29 ∧ verseTotal .Hebrew v0_132 = 2175 := ⟨rfl, rfl⟩

/-- 2 Kings 5:20 (Pym 102, 6426). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Yod, .Het, .Zayin, .Yod],
    [.Nun, .Ayin, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Het, .Shin, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Mem, .NunFinal],
    [.He, .Alef, .Resh, .Mem, .Yod],
    [.He, .Zayin, .He],
    [.Mem, .Qof, .Het, .Tav],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Resh, .Tsadi, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Mem, .Alef, .Tav, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 102 ∧ verseTotal .Hebrew v0_133 = 6426 := ⟨rfl, rfl⟩

/-- 2 Kings 5:21 (Pym 63, 3627). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Gimel, .Yod, .Het, .Zayin, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Nun, .Ayin, .Mem, .NunFinal],
    [.Vav, .Yod, .Resh, .Alef, .He],
    [.Nun, .Ayin, .Mem, .NunFinal],
    [.Resh, .TsadiFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 63 ∧ verseTotal .Hebrew v0_134 = 3627 := ⟨rfl, rfl⟩

/-- 2 Kings 5:22 (Pym 91, 5770). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Ayin, .Tav, .He],
    [.Zayin, .He],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Nun, .Yod],
    [.Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Tav, .Nun, .He],
    [.Nun, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Shin, .Tav, .Yod],
    [.Het, .Lamed, .Pe, .Vav, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 91 ∧ verseTotal .Hebrew v0_135 = 5770 := ⟨rfl, rfl⟩

/-- 2 Kings 5:23 (Pym 86, 5677). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Mem, .NunFinal],
    [.He, .Vav, .Alef, .Lamed],
    [.Qof, .Het],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Resh, .TsadiFinal],
    [.Bet, .Vav],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Bet, .Shin, .Nun, .Yod],
    [.Het, .Resh, .Tet, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod],
    [.Het, .Lamed, .Pe, .Vav, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Nun, .Ayin, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 86 ∧ verseTotal .Hebrew v0_136 = 5677 := ⟨rfl, rfl⟩

/-- 2 Kings 5:24 (Pym 45, 2300). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Ayin, .Pe, .Lamed],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 45 ∧ verseTotal .Hebrew v0_137 = 2300 := ⟨rfl, rfl⟩

/-- 2 Kings 5:25 (Pym 60, 1644). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Alef],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Mem, .Alef, .NunFinal],
    [.Gimel, .Het, .Zayin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Nun, .He],
    [.Vav, .Alef, .Nun, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 60 ∧ verseTotal .Hebrew v0_138 = 1644 := ⟨rfl, rfl⟩

/-- 2 Kings 5:26 (Pym 97, 7286). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Lamed, .Bet, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Pe, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Resh, .Kaf, .Bet, .Tav, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .KafFinal],
    [.He, .Ayin, .Tav],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Pe, .Het, .Vav, .Tav]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 97 ∧ verseTotal .Hebrew v0_139 = 7286 := ⟨rfl, rfl⟩

/-- 2 Kings 5:27 (Pym 44, 3061). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Resh, .Ayin, .Tav],
    [.Nun, .Ayin, .Mem, .NunFinal],
    [.Tav, .Dalet, .Bet, .Qof],
    [.Bet, .KafFinal],
    [.Vav, .Bet, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Mem, .Tsadi, .Resh, .Ayin],
    [.Kaf, .Shin, .Lamed, .Gimel]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 44 ∧ verseTotal .Hebrew v0_140 = 3061 := ⟨rfl, rfl⟩

/-- 2 Kings 6:1 (Pym 59, 3121). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Tsadi, .Resh],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 59 ∧ verseTotal .Hebrew v0_141 = 3121 := ⟨rfl, rfl⟩

/-- 2 Kings 6:2 (Pym 59, 4507). -/
def v0_142 : VerseOf .Hebrew := [
    [.Nun, .Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Ayin, .Dalet],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Nun, .Qof, .Het, .He],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Qof, .Vav, .Resh, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Nun, .Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 59 ∧ verseTotal .Hebrew v0_142 = 4507 := ⟨rfl, rfl⟩

/-- 2 Kings 6:3 (Pym 36, 1300). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.He, .Vav, .Alef, .Lamed],
    [.Nun, .Alef],
    [.Vav, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed, .KafFinal]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 36 ∧ verseTotal .Hebrew v0_143 = 1300 := ⟨rfl, rfl⟩

/-- 2 Kings 6:4 (Pym 29, 1253). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Yod, .Resh, .Dalet, .Nun, .He],
    [.Vav, .Yod, .Gimel, .Zayin, .Resh, .Vav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 29 ∧ verseTotal .Hebrew v0_144 = 1253 := ⟨rfl, rfl⟩

/-- 2 Kings 6:5 (Pym 59, 2426). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Alef, .Het, .Dalet],
    [.Mem, .Pe, .Yod, .Lamed],
    [.He, .Qof, .Vav, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Nun, .Pe, .Lamed],
    [.Alef, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 59 ∧ verseTotal .Hebrew v0_145 = 2426 := ⟨rfl, rfl⟩

/-- 2 Kings 6:6 (Pym 57, 3204). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .He],
    [.Nun, .Pe, .Lamed],
    [.Vav, .Yod, .Resh, .Alef, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .Qof, .Tsadi, .Bet],
    [.Ayin, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Shin, .Mem, .He],
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.He, .Bet, .Resh, .Zayin, .Lamed]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 57 ∧ verseTotal .Hebrew v0_146 = 3204 := ⟨rfl, rfl⟩

/-- 2 Kings 6:7 (Pym 24, 1061). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Resh, .MemFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Het, .He, .Vav]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 24 ∧ verseTotal .Hebrew v0_147 = 1061 := ⟨rfl, rfl⟩

/-- 2 Kings 6:8 (Pym 56, 2990). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.He, .Yod, .He],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Pe, .Lamed, .Nun, .Yod],
    [.Alef, .Lamed, .Mem, .Nun, .Yod],
    [.Tav, .Het, .Nun, .Tav, .Yod]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 56 ∧ verseTotal .Hebrew v0_148 = 2990 := ⟨rfl, rfl⟩

/-- 2 Kings 6:9 (Pym 56, 3873). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Shin, .Mem, .Resh],
    [.Mem, .Ayin, .Bet, .Resh],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Alef, .Resh, .MemFinal],
    [.Nun, .Het, .Tav, .Yod, .MemFinal]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 56 ∧ verseTotal .Hebrew v0_149 = 3873 := ⟨rfl, rfl⟩

/-- 2 Kings 6:10 (Pym 63, 4788). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Zayin, .He, .Yod, .Resh, .He],
    [.Vav, .Nun, .Shin, .Mem, .Resh],
    [.Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Het, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 63 ∧ verseTotal .Hebrew v0_150 = 4788 := ⟨rfl, rfl⟩

/-- 2 Kings 6:11 (Pym 72, 3463). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Resh],
    [.Lamed, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Yod],
    [.Mem, .Yod],
    [.Mem, .Shin, .Lamed, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 72 ∧ verseTotal .Hebrew v0_151 = 3463 := ⟨rfl, rfl⟩

/-- 2 Kings 6:12 (Pym 83, 5205). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Dalet],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Lamed, .Vav, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Bet, .Het, .Dalet, .Resh],
    [.Mem, .Shin, .Kaf, .Bet, .KafFinal]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 83 ∧ verseTotal .Hebrew v0_152 = 5205 := ⟨rfl, rfl⟩

/-- 2 Kings 6:13 (Pym 47, 1891). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Yod, .Kaf, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Vav, .Alef, .Qof, .Het, .He, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Bet, .Dalet, .Tav, .NunFinal]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 47 ∧ verseTotal .Hebrew v0_153 = 1891 := ⟨rfl, rfl⟩

/-- 2 Kings 6:14 (Pym 44, 1870). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Mem, .He],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Vav, .Het, .Yod, .Lamed],
    [.Kaf, .Bet, .Dalet],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Qof, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 44 ∧ verseTotal .Hebrew v0_154 = 1870 := ⟨rfl, rfl⟩

/-- 2 Kings 6:15 (Pym 79, 4398). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Het, .Yod, .Lamed],
    [.Samekh, .Vav, .Bet, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Yod, .Kaf, .He],
    [.Nun, .Ayin, .Shin, .He]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 79 ∧ verseTotal .Hebrew v0_155 = 4398 := ⟨rfl, rfl⟩

/-- 2 Kings 6:16 (Pym 32, 3127). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Nun, .Vav],
    [.Mem, .Alef, .Shin, .Resh],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 32 ∧ verseTotal .Hebrew v0_156 = 3127 := ⟨rfl, rfl⟩

/-- 2 Kings 6:17 (Pym 91, 5508). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Qof, .Het],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .He],
    [.Vav, .Yod, .Pe, .Qof, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.He, .He, .Resh],
    [.Mem, .Lamed, .Alef],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Alef, .Shin],
    [.Samekh, .Bet, .Yod, .Bet, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 91 ∧ verseTotal .Hebrew v0_157 = 5508 := ⟨rfl, rfl⟩

/-- 2 Kings 6:18 (Pym 71, 3521). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .KafFinal],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .Zayin, .He],
    [.Bet, .Samekh, .Nun, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Samekh, .Nun, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 71 ∧ verseTotal .Hebrew v0_158 = 3521 := ⟨rfl, rfl⟩

/-- 2 Kings 6:19 (Pym 78, 4984). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.Zayin, .He],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Zayin, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Vav, .Alef, .Vav, .Lamed, .Yod, .Kaf, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Qof, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Shin, .Mem, .Resh, .Vav, .Nun, .He]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 78 ∧ verseTotal .Hebrew v0_159 = 4984 := ⟨rfl, rfl⟩

/-- 2 Kings 6:20 (Pym 79, 4501). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Alef, .MemFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Qof, .Het],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Lamed, .He],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Yod, .Pe, .Qof, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 79 ∧ verseTotal .Hebrew v0_160 = 4501 := ⟨rfl, rfl⟩

/-- 2 Kings 6:21 (Pym 39, 2474). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Kaf, .Resh, .Alef, .Tav, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.He, .Alef, .Kaf, .He],
    [.Alef, .Kaf, .He],
    [.Alef, .Bet, .Yod]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 39 ∧ verseTotal .Hebrew v0_161 = 2474 := ⟨rfl, rfl⟩

/-- 2 Kings 6:22 (Pym 75, 5209). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .He],
    [.He, .Alef, .Shin, .Resh],
    [.Shin, .Bet, .Yod, .Tav],
    [.Bet, .Het, .Resh, .Bet, .KafFinal],
    [.Vav, .Bet, .Qof, .Shin, .Tav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Mem, .Kaf, .He],
    [.Shin, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 75 ∧ verseTotal .Hebrew v0_162 = 5209 := ⟨rfl, rfl⟩

/-- 2 Kings 6:23 (Pym 77, 3405). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .He],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Resh, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 77 ∧ verseTotal .Hebrew v0_163 = 3405 := ⟨rfl, rfl⟩

/-- 2 Kings 6:24 (Pym 50, 2602). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Nun, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 50 ∧ verseTotal .Hebrew v0_164 = 2602 := ⟨rfl, rfl⟩

/-- 2 Kings 6:25 (Pym 74, 4551). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .Tav],
    [.Resh, .Alef, .Shin],
    [.Het, .Mem, .Vav, .Resh],
    [.Bet, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Resh, .Bet, .Ayin],
    [.He, .Qof, .Bet],
    [.Het, .Resh, .Yod],
    [.Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 74 ∧ verseTotal .Hebrew v0_165 = 4551 := ⟨rfl, rfl⟩

/-- 2 Kings 6:26 (Pym 51, 2543). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .He],
    [.Vav, .Alef, .Shin, .He],
    [.Tsadi, .Ayin, .Qof, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 51 ∧ verseTotal .Hebrew v0_166 = 2543 := ⟨rfl, rfl⟩

/-- 2 Kings 6:27 (Pym 41, 1795). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Shin, .Ayin, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Alef, .Vav, .Shin, .Yod, .Ayin, .KafFinal],
    [.He, .Mem, .NunFinal],
    [.He, .Gimel, .Resh, .NunFinal],
    [.Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Qof, .Bet]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 41 ∧ verseTotal .Hebrew v0_167 = 1795 := ⟨rfl, rfl⟩

/-- 2 Kings 6:28 (Pym 67, 4115). -/
def v0_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed, .Yod],
    [.Tav, .Nun, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Vav, .Nun, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Nun, .Alef, .Kaf, .Lamed],
    [.Mem, .Het, .Resh]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 67 ∧ verseTotal .Hebrew v0_168 = 4115 := ⟨rfl, rfl⟩

/-- 2 Kings 6:29 (Pym 58, 3505). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Shin, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Vav, .Nun, .Alef, .Kaf, .Lamed, .He, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Alef, .Het, .Resh],
    [.Tav, .Nun, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Vav, .Nun, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Vav, .Tav, .Het, .Bet, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .He]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 58 ∧ verseTotal .Hebrew v0_169 = 3505 := ⟨rfl, rfl⟩

/-- 2 Kings 6:30 (Pym 71, 4607). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.He, .Shin, .Qof],
    [.Ayin, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Mem, .Bet, .Yod, .Tav]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 71 ∧ verseTotal .Hebrew v0_170 = 4607 := ⟨rfl, rfl⟩

/-- 2 Kings 6:31 (Pym 52, 2675). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .He],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Resh, .Alef, .Shin],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .Tet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 52 ∧ verseTotal .Hebrew v0_171 = 2675 := ⟨rfl, rfl⟩

/-- 2 Kings 6:32 (Pym 159, 9747). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Yod, .Shin, .Bet],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Bet, .Alef],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Bet, .NunFinal],
    [.He, .Mem, .Resh, .Tsadi, .Het],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Samekh, .Yod, .Resh],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Resh, .Alef, .Vav],
    [.Kaf, .Bet, .Alef],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Samekh, .Gimel, .Resh, .Vav],
    [.He, .Dalet, .Lamed, .Tav],
    [.Vav, .Lamed, .Het, .Tsadi, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Dalet, .Lamed, .Tav],
    [.He, .Lamed, .Vav, .Alef],
    [.Qof, .Vav, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 159 ∧ verseTotal .Hebrew v0_172 = 9747 := ⟨rfl, rfl⟩

/-- 2 Kings 6:33 (Pym 65, 2663). -/
def v0_173 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Zayin, .Alef, .Tav],
    [.He, .Resh, .Ayin, .He],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .He],
    [.Alef, .Vav, .Het, .Yod, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 65 ∧ verseTotal .Hebrew v0_173 = 2663 := ⟨rfl, rfl⟩

/-- 2 Kings 7:1 (Pym 70, 6071). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Ayin, .Tav],
    [.Mem, .Het, .Resh],
    [.Samekh, .Alef, .He],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Shin, .Qof, .Lamed],
    [.Vav, .Samekh, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Qof, .Lamed],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 70 ∧ verseTotal .Hebrew v0_174 = 6071 := ⟨rfl, rfl⟩

/-- 2 Kings 7:2 (Pym 101, 6350). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Nun, .Shin, .Ayin, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Alef, .Resh, .Bet, .Vav, .Tav],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Yod, .He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Kaf, .He],
    [.Resh, .Alef, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Mem, .Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 101 ∧ verseTotal .Hebrew v0_175 = 6350 := ⟨rfl, rfl⟩

/-- 2 Kings 7:3 (Pym 62, 4282). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Mem, .Tsadi, .Resh, .Ayin, .Yod, .MemFinal],
    [.Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Mem, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Pe, .He],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Nun, .Vav]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 62 ∧ verseTotal .Hebrew v0_176 = 4282 := ⟨rfl, rfl⟩

/-- 2 Kings 7:4 (Pym 92, 5437). -/
def v0_177 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Resh, .Nun, .Vav],
    [.Nun, .Bet, .Vav, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Resh, .Ayin, .Bet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Mem, .Tav, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Shin, .Bet, .Nun, .Vav],
    [.Pe, .He],
    [.Vav, .Mem, .Tav, .Nun, .Vav],
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .He],
    [.Alef, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Het, .Yod, .Nun, .Vav],
    [.Nun, .Het, .Yod, .He],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Mem, .Yod, .Tav, .Nun, .Vav],
    [.Vav, .Mem, .Tav, .Nun, .Vav]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 92 ∧ verseTotal .Hebrew v0_177 = 5437 := ⟨rfl, rfl⟩

/-- 2 Kings 7:5 (Pym 52, 2430). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Bet, .Nun, .Shin, .PeFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.Mem, .Het, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .MemFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 52 ∧ verseTotal .Hebrew v0_178 = 2430 := ⟨rfl, rfl⟩

/-- 2 Kings 7:6 (Pym 107, 6151). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Shin, .Mem, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Resh, .Kaf, .Bet],
    [.Qof, .Vav, .Lamed],
    [.Samekh, .Vav, .Samekh],
    [.Qof, .Vav, .Lamed],
    [.Het, .Yod, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Shin, .Kaf, .Resh],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Het, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 107 ∧ verseTotal .Hebrew v0_179 = 6151 := ⟨rfl, rfl⟩

/-- 2 Kings 7:7 (Pym 71, 3907). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Yod, .Nun, .Vav, .Samekh, .Vav],
    [.Bet, .Nun, .Shin, .PeFinal],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Resh, .Yod, .He, .MemFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .Alef],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Pe, .Shin, .MemFinal]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 71 ∧ verseTotal .Hebrew v0_180 = 3907 := ⟨rfl, rfl⟩

/-- 2 Kings 7:8 (Pym 119, 4460). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Mem, .Tsadi, .Resh, .Ayin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Tet, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Alef, .Het, .Resh],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Tet, .Mem, .Nun, .Vav]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 119 ∧ verseTotal .Hebrew v0_181 = 4460 := ⟨rfl, rfl⟩

/-- 2 Kings 7:9 (Pym 106, 4893). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Shin, .Resh, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Het, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Kaf, .Yod, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Alef, .Vav, .Resh],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Mem, .Tsadi, .Alef, .Nun, .Vav],
    [.Ayin, .Vav, .Vav, .NunFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Bet, .Alef, .He],
    [.Vav, .Nun, .Gimel, .Yod, .Dalet, .He],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 106 ∧ verseTotal .Hebrew v0_182 = 4893 := ⟨rfl, rfl⟩

/-- 2 Kings 7:10 (Pym 100, 4682). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Samekh, .Vav, .Samekh],
    [.Alef, .Samekh, .Vav, .Resh],
    [.Vav, .He, .Het, .Mem, .Vav, .Resh],
    [.Alef, .Samekh, .Vav, .Resh],
    [.Vav, .Alef, .He, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Mem, .He]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 100 ∧ verseTotal .Hebrew v0_183 = 4682 := ⟨rfl, rfl⟩

/-- 2 Kings 7:11 (Pym 29, 1673). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Pe, .Nun, .Yod, .Mem, .He]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 29 ∧ verseTotal .Hebrew v0_184 = 1673 := ⟨rfl, rfl⟩

/-- 2 Kings 7:12 (Pym 122, 5811). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Gimel, .Yod, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Resh, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .Bet, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Lamed, .He, .Het, .Bet, .He],
    [.Bet, .He, .Shin, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Nun, .Tav, .Pe, .Shin, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Nun, .Bet, .Alef]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 122 ∧ verseTotal .Hebrew v0_185 = 5811 := ⟨rfl, rfl⟩

/-- 2 Kings 7:13 (Pym 112, 7306). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Nun, .Alef],
    [.Het, .Mem, .Shin, .He],
    [.Mem, .NunFinal],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Resh, .Vav],
    [.Bet, .He],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Resh, .Vav],
    [.Bet, .He],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Mem, .Vav],
    [.Vav, .Nun, .Shin, .Lamed, .Het, .He],
    [.Vav, .Nun, .Resh, .Alef, .He]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 112 ∧ verseTotal .Hebrew v0_186 = 7306 := ⟨rfl, rfl⟩

/-- 2 Kings 7:14 (Pym 47, 2440). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Shin, .Nun, .Yod],
    [.Resh, .Kaf, .Bet],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Het, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Resh, .Alef, .Vav]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 47 ∧ verseTotal .Hebrew v0_187 = 2440 := ⟨rfl, rfl⟩

/-- 2 Kings 7:15 (Pym 81, 3139). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Mem, .Lamed, .Alef, .He],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Resh, .MemFinal],
    [.Bet, .He, .Het, .Pe, .Zayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 81 ∧ verseTotal .Hebrew v0_188 = 3139 := ⟨rfl, rfl⟩

/-- 2 Kings 7:16 (Pym 58, 3838). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Zayin, .Vav],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Samekh, .Alef, .He],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Shin, .Qof, .Lamed],
    [.Vav, .Samekh, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Qof, .Lamed],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 58 ∧ verseTotal .Hebrew v0_189 = 3838 := ⟨rfl, rfl⟩

/-- 2 Kings 7:17 (Pym 87, 7166). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Ayin, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Resh, .Mem, .Samekh, .He, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Mem, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Resh, .Dalet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 87 ∧ verseTotal .Hebrew v0_190 = 7166 := ⟨rfl, rfl⟩

/-- 2 Kings 7:18 (Pym 71, 5549). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Samekh, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Qof, .Lamed],
    [.Vav, .Samekh, .Alef, .He],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Shin, .Qof, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Ayin, .Tav],
    [.Mem, .Het, .Resh],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 71 ∧ verseTotal .Hebrew v0_191 = 5549 := ⟨rfl, rfl⟩

/-- 2 Kings 7:19 (Pym 85, 5155). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Alef, .Resh, .Bet, .Vav, .Tav],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Yod, .He, .Yod, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .KafFinal],
    [.Resh, .Alef, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Mem, .Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 85 ∧ verseTotal .Hebrew v0_192 = 5155 := ⟨rfl, rfl⟩

/-- 2 Kings 7:20 (Pym 28, 2009). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Resh, .Mem, .Samekh, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 28 ∧ verseTotal .Hebrew v0_193 = 2009 := ⟨rfl, rfl⟩

/-- 2 Kings 8:1 (Pym 92, 6451). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Yod, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Vav, .Mem, .Yod],
    [.Vav, .Lamed, .Kaf, .Yod],
    [.Alef, .Tav, .Yod],
    [.Vav, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Gimel, .Vav, .Resh, .Yod],
    [.Bet, .Alef, .Shin, .Resh],
    [.Tav, .Gimel, .Vav, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Ayin, .Bet],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 92 ∧ verseTotal .Hebrew v0_194 = 6451 := ⟨rfl, rfl⟩

/-- 2 Kings 8:2 (Pym 58, 5690). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tav, .Ayin, .Shin],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Bet, .Yod, .Tav, .He],
    [.Vav, .Tav, .Gimel, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 58 ∧ verseTotal .Hebrew v0_195 = 5690 := ⟨rfl, rfl⟩

/-- 2 Kings 8:3 (Pym 59, 4955). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .Tsadi, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Bet],
    [.He, .Alef, .Shin, .He],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Lamed, .Tsadi, .Ayin, .Qof],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .He],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Dalet, .He]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 59 ∧ verseTotal .Hebrew v0_196 = 4955 := ⟨rfl, rfl⟩

/-- 2 Kings 8:4 (Pym 60, 4021). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Het, .Zayin, .Yod],
    [.Nun, .Ayin, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Samekh, .Pe, .Resh, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 60 ∧ verseTotal .Hebrew v0_197 = 4021 := ⟨rfl, rfl⟩

/-- 2 Kings 8:5 (Pym 113, 7580). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Vav, .Alef],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Yod, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Tav],
    [.Vav, .He, .Nun, .He],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Yod, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .He],
    [.Tsadi, .Ayin, .Qof, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .He],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Het, .Zayin, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Zayin, .He],
    [.Bet, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Yod, .He],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 113 ∧ verseTotal .Hebrew v0_198 = 7580 := ⟨rfl, rfl⟩

/-- 2 Kings 8:6 (Pym 88, 7086). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Tav, .Samekh, .Pe, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Ayin, .Zayin, .Bet, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Tav, .He]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 88 ∧ verseTotal .Hebrew v0_199 = 7086 := ⟨rfl, rfl⟩

/-- 2 Kings 8:7 (Pym 54, 2188). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Het, .Lamed, .He],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Nun, .He]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 54 ∧ verseTotal .Hebrew v0_200 = 2188 := ⟨rfl, rfl⟩

/-- 2 Kings 8:8 (Pym 74, 4060). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Het, .Zayin, .He, .Alef, .Lamed],
    [.Qof, .Het],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Dalet, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Vav, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Het, .Yod, .He],
    [.Mem, .Het, .Lamed, .Yod],
    [.Zayin, .He]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 74 ∧ verseTotal .Hebrew v0_201 = 4060 := ⟨rfl, rfl⟩

/-- 2 Kings 8:9 (Pym 105, 4261). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Nun, .Het, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Mem, .Shin, .Alef],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Gimel, .Mem, .Lamed],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Nun, .KafFinal],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Het, .Yod, .He],
    [.Mem, .Het, .Lamed, .Yod],
    [.Zayin, .He]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 105 ∧ verseTotal .Hebrew v0_202 = 4261 := ⟨rfl, rfl⟩

/-- 2 Kings 8:10 (Pym 47, 2713). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Lamed, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Het, .Yod, .He],
    [.Tav, .Het, .Yod, .He],
    [.Vav, .He, .Resh, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 47 ∧ verseTotal .Hebrew v0_203 = 2713 := ⟨rfl, rfl⟩

/-- 2 Kings 8:11 (Pym 32, 1849). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Shin],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 32 ∧ verseTotal .Hebrew v0_204 = 1849 := ⟨rfl, rfl⟩

/-- 2 Kings 8:12 (Pym 104, 8738). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Kaf, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Ayin, .He],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Tav, .Shin, .Lamed, .Het],
    [.Bet, .Alef, .Shin],
    [.Vav, .Bet, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Tav, .He, .Resh, .Gimel],
    [.Vav, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Resh, .Tet, .Shin],
    [.Vav, .He, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.Tav, .Bet, .Qof, .Ayin]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 104 ∧ verseTotal .Hebrew v0_205 = 8738 := ⟨rfl, rfl⟩

/-- 2 Kings 8:13 (Pym 70, 3039). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .He, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.He, .Kaf, .Lamed, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.He, .Resh, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 70 ∧ verseTotal .Hebrew v0_206 = 3039 := ⟨rfl, rfl⟩

/-- 2 Kings 8:14 (Pym 59, 3063). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Het, .Yod, .He],
    [.Tav, .Het, .Yod, .He]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 59 ∧ verseTotal .Hebrew v0_207 = 3063 := ⟨rfl, rfl⟩

/-- 2 Kings 8:15 (Pym 57, 3538). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Qof, .Het],
    [.He, .Mem, .Kaf, .Bet, .Resh],
    [.Vav, .Yod, .Tet, .Bet, .Lamed],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Resh, .Shin],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .He, .Alef, .Lamed],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 57 ∧ verseTotal .Hebrew v0_208 = 3538 := ⟨rfl, rfl⟩

/-- 2 Kings 8:16 (Pym 66, 3556). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Het, .Mem, .Shin],
    [.Lamed, .Yod, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 66 ∧ verseTotal .Hebrew v0_209 = 3556 := ⟨rfl, rfl⟩

/-- 2 Kings 8:17 (Pym 41, 3395). -/
def v0_210 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.He, .Yod, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 41 ∧ verseTotal .Hebrew v0_210 = 3395 := ⟨rfl, rfl⟩

/-- 2 Kings 8:18 (Pym 65, 4319). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Bet, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 65 ∧ verseTotal .Hebrew v0_211 = 4319 := ⟨rfl, rfl⟩

/-- 2 Kings 8:19 (Pym 63, 3718). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Vav],
    [.Nun, .Yod, .Resh],
    [.Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 63 ∧ verseTotal .Hebrew v0_212 = 3718 := ⟨rfl, rfl⟩

/-- 2 Kings 8:20 (Pym 37, 1818). -/
def v0_213 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Pe, .Shin, .Ayin],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .Kaf, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 37 ∧ verseTotal .Hebrew v0_213 = 1818 := ⟨rfl, rfl⟩

/-- 2 Kings 8:21 (Pym 79, 3662). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Tsadi, .Ayin, .Yod, .Resh, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Resh, .Kaf, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Vav, .Alef],
    [.Qof, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.He, .Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Yod, .Nun, .Samekh],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 79 ∧ verseTotal .Hebrew v0_214 = 3662 := ⟨rfl, rfl⟩

/-- 2 Kings 8:22 (Pym 46, 2999). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Shin, .Ayin],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Zayin],
    [.Tav, .Pe, .Shin, .Ayin],
    [.Lamed, .Bet, .Nun, .He],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 46 ∧ verseTotal .Hebrew v0_215 = 2999 := ⟨rfl, rfl⟩

/-- 2 Kings 8:23 (Pym 57, 3506). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 57 ∧ verseTotal .Hebrew v0_216 = 3506 := ⟨rfl, rfl⟩

/-- 2 Kings 8:24 (Pym 54, 3291). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 54 ∧ verseTotal .Hebrew v0_217 = 3291 := ⟨rfl, rfl⟩

/-- 2 Kings 8:25 (Pym 58, 3973). -/
def v0_218 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Yod, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 58 ∧ verseTotal .Hebrew v0_218 = 3973 := ⟨rfl, rfl⟩

/-- 2 Kings 8:26 (Pym 69, 5633). -/
def v0_219 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Nun, .He],
    [.Alef, .Het, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 69 ∧ verseTotal .Hebrew v0_219 = 5633 := ⟨rfl, rfl⟩

/-- 2 Kings 8:27 (Pym 54, 2913). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Het, .Tav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.He, .Vav, .Alef]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 54 ∧ verseTotal .Hebrew v0_220 = 2913 := ⟨rfl, rfl⟩

/-- 2 Kings 8:28 (Pym 58, 3171). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Het, .Zayin, .He, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Bet, .Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Resh, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .MemFinal]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 58 ∧ verseTotal .Hebrew v0_221 = 3171 := ⟨rfl, rfl⟩

/-- 2 Kings 8:29 (Pym 124, 6317). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Tav, .Resh, .Pe, .Alef],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Mem, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .He, .Vav],
    [.Alef, .Resh, .Mem, .Yod, .MemFinal],
    [.Bet, .Resh, .Mem, .He],
    [.Bet, .He, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Tav],
    [.Het, .Zayin, .He, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Resh, .Dalet],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Het, .Lamed, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 124 ∧ verseTotal .Hebrew v0_222 = 6317 := ⟨rfl, rfl⟩

/-- 2 Kings 9:1 (Pym 70, 3538). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Het, .Gimel, .Resh],
    [.Mem, .Tav, .Nun, .Yod, .KafFinal],
    [.Vav, .Qof, .Het],
    [.Pe, .KafFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Lamed, .KafFinal],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 70 ∧ verseTotal .Hebrew v0_223 = 3538 := ⟨rfl, rfl⟩

/-- 2 Kings 9:2 (Pym 65, 4956). -/
def v0_224 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Tav],
    [.Shin, .Mem, .He],
    [.Vav, .Resh, .Alef, .He],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Nun, .Mem, .Shin, .Yod],
    [.Vav, .Bet, .Alef, .Tav],
    [.Vav, .He, .Qof, .Mem, .Tav, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .He, .Bet, .Yod, .Alef, .Tav],
    [.Alef, .Tav, .Vav],
    [.Het, .Dalet, .Resh],
    [.Bet, .Het, .Dalet, .Resh]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 65 ∧ verseTotal .Hebrew v0_224 = 4956 := ⟨rfl, rfl⟩

/-- 2 Kings 9:3 (Pym 74, 6985). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Pe, .KafFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Qof, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Het, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Pe, .Tav, .Het, .Tav],
    [.He, .Dalet, .Lamed, .Tav],
    [.Vav, .Nun, .Samekh, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Kaf, .He]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 74 ∧ verseTotal .Hebrew v0_225 = 6985 := ⟨rfl, rfl⟩

/-- 2 Kings 9:4 (Pym 24, 1531). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 24 ∧ verseTotal .Hebrew v0_226 = 1531 := ⟨rfl, rfl⟩

/-- 2 Kings 9:5 (Pym 67, 3408). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Shin, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Yod],
    [.Mem, .Kaf, .Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Shin, .Resh]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 67 ∧ verseTotal .Hebrew v0_227 = 3408 := ⟨rfl, rfl⟩

/-- 2 Kings 9:6 (Pym 77, 4545). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Yod, .Tsadi, .Qof],
    [.He, .Shin, .Mem, .NunFinal],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Shin, .Het, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 77 ∧ verseTotal .Hebrew v0_228 = 4545 := ⟨rfl, rfl⟩

/-- 2 Kings 9:7 (Pym 62, 2546). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Yod, .Tav, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Vav, .Nun, .Qof, .Mem, .Tav, .Yod],
    [.Dalet, .Mem, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Dalet, .Mem, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 62 ∧ verseTotal .Hebrew v0_229 = 2546 := ⟨rfl, rfl⟩

/-- 2 Kings 9:8 (Pym 49, 3288). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Dalet],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .Alef, .Het, .Alef, .Bet],
    [.Mem, .Shin, .Tav, .Yod, .NunFinal],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .Ayin, .Tsadi, .Vav, .Resh],
    [.Vav, .Ayin, .Zayin, .Vav, .Bet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 49 ∧ verseTotal .Hebrew v0_230 = 3288 := ⟨rfl, rfl⟩

/-- 2 Kings 9:9 (Pym 43, 3445). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Kaf, .Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Vav, .Kaf, .Bet, .Yod, .Tav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .He]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 43 ∧ verseTotal .Hebrew v0_231 = 3445 := ⟨rfl, rfl⟩

/-- 2 Kings 9:10 (Pym 49, 2527). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Bet, .Het, .Lamed, .Qof],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Bet, .Resh],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.He, .Dalet, .Lamed, .Tav],
    [.Vav, .Yod, .Nun, .Samekh]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 49 ∧ verseTotal .Hebrew v0_232 = 2527 := ⟨rfl, rfl⟩

/-- 2 Kings 9:11 (Pym 80, 4366). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Bet, .Alef],
    [.He, .Mem, .Shin, .Gimel, .Ayin],
    [.He, .Zayin, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Alef, .Tav],
    [.Shin, .Yod, .Het, .Vav]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 80 ∧ verseTotal .Hebrew v0_233 = 4366 := ⟨rfl, rfl⟩

/-- 2 Kings 9:12 (Pym 67, 4446). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Qof, .Resh],
    [.He, .Gimel, .Dalet],
    [.Nun, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Vav, .Kaf, .Zayin, .Alef, .Tav],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Het, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 67 ∧ verseTotal .Hebrew v0_234 = 4446 := ⟨rfl, rfl⟩

/-- 2 Kings 9:13 (Pym 64, 4299). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .He, .Resh, .Vav],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Resh, .MemFinal],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Alef]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 64 ∧ verseTotal .Hebrew v0_235 = 4299 := ⟨rfl, rfl⟩

/-- 2 Kings 9:14 (Pym 74, 4976). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Shin, .Resh],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Nun, .Mem, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Vav, .Yod, .Vav, .Resh, .MemFinal],
    [.He, .Yod, .He],
    [.Shin, .Mem, .Resh],
    [.Bet, .Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 74 ∧ verseTotal .Hebrew v0_236 = 4976 := ⟨rfl, rfl⟩

/-- 2 Kings 9:15 (Pym 111, 6220). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Tav, .Resh, .Pe, .Alef],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Mem, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .He, .Vav],
    [.Alef, .Resh, .Mem, .Yod, .MemFinal],
    [.Bet, .He, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Tav],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Alef],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Pe, .Lamed, .Yod, .Tet],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Gimel, .Yod, .Dalet],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 111 ∧ verseTotal .Hebrew v0_237 = 6220 := ⟨rfl, rfl⟩

/-- 2 Kings 9:16 (Pym 60, 3267). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Bet],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Shin, .Kaf, .Bet],
    [.Shin, .Mem, .He],
    [.Vav, .Alef, .Het, .Zayin, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Resh, .Dalet],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .MemFinal]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 60 ∧ verseTotal .Hebrew v0_238 = 3267 := ⟨rfl, rfl⟩

/-- 2 Kings 9:17 (Pym 90, 6278). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Pe, .He],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Gimel, .Dalet, .Lamed],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Pe, .Ayin, .Tav],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Pe, .Ayin, .Tav],
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Qof, .Het],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Shin, .Lamed, .Het],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 90 ∧ verseTotal .Hebrew v0_239 = 6278 := ⟨rfl, rfl⟩

/-- 2 Kings 9:18 (Pym 91, 4284). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Resh, .Kaf, .Bet],
    [.He, .Samekh, .Vav, .Samekh],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Alef],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Samekh, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.He, .Tsadi, .Pe, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 91 ∧ verseTotal .Hebrew v0_240 = 4284 := ⟨rfl, rfl⟩

/-- 2 Kings 9:19 (Pym 67, 3249). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Resh, .Kaf, .Bet],
    [.Samekh, .Vav, .Samekh],
    [.Shin, .Nun, .Yod],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Alef],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Samekh, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 67 ∧ verseTotal .Hebrew v0_241 = 3249 := ⟨rfl, rfl⟩

/-- 2 Kings 9:20 (Pym 59, 2206). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.He, .Tsadi, .Pe, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Ayin, .Dalet],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet],
    [.Vav, .He, .Mem, .Nun, .He, .Gimel],
    [.Kaf, .Mem, .Nun, .He, .Gimel],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Nun, .Mem, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Gimel, .Ayin, .Vav, .NunFinal],
    [.Yod, .Nun, .He, .Gimel]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 59 ∧ verseTotal .Hebrew v0_242 = 2206 := ⟨rfl, rfl⟩

/-- 2 Kings 9:21 (Pym 100, 5342). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Alef, .Samekh, .Resh],
    [.Vav, .Yod, .Alef, .Samekh, .Resh],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Yod, .Shin],
    [.Bet, .Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.Bet, .Het, .Lamed, .Qof, .Tav],
    [.Nun, .Bet, .Vav, .Tav],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 100 ∧ verseTotal .Hebrew v0_243 = 5342 := ⟨rfl, rfl⟩

/-- 2 Kings 9:22 (Pym 72, 3671). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Zayin, .Nun, .Vav, .Nun, .Yod],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Alef, .Mem, .KafFinal],
    [.Vav, .Kaf, .Shin, .Pe, .Yod, .He],
    [.He, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 72 ∧ verseTotal .Hebrew v0_244 = 3671 := ⟨rfl, rfl⟩

/-- 2 Kings 9:23 (Pym 40, 1179). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Mem, .Resh, .Mem, .He],
    [.Alef, .Het, .Zayin, .Yod, .He]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 40 ∧ verseTotal .Hebrew v0_245 = 1179 := ⟨rfl, rfl⟩

/-- 2 Kings 9:24 (Pym 55, 2808). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.Mem, .Lamed, .Alef],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Qof, .Shin, .Tav],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Resh, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Zayin, .Resh, .Ayin, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Het, .Tsadi, .Yod],
    [.Mem, .Lamed, .Bet, .Vav],
    [.Vav, .Yod, .Kaf, .Resh, .Ayin],
    [.Bet, .Resh, .Kaf, .Bet, .Vav]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 55 ∧ verseTotal .Hebrew v0_246 = 2808 := ⟨rfl, rfl⟩

/-- 2 Kings 9:25 (Pym 100, 6636). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Dalet, .Qof, .Resh],
    [.Shin, .Lamed, .Shin, .He],
    [.Shin, .Alef],
    [.He, .Shin, .Lamed, .Kaf, .He, .Vav],
    [.Bet, .Het, .Lamed, .Qof, .Tav],
    [.Shin, .Dalet, .He],
    [.Nun, .Bet, .Vav, .Tav],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Tav],
    [.Resh, .Kaf, .Bet, .Yod, .MemFinal],
    [.Tsadi, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Nun, .Shin, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Alef],
    [.He, .Zayin, .He]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 100 ∧ verseTotal .Hebrew v0_247 = 6636 := ⟨rfl, rfl⟩

/-- 2 Kings 9:26 (Pym 87, 5649). -/
def v0_248 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Yod],
    [.Nun, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Mem, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Mem, .Shin],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Lamed, .Mem, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Bet, .Het, .Lamed, .Qof, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Alef],
    [.He, .Shin, .Lamed, .Kaf, .He, .Vav],
    [.Bet, .Het, .Lamed, .Qof, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 87 ∧ verseTotal .Hebrew v0_248 = 5649 := ⟨rfl, rfl⟩

/-- 2 Kings 9:27 (Pym 98, 5161). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Zayin, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Resh, .Alef, .He],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Gimel, .NunFinal],
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Bet, .Mem, .Ayin, .Lamed, .He],
    [.Gimel, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Yod, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Mem, .Gimel, .Dalet, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .MemFinal]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 98 ∧ verseTotal .Hebrew v0_249 = 5161 := ⟨rfl, rfl⟩

/-- 2 Kings 9:28 (Pym 50, 3600). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Qof, .Bet, .Resh, .Tav, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 50 ∧ verseTotal .Hebrew v0_250 = 3600 := ⟨rfl, rfl⟩

/-- 2 Kings 9:29 (Pym 41, 2698). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Yod, .Vav, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin, .Yod, .He],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 41 ∧ verseTotal .Hebrew v0_251 = 2698 := ⟨rfl, rfl⟩

/-- 2 Kings 9:30 (Pym 63, 4235). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Yod, .He, .Vav, .Alef],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Shin, .Mem, .Ayin, .He],
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Bet, .Pe, .Vav, .KafFinal],
    [.Ayin, .Yod, .Nun, .Yod, .He],
    [.Vav, .Tav, .Yod, .Tet, .Bet],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .He],
    [.Vav, .Tav, .Shin, .Qof, .PeFinal],
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 63 ∧ verseTotal .Hebrew v0_252 = 4235 := ⟨rfl, rfl⟩

/-- 2 Kings 9:31 (Pym 33, 2167). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.Bet, .Alef],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Zayin, .Mem, .Resh, .Yod],
    [.He, .Resh, .Gimel],
    [.Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 33 ∧ verseTotal .Hebrew v0_253 = 2167 := ⟨rfl, rfl⟩

/-- 2 Kings 9:32 (Pym 52, 3335). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Het, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Tav, .Yod],
    [.Mem, .Yod],
    [.Vav, .Yod, .Shin, .Qof, .Yod, .Pe, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 52 ∧ verseTotal .Hebrew v0_254 = 3335 := ⟨rfl, rfl⟩

/-- 2 Kings 9:33 (Pym 46, 2040). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Tet, .He, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Tet, .Vav, .He],
    [.Vav, .Yod, .Zayin],
    [.Mem, .Dalet, .Mem, .He],
    [.Alef, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.Vav, .Alef, .Lamed],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Mem, .Samekh, .Nun, .He]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 46 ∧ verseTotal .Hebrew v0_255 = 2040 := ⟨rfl, rfl⟩

/-- 2 Kings 9:34 (Pym 52, 3388). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Shin, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Qof, .Dalet, .Vav],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Qof, .Bet, .Resh, .Vav, .He],
    [.Kaf, .Yod],
    [.Bet, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Yod, .Alef]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 52 ∧ verseTotal .Hebrew v0_256 = 3388 := ⟨rfl, rfl⟩

/-- 2 Kings 9:35 (Pym 46, 2007). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Qof, .Bet, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed, .Tav],
    [.Vav, .He, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .Pe, .Vav, .Tav],
    [.He, .Yod, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 46 ∧ verseTotal .Hebrew v0_257 = 2007 := ⟨rfl, rfl⟩

/-- 2 Kings 9:36 (Pym 86, 4330). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.He, .Tav, .Shin, .Bet, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Het, .Lamed, .Qof],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 86 ∧ verseTotal .Hebrew v0_258 = 4330 := ⟨rfl, rfl⟩

/-- 2 Kings 9:37 (Pym 54, 3326). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav],
    [.Nun, .Bet, .Lamed, .Tav],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Kaf, .Dalet, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Het, .Lamed, .Qof],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 54 ∧ verseTotal .Hebrew v0_259 = 3326 := ⟨rfl, rfl⟩

/-- 2 Kings 10:1 (Pym 79, 4507). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Het, .Alef, .Bet],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Yod, .He, .Vav, .Alef],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Alef, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 79 ∧ verseTotal .Hebrew v0_260 = 4507 := ⟨rfl, rfl⟩

/-- 2 Kings 10:2 (Pym 62, 3581). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Bet, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Vav, .He, .Nun, .Shin, .Qof]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 62 ∧ verseTotal .Hebrew v0_261 = 3581 := ⟨rfl, rfl⟩

/-- 2 Kings 10:3 (Pym 56, 3145). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .He, .Yod, .Shin, .Resh],
    [.Mem, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Mem, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .He, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 56 ∧ verseTotal .Hebrew v0_262 = 3145 := ⟨rfl, rfl⟩

/-- 2 Kings 10:4 (Pym 53, 1784). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Nun, .He],
    [.Shin, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Nun, .Ayin, .Mem, .Dalet],
    [.Alef, .Nun, .Het, .Nun, .Vav]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 53 ∧ verseTotal .Hebrew v0_263 = 1784 := ⟨rfl, rfl⟩

/-- 2 Kings 10:5 (Pym 100, 5950). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .Alef],
    [.Nun, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Shin, .He]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 100 ∧ verseTotal .Hebrew v0_264 = 5950 := ⟨rfl, rfl⟩

/-- 2 Kings 10:6 (Pym 119, 8388). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Samekh, .Pe, .Resh],
    [.Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Lamed, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Qof, .Lamed, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Ayin, .Tav],
    [.Mem, .Het, .Resh],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 119 ∧ verseTotal .Hebrew v0_265 = 8388 := ⟨rfl, rfl⟩

/-- 2 Kings 10:7 (Pym 81, 4370). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Bet, .Dalet, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .He]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 81 ∧ verseTotal .Hebrew v0_266 = 4370 := ⟨rfl, rfl⟩

/-- 2 Kings 10:8 (Pym 68, 4337). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Yod, .Mem, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Tsadi, .Bet, .Resh, .Yod, .MemFinal],
    [.Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 68 ∧ verseTotal .Hebrew v0_267 = 4337 := ⟨rfl, rfl⟩

/-- 2 Kings 10:9 (Pym 74, 3805). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Qof, .Shin, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Alef, .He, .Resh, .Gimel, .He, .Vav],
    [.Vav, .Mem, .Yod],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 74 ∧ verseTotal .Hebrew v0_268 = 3805 := ⟨rfl, rfl⟩

/-- 2 Kings 10:10 (Pym 73, 3839). -/
def v0_269 : VerseOf .Hebrew := [
    [.Dalet, .Ayin, .Vav],
    [.Alef, .Pe, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .Tsadi, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 73 ∧ verseTotal .Hebrew v0_269 = 3839 := ⟨rfl, rfl⟩

/-- 2 Kings 10:11 (Pym 71, 3823). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .Vav],
    [.Vav, .Mem, .Yod, .Dalet, .Ayin, .Yod, .Vav],
    [.Vav, .Kaf, .He, .Nun, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Resh, .Yod, .Dalet]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 71 ∧ verseTotal .Hebrew v0_270 = 3823 := ⟨rfl, rfl⟩

/-- 2 Kings 10:12 (Pym 35, 1986). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Qof, .Dalet],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 35 ∧ verseTotal .Hebrew v0_271 = 1986 := ⟨rfl, rfl⟩

/-- 2 Kings 10:13 (Pym 83, 3034). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Het, .Yod],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Nun, .Resh, .Dalet],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.He, .Gimel, .Bet, .Yod, .Resh, .He]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 83 ∧ verseTotal .Hebrew v0_272 = 3034 := ⟨rfl, rfl⟩

/-- 2 Kings 10:14 (Pym 71, 5254). -/
def v0_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tav, .Pe, .Shin, .Vav, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Pe, .Shin, .Vav, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Vav, .Resh],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Qof, .Dalet],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Alef, .Yod, .Shin],
    [.Mem, .He, .MemFinal]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 71 ∧ verseTotal .Hebrew v0_273 = 5254 := ⟨rfl, rfl⟩

/-- 2 Kings 10:15 (Pym 122, 7457). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Yod, .Shin],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Yod, .Shin, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Nun, .Dalet, .Bet],
    [.Yod, .Shin],
    [.Vav, .Yod, .Shin],
    [.Tav, .Nun, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .He, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Resh, .Kaf, .Bet, .He]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 122 ∧ verseTotal .Hebrew v0_274 = 7457 := ⟨rfl, rfl⟩

/-- 2 Kings 10:16 (Pym 40, 2435). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .He],
    [.Alef, .Tav, .Yod],
    [.Vav, .Resh, .Alef, .He],
    [.Bet, .Qof, .Nun, .Alef, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Kaf, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Resh, .Kaf, .Bet, .Vav]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 40 ∧ verseTotal .Hebrew v0_275 = 2435 := ⟨rfl, rfl⟩

/-- 2 Kings 10:17 (Pym 63, 3829). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Het, .Alef, .Bet],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Yod, .Dalet, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 63 ∧ verseTotal .Hebrew v0_276 = 3829 := ⟨rfl, rfl⟩

/-- 2 Kings 10:18 (Pym 55, 2220). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Yod, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Mem, .Ayin, .Tet],
    [.Yod, .He, .Vav, .Alef],
    [.Yod, .Ayin, .Bet, .Dalet, .Nun, .Vav],
    [.He, .Resh, .Bet, .He]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 55 ∧ verseTotal .Hebrew v0_277 = 2220 := ⟨rfl, rfl⟩

/-- 2 Kings 10:19 (Pym 108, 4343). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.He, .Bet, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .He, .Nun, .Yod, .Vav],
    [.Qof, .Resh, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Kaf, .Yod],
    [.Zayin, .Bet, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .He],
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Bet, .Ayin, .Qof, .Bet, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Alef, .Bet, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Bet, .Ayin, .Lamed]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 108 ∧ verseTotal .Hebrew v0_278 = 4343 := ⟨rfl, rfl⟩

/-- 2 Kings 10:20 (Pym 27, 1509). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Alef],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Ayin, .Tsadi, .Resh, .He],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 27 ∧ verseTotal .Hebrew v0_279 = 1509 := ⟨rfl, rfl⟩

/-- 2 Kings 10:21 (Pym 78, 4021). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Pe, .He],
    [.Lamed, .Pe, .He]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 78 ∧ verseTotal .Hebrew v0_280 = 4021 := ⟨rfl, rfl⟩

/-- 2 Kings 10:22 (Pym 49, 2654). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .Tav, .Het, .He],
    [.He, .Vav, .Tsadi, .Alef],
    [.Lamed, .Bet, .Vav, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .Lamed, .Bet, .Vav, .Shin]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 49 ∧ verseTotal .Hebrew v0_281 = 2654 := ⟨rfl, rfl⟩

/-- 2 Kings 10:23 (Pym 84, 3191). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .Yod, .He, .Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod],
    [.He, .Bet, .Ayin, .Lamed],
    [.Het, .Pe, .Shin, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Shin],
    [.Pe, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Bet, .Ayin, .Lamed],
    [.Lamed, .Bet, .Dalet, .MemFinal]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 84 ∧ verseTotal .Hebrew v0_282 = 3191 := ⟨rfl, rfl⟩

/-- 2 Kings 10:24 (Pym 93, 6809). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.Shin, .MemFinal],
    [.Lamed, .Vav],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Mem, .NunFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Nun, .Pe, .Shin, .Vav],
    [.Tav, .Het, .Tav],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 93 ∧ verseTotal .Hebrew v0_283 = 6809 := ⟨rfl, rfl⟩

/-- 2 Kings 10:25 (Pym 100, 6076). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Tav, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Alef],
    [.Lamed, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.He, .Kaf, .Vav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Yod, .Shin, .Lamed, .Kaf, .Vav],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Yod, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Ayin, .Lamed]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 100 ∧ verseTotal .Hebrew v0_284 = 6076 := ⟨rfl, rfl⟩

/-- 2 Kings 10:26 (Pym 26, 2178). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Bet, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Shin, .Resh, .Pe, .Vav, .He]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 26 ∧ verseTotal .Hebrew v0_285 = 2178 := ⟨rfl, rfl⟩

/-- 2 Kings 10:27 (Pym 48, 4171). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Bet, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Tav, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Shin, .Mem, .He, .Vav],
    [.Lamed, .Mem, .Het, .Resh, .Alef, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 48 ∧ verseTotal .Hebrew v0_286 = 4171 := ⟨rfl, rfl⟩

/-- 2 Kings 10:28 (Pym 21, 1471). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Dalet],
    [.Yod, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 21 ∧ verseTotal .Hebrew v0_287 = 1471 := ⟨rfl, rfl⟩

/-- 2 Kings 10:29 (Pym 69, 4495). -/
def v0_288 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Het, .Tet, .Alef, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Yod, .He, .Vav, .Alef],
    [.Mem, .Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Ayin, .Gimel, .Lamed, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Dalet, .NunFinal]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 69 ∧ verseTotal .Hebrew v0_288 = 4495 := ⟨rfl, rfl⟩

/-- 2 Kings 10:30 (Pym 87, 6181). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Alef],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Tet, .Yod, .Bet, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .Yod],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .Nun, .Yod],
    [.Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 87 ∧ verseTotal .Hebrew v0_289 = 6181 := ⟨rfl, rfl⟩

/-- 2 Kings 10:31 (Pym 71, 5445). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 71 ∧ verseTotal .Hebrew v0_290 = 5445 := ⟨rfl, rfl⟩

/-- 2 Kings 10:32 (Pym 46, 2146). -/
def v0_291 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.He, .Het, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Qof, .Tsadi, .Vav, .Tav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 46 ∧ verseTotal .Hebrew v0_291 = 2146 := ⟨rfl, rfl⟩

/-- 2 Kings 10:33 (Pym 73, 4877). -/
def v0_292 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.He, .Gimel, .Dalet, .Yod],
    [.Vav, .He, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .He, .Mem, .Nun, .Shin, .Yod],
    [.Mem, .Ayin, .Resh, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Vav, .He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .He, .Bet, .Shin, .NunFinal]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 73 ∧ verseTotal .Hebrew v0_292 = 4877 := ⟨rfl, rfl⟩

/-- 2 Kings 10:34 (Pym 66, 4456). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 66 ∧ verseTotal .Hebrew v0_293 = 4456 := ⟨rfl, rfl⟩

/-- 2 Kings 10:35 (Pym 50, 3243). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .He, .Vav, .Alef],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 50 ∧ verseTotal .Hebrew v0_294 = 3243 := ⟨rfl, rfl⟩

/-- 2 Kings 10:36 (Pym 42, 3339). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 42 ∧ verseTotal .Hebrew v0_295 = 3339 := ⟨rfl, rfl⟩

/-- 2 Kings 11:1 (Pym 48, 3565). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .Lamed, .Yod, .He],
    [.Alef, .MemFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Vav, .Resh, .Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Bet, .Nun, .He],
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Vav, .Tav, .Alef, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 48 ∧ verseTotal .Hebrew v0_296 = 3565 := ⟨rfl, rfl⟩

/-- 2 Kings 11:2 (Pym 117, 9717). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Yod, .He, .Vav, .Shin, .Bet, .Ayin],
    [.Bet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Alef, .Het, .Vav, .Tav],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Zayin, .Yod, .He],
    [.Vav, .Tav, .Gimel, .Nun, .Bet],
    [.Alef, .Tav, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Mem, .Mem, .Vav, .Tav, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Nun, .Qof, .Tav, .Vav],
    [.Bet, .Het, .Dalet, .Resh],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Vav, .Yod, .Samekh, .Tav, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Vav, .Mem, .Tav]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 117 ∧ verseTotal .Hebrew v0_297 = 9717 := ⟨rfl, rfl⟩

/-- 2 Kings 11:3 (Pym 41, 3733). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Tav, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tav, .Het, .Bet, .Alef],
    [.Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .Lamed, .Yod, .He],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 41 ∧ verseTotal .Hebrew v0_298 = 3733 := ⟨rfl, rfl⟩

/-- 2 Kings 11:4 (Pym 107, 8479). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Yod, .Vav, .Tav],
    [.Lamed, .Kaf, .Resh, .Yod],
    [.Vav, .Lamed, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 107 ∧ verseTotal .Hebrew v0_299 = 8479 := ⟨rfl, rfl⟩

/-- 2 Kings 11:5 (Pym 56, 5881). -/
def v0_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Mem, .Kaf, .MemFinal],
    [.Bet, .Alef, .Yod],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 56 ∧ verseTotal .Hebrew v0_300 = 5881 := ⟨rfl, rfl⟩

/-- 2 Kings 11:6 (Pym 53, 6958). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Samekh, .Vav, .Resh],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod, .Tav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Alef, .Het, .Resh],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Samekh, .Het]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 53 ∧ verseTotal .Hebrew v0_301 = 6958 := ⟨rfl, rfl⟩

/-- 2 Kings 11:7 (Pym 47, 4568). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.He, .Yod, .Dalet, .Vav, .Tav],
    [.Bet, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 47 ∧ verseTotal .Hebrew v0_302 = 4568 := ⟨rfl, rfl⟩

/-- 2 Kings 11:8 (Pym 64, 3760). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Pe, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Yod, .Shin],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .He, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Shin, .Dalet, .Resh, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Vav, .He, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .Vav],
    [.Vav, .Bet, .Bet, .Alef, .Vav]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 64 ∧ verseTotal .Hebrew v0_303 = 3760 := ⟨rfl, rfl⟩

/-- 2 Kings 11:9 (Pym 82, 5319). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Yod, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod, .Vav],
    [.Bet, .Alef, .Yod],
    [.He, .Shin, .Bet, .Tav],
    [.Ayin, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 82 ∧ verseTotal .Hebrew v0_304 = 5319 := ⟨rfl, rfl⟩

/-- 2 Kings 11:10 (Pym 55, 4799). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Yod, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 55 ∧ verseTotal .Hebrew v0_305 = 4799 := ⟨rfl, rfl⟩

/-- 2 Kings 11:11 (Pym 73, 4939). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Kaf, .Tav, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Ayin, .Dalet],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Shin, .Mem, .Alef, .Lamed, .Yod, .Tav],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 73 ∧ verseTotal .Hebrew v0_306 = 4939 := ⟨rfl, rfl⟩

/-- 2 Kings 11:12 (Pym 70, 4220). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Vav, .Yod, .Mem, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Mem, .Shin, .Het, .He, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Kaf, .PeFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Het, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 70 ∧ verseTotal .Hebrew v0_307 = 4220 := ⟨rfl, rfl⟩

/-- 2 Kings 11:13 (Pym 39, 3331). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Mem, .Ayin],
    [.Ayin, .Tav, .Lamed, .Yod, .He],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Resh, .Tsadi, .Yod, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 39 ∧ verseTotal .Hebrew v0_308 = 3331 := ⟨rfl, rfl⟩

/-- 2 Kings 11:14 (Pym 98, 8853). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Mem, .Vav, .Dalet],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Het],
    [.Vav, .Tav, .Qof, .Ayin],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Tav, .Qof, .Resh, .Ayin],
    [.Ayin, .Tav, .Lamed, .Yod, .He],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .He],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Qof, .Shin, .Resh],
    [.Qof, .Shin, .Resh]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 98 ∧ verseTotal .Hebrew v0_309 = 8853 := ⟨rfl, rfl⟩

/-- 2 Kings 11:15 (Pym 101, 6762). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Yod, .Alef, .Vav, .Tav],
    [.Pe, .Qof, .Dalet, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Dalet, .Resh, .Tav],
    [.Vav, .He, .Bet, .Alef],
    [.Alef, .Het, .Resh, .Yod, .He],
    [.He, .Mem, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Mem, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 101 ∧ verseTotal .Hebrew v0_310 = 6762 := ⟨rfl, rfl⟩

/-- 2 Kings 11:16 (Pym 43, 3029). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Vav],
    [.Lamed, .He],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Mem, .Bet, .Vav, .Alef],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Vav, .Mem, .Tav],
    [.Shin, .MemFinal]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 43 ∧ verseTotal .Hebrew v0_311 = 3029 := ⟨rfl, rfl⟩

/-- 2 Kings 11:17 (Pym 68, 3186). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 68 ∧ verseTotal .Hebrew v0_312 = 3186 := ⟨rfl, rfl⟩

/-- 2 Kings 11:18 (Pym 100, 6993). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Tav, .Tsadi, .He, .Vav],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Lamed, .Mem, .Yod, .Vav],
    [.Shin, .Bet, .Resh, .Vav],
    [.He, .Yod, .Tet, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tav, .NunFinal],
    [.Kaf, .He, .NunFinal],
    [.He, .Bet, .Ayin, .Lamed],
    [.He, .Resh, .Gimel, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Pe, .Qof, .Dalet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 100 ∧ verseTotal .Hebrew v0_313 = 6993 := ⟨rfl, rfl⟩

/-- 2 Kings 11:19 (Pym 99, 7275). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Resh, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Vav, .Alef, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 99 ∧ verseTotal .Hebrew v0_314 = 7275 := ⟨rfl, rfl⟩

/-- 2 Kings 11:20 (Pym 46, 3628). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Shin, .Qof, .Tet, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tav, .Lamed, .Yod, .He, .Vav],
    [.He, .Mem, .Yod, .Tav, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 46 ∧ verseTotal .Hebrew v0_315 = 3628 := ⟨rfl, rfl⟩

/-- 2 Kings 12:1 (Pym 19, 1244). -/
def v0_316 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 19 ∧ verseTotal .Hebrew v0_316 = 1244 := ⟨rfl, rfl⟩

/-- 2 Kings 12:2 (Pym 57, 4065). -/
def v0_317 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Lamed, .Yod, .He, .Vav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Tsadi, .Bet, .Yod, .He],
    [.Mem, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 57 ∧ verseTotal .Hebrew v0_317 = 4065 := ⟨rfl, rfl⟩

/-- 2 Kings 12:3 (Pym 46, 2415). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .He, .Vav],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 46 ∧ verseTotal .Hebrew v0_318 = 2415 := ⟨rfl, rfl⟩

/-- 2 Kings 12:4 (Pym 36, 2207). -/
def v0_319 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Bet, .Bet, .Mem, .Vav, .Tav]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 36 ∧ verseTotal .Hebrew v0_319 = 2207 := ⟨rfl, rfl⟩

/-- 2 Kings 12:5 (Pym 96, 6163). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Samekh, .PeFinal],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Ayin, .Resh, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Alef, .Yod, .Shin],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 96 ∧ verseTotal .Hebrew v0_320 = 6163 := ⟨rfl, rfl⟩

/-- 2 Kings 12:6 (Pym 55, 3621). -/
def v0_321 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Het, .Vav],
    [.Lamed, .He, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Tav],
    [.Mem, .Kaf, .Resh, .Vav],
    [.Vav, .He, .MemFinal],
    [.Yod, .Het, .Zayin, .Qof, .Vav],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Qof],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Shin, .MemFinal],
    [.Bet, .Dalet, .Qof]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 55 ∧ verseTotal .Hebrew v0_321 = 3621 := ⟨rfl, rfl⟩

/-- 2 Kings 12:7 (Pym 50, 4042). -/
def v0_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Lamed, .Alef],
    [.Het, .Zayin, .Qof, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Qof],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 50 ∧ verseTotal .Hebrew v0_322 = 4042 := ⟨rfl, rfl⟩

/-- 2 Kings 12:8 (Pym 102, 6214). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Lamed, .Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Yod, .Nun, .Kaf, .MemFinal],
    [.Mem, .Het, .Zayin, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Qof],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Het, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Alef, .Tav],
    [.Mem, .Kaf, .Resh, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Bet, .Dalet, .Qof],
    [.He, .Bet, .Yod, .Tav],
    [.Tav, .Tav, .Nun, .He, .Vav]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 102 ∧ verseTotal .Hebrew v0_323 = 6214 := ⟨rfl, rfl⟩

/-- 2 Kings 12:9 (Pym 46, 3766). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Qof, .Het, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Qof],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 46 ∧ verseTotal .Hebrew v0_324 = 3766 := ⟨rfl, rfl⟩

/-- 2 Kings 12:10 (Pym 107, 6065). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Qof, .Bet],
    [.Het, .Resh],
    [.Bet, .Dalet, .Lamed, .Tav, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Yod, .Mem, .Yod, .NunFinal],
    [.Bet, .Bet, .Vav, .Alef],
    [.Alef, .Yod, .Shin],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Shin, .Mem, .He],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Mem, .Vav, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 107 ∧ verseTotal .Hebrew v0_325 = 6065 := ⟨rfl, rfl⟩

/-- 2 Kings 12:11 (Pym 72, 3653). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Tsadi, .Resh, .Vav],
    [.Vav, .Yod, .Mem, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 72 ∧ verseTotal .Hebrew v0_326 = 3653 := ⟨rfl, rfl⟩

/-- 2 Kings 12:12 (Pym 76, 4713). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Mem, .Tav, .Kaf, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .He, .Vav],
    [.Lamed, .Het, .Resh, .Shin, .Yod],
    [.He, .Ayin, .TsadiFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 76 ∧ verseTotal .Hebrew v0_327 = 4713 := ⟨rfl, rfl⟩

/-- 2 Kings 12:13 (Pym 73, 3953). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Gimel, .Dalet, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Tsadi, .Bet, .Yod],
    [.He, .Alef, .Bet, .NunFinal],
    [.Vav, .Lamed, .Qof, .Nun, .Vav, .Tav],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Mem, .Het, .Tsadi, .Bet],
    [.Lamed, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Qof],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .Zayin, .Qof, .He]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 73 ∧ verseTotal .Hebrew v0_328 = 3953 := ⟨rfl, rfl⟩

/-- 2 Kings 12:14 (Pym 73, 4918). -/
def v0_329 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Pe, .Vav, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
    [.Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Mem, .Vav, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 73 ∧ verseTotal .Hebrew v0_329 = 4918 := ⟨rfl, rfl⟩

/-- 2 Kings 12:15 (Pym 33, 1986). -/
def v0_330 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Yod, .Tav, .Nun, .He, .Vav],
    [.Vav, .Het, .Zayin, .Qof, .Vav],
    [.Bet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 33 ∧ verseTotal .Hebrew v0_330 = 1986 := ⟨rfl, rfl⟩

/-- 2 Kings 12:16 (Pym 60, 4791). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Shin, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Mem, .Nun, .He],
    [.He, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 60 ∧ verseTotal .Hebrew v0_331 = 4791 := ⟨rfl, rfl⟩

/-- 2 Kings 12:17 (Pym 38, 1765). -/
def v0_332 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Shin, .MemFinal],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 38 ∧ verseTotal .Hebrew v0_332 = 1765 := ⟨rfl, rfl⟩

/-- 2 Kings 12:18 (Pym 56, 2942). -/
def v0_333 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Ayin, .Lamed, .He],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Tav],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 56 ∧ verseTotal .Hebrew v0_333 = 2942 := ⟨rfl, rfl⟩

/-- 2 Kings 12:19 (Pym 141, 8413). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Dalet, .Yod, .Shin, .Vav],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Yod, .He, .Vav, .Resh, .MemFinal],
    [.Vav, .Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Qof, .Dalet, .Shin, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Zayin, .He, .Bet],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Lamed, .Het, .Zayin, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 141 ∧ verseTotal .Hebrew v0_334 = 8413 := ⟨rfl, rfl⟩

/-- 2 Kings 12:20 (Pym 57, 3567). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Vav, .Alef, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 57 ∧ verseTotal .Hebrew v0_335 = 3567 := ⟨rfl, rfl⟩

/-- 2 Kings 12:21 (Pym 43, 3035). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Shin, .Resh, .Vav],
    [.Qof, .Shin, .Resh],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Alef],
    [.He, .Yod, .Vav, .Resh, .Dalet],
    [.Samekh, .Lamed, .Alef]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 43 ∧ verseTotal .Hebrew v0_336 = 3035 := ⟨rfl, rfl⟩

/-- 2 Kings 12:22 (Pym 78, 4803). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Vav, .Yod, .He, .Vav, .Zayin, .Bet, .Dalet],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 78 ∧ verseTotal .Hebrew v0_337 = 4803 := ⟨rfl, rfl⟩

/-- 2 Kings 13:1 (Pym 75, 5661). -/
def v0_338 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Shin, .Nun, .He],
    [.Lamed, .Yod, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 75 ∧ verseTotal .Hebrew v0_338 = 5661 := ⟨rfl, rfl⟩

/-- 2 Kings 13:2 (Pym 60, 3859). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh],
    [.Het, .Tet, .Alef, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 60 ∧ verseTotal .Hebrew v0_339 = 3859 := ⟨rfl, rfl⟩

/-- 2 Kings 13:3 (Pym 56, 2113). -/
def v0_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 56 ∧ verseTotal .Hebrew v0_340 = 2113 := ⟨rfl, rfl⟩

/-- 2 Kings 13:4 (Pym 61, 3393). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Lamed, .Het, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Het, .TsadiFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 61 ∧ verseTotal .Hebrew v0_341 = 3393 := ⟨rfl, rfl⟩

/-- 2 Kings 13:5 (Pym 63, 4897). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 63 ∧ verseTotal .Hebrew v0_342 = 4897 := ⟨rfl, rfl⟩

/-- 2 Kings 13:6 (Pym 58, 4330). -/
def v0_343 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Mem, .Het, .Tet, .Alef, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Alef, .Shin, .Resh, .He],
    [.Ayin, .Mem, .Dalet, .He],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 58 ∧ verseTotal .Hebrew v0_343 = 4330 := ⟨rfl, rfl⟩

/-- 2 Kings 13:7 (Pym 78, 5544). -/
def v0_344 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .He],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Dalet, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .MemFinal],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.Lamed, .Dalet, .Shin]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 78 ∧ verseTotal .Hebrew v0_344 = 5544 := ⟨rfl, rfl⟩

/-- 2 Kings 13:8 (Pym 66, 4421). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 66 ∧ verseTotal .Hebrew v0_345 = 4421 := ⟨rfl, rfl⟩

/-- 2 Kings 13:9 (Pym 48, 3136). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 48 ∧ verseTotal .Hebrew v0_346 = 3136 := ⟨rfl, rfl⟩

/-- 2 Kings 13:10 (Pym 67, 5902). -/
def v0_347 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .He],
    [.Lamed, .Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 67 ∧ verseTotal .Hebrew v0_347 = 5902 := ⟨rfl, rfl⟩

/-- 2 Kings 13:11 (Pym 59, 3612). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .He],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He],
    [.He, .Lamed, .KafFinal]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 59 ∧ verseTotal .Hebrew v0_348 = 3612 := ⟨rfl, rfl⟩

/-- 2 Kings 13:12 (Pym 86, 5706). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Vav, .Alef, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 86 ∧ verseTotal .Hebrew v0_349 = 5706 := ⟨rfl, rfl⟩

/-- 2 Kings 13:13 (Pym 57, 3995). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .Vav, .Alef, .Shin],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 57 ∧ verseTotal .Hebrew v0_350 = 3995 := ⟨rfl, rfl⟩

/-- 2 Kings 13:14 (Pym 79, 5027). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Het, .Lamed, .He],
    [.Alef, .Tav],
    [.Het, .Lamed, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Vav],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.Alef, .Bet, .Yod],
    [.Resh, .Kaf, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .Vav]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 79 ∧ verseTotal .Hebrew v0_351 = 5027 := ⟨rfl, rfl⟩

/-- 2 Kings 13:15 (Pym 38, 2891). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Qof, .Het],
    [.Qof, .Shin, .Tav],
    [.Vav, .Het, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Qof, .Shin, .Tav],
    [.Vav, .Het, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 38 ∧ verseTotal .Hebrew v0_352 = 2891 := ⟨rfl, rfl⟩

/-- 2 Kings 13:16 (Pym 57, 3358). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Resh, .Kaf, .Bet],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Qof, .Shin, .Tav],
    [.Vav, .Yod, .Resh, .Kaf, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 57 ∧ verseTotal .Hebrew v0_353 = 3358 := ⟨rfl, rfl⟩

/-- 2 Kings 13:17 (Pym 87, 6317). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Tav, .Het],
    [.He, .Het, .Lamed, .Vav, .NunFinal],
    [.Qof, .Dalet, .Mem, .He],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Yod, .Resh, .He],
    [.Vav, .Yod, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .TsadiFinal],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Het, .TsadiFinal],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Bet, .Alef, .Resh, .MemFinal],
    [.Vav, .He, .Kaf, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Bet, .Alef, .Pe, .Qof],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .He]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 87 ∧ verseTotal .Hebrew v0_354 = 6317 := ⟨rfl, rfl⟩

/-- 2 Kings 13:18 (Pym 52, 2917). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Het],
    [.He, .Het, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .KafFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .KafFinal],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 52 ∧ verseTotal .Hebrew v0_355 = 2917 := ⟨rfl, rfl⟩

/-- 2 Kings 13:19 (Pym 76, 6349). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Het, .Mem, .Shin],
    [.Alef, .Vav],
    [.Shin, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Zayin],
    [.He, .Kaf, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Tav, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 76 ∧ verseTotal .Hebrew v0_356 = 6349 := ⟨rfl, rfl⟩

/-- 2 Kings 13:20 (Pym 39, 1948). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Vav, .Gimel, .Dalet, .Vav, .Dalet, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef],
    [.Shin, .Nun, .He]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 39 ∧ verseTotal .Hebrew v0_357 = 1948 := ⟨rfl, rfl⟩

/-- 2 Kings 13:21 (Pym 88, 5278). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .MemFinal],
    [.Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Gimel, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Bet, .Qof, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.He, .Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Het, .Yod],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 88 ∧ verseTotal .Hebrew v0_358 = 5278 := ⟨rfl, rfl⟩

/-- 2 Kings 13:22 (Pym 32, 1600). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Het, .Zayin, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 32 ∧ verseTotal .Hebrew v0_359 = 1600 := ⟨rfl, rfl⟩

/-- 2 Kings 13:23 (Pym 84, 5015). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Resh, .Het, .Mem, .MemFinal],
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.He, .Shin, .Het, .Yod, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Tav, .He]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 84 ∧ verseTotal .Hebrew v0_360 = 5015 := ⟨rfl, rfl⟩

/-- 2 Kings 13:24 (Pym 32, 1886). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 32 ∧ verseTotal .Hebrew v0_361 = 1886 := ⟨rfl, rfl⟩

/-- 2 Kings 13:25 (Pym 97, 5433). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Mem, .Yod, .Dalet],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Kaf, .He, .Vav],
    [.Yod, .Vav, .Alef, .Shin],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 97 ∧ verseTotal .Hebrew v0_362 = 5433 := ⟨rfl, rfl⟩

/-- 2 Kings 14:1 (Pym 51, 3295). -/
def v0_363 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Yod, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Het, .Zayin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 51 ∧ verseTotal .Hebrew v0_363 = 3295 := ⟨rfl, rfl⟩

/-- 2 Kings 14:2 (Pym 66, 5158). -/
def v0_364 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.He, .Yod, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Yod, .He, .Vav, .Ayin, .Dalet, .Yod, .NunFinal],
    [.Mem, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 66 ∧ verseTotal .Hebrew v0_364 = 5158 := ⟨rfl, rfl⟩

/-- 2 Kings 14:3 (Pym 49, 3110). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Qof],
    [.Lamed, .Alef],
    [.Kaf, .Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .Vav, .Alef, .Shin],
    [.Alef, .Bet, .Yod, .Vav],
    [.Ayin, .Shin, .He]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 49 ∧ verseTotal .Hebrew v0_365 = 3110 := ⟨rfl, rfl⟩

/-- 2 Kings 14:4 (Pym 36, 2207). -/
def v0_366 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Bet, .Bet, .Mem, .Vav, .Tav]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 36 ∧ verseTotal .Hebrew v0_366 = 2207 := ⟨rfl, rfl⟩

/-- 2 Kings 14:5 (Pym 47, 1993). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Het, .Zayin, .Qof, .He],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Mem, .Kaf, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 47 ∧ verseTotal .Hebrew v0_367 = 1993 := ⟨rfl, rfl⟩

/-- 2 Kings 14:6 (Pym 98, 7188). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Mem, .Yod, .Tav],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Alef, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Tet, .Alef, .Vav],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 98 ∧ verseTotal .Hebrew v0_368 = 7188 := ⟨rfl, rfl⟩

/-- 2 Kings 14:7 (Pym 69, 4957). -/
def v0_369 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .Gimel, .Yod, .Alef],
    [.He, .Mem, .Lamed, .Het],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Tav, .Pe, .Shin],
    [.Alef, .Tav],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .He],
    [.Yod, .Qof, .Tav, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 69 ∧ verseTotal .Hebrew v0_369 = 4957 := ⟨rfl, rfl⟩

/-- 2 Kings 14:8 (Pym 61, 2942). -/
def v0_370 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Shin, .Lamed, .Het],
    [.Alef, .Mem, .Tsadi, .Yod, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .He],
    [.Nun, .Tav, .Resh, .Alef, .He],
    [.Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 61 ∧ verseTotal .Hebrew v0_370 = 2942 := ⟨rfl, rfl⟩

/-- 2 Kings 14:9 (Pym 121, 8934). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Het, .Vav, .Het],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tav, .Nun, .He],
    [.Alef, .Tav],
    [.Bet, .Tav, .KafFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Tav, .Ayin, .Bet, .Resh],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Tav, .Resh, .Mem, .Samekh],
    [.Alef, .Tav],
    [.He, .Het, .Vav, .Het]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 121 ∧ verseTotal .Hebrew v0_371 = 8934 := ⟨rfl, rfl⟩

/-- 2 Kings 14:10 (Pym 64, 4628). -/
def v0_372 : VerseOf .Hebrew := [
    [.He, .Kaf, .He],
    [.He, .Kaf, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .KafFinal],
    [.Lamed, .Bet, .KafFinal],
    [.He, .Kaf, .Bet, .Dalet],
    [.Vav, .Shin, .Bet],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Tav, .Tav, .Gimel, .Resh, .He],
    [.Bet, .Resh, .Ayin, .He],
    [.Vav, .Nun, .Pe, .Lamed, .Tav, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 64 ∧ verseTotal .Hebrew v0_372 = 4628 := ⟨rfl, rfl⟩

/-- 2 Kings 14:11 (Pym 73, 4376). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .Resh, .Alef, .Vav],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 73 ∧ verseTotal .Hebrew v0_373 = 4376 := ⟨rfl, rfl⟩

/-- 2 Kings 14:12 (Pym 32, 1405). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Vav]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 32 ∧ verseTotal .Hebrew v0_374 = 1405 := ⟨rfl, rfl⟩

/-- 2 Kings 14:13 (Pym 111, 8421). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Zayin, .Yod, .He, .Vav],
    [.Tav, .Pe, .Shin],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Pe, .Resh, .TsadiFinal],
    [.Bet, .Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.He, .Pe, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Mem, .He]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 111 ∧ verseTotal .Hebrew v0_375 = 8421 := ⟨rfl, rfl⟩

/-- 2 Kings 14:14 (Pym 78, 5704). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Tav, .Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .Mem, .Resh, .Vav, .Nun, .He]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 78 ∧ verseTotal .Hebrew v0_376 = 5704 := ⟨rfl, rfl⟩

/-- 2 Kings 14:15 (Pym 85, 5661). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Lamed, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 85 ∧ verseTotal .Hebrew v0_377 = 5661 := ⟨rfl, rfl⟩

/-- 2 Kings 14:16 (Pym 57, 4166). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 57 ∧ verseTotal .Hebrew v0_378 = 4166 := ⟨rfl, rfl⟩

/-- 2 Kings 14:17 (Pym 62, 3660). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 62 ∧ verseTotal .Hebrew v0_379 = 3660 := ⟨rfl, rfl⟩

/-- 2 Kings 14:18 (Pym 49, 2464). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.He, .Lamed, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 49 ∧ verseTotal .Hebrew v0_380 = 2464 := ⟨rfl, rfl⟩

/-- 2 Kings 14:19 (Pym 53, 4174). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Qof, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Lamed, .Kaf, .Yod, .Shin, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Lamed, .Kaf, .Yod, .Shin, .He],
    [.Vav, .Yod, .Mem, .Tav, .He, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 53 ∧ verseTotal .Hebrew v0_381 = 4174 := ⟨rfl, rfl⟩

/-- 2 Kings 14:20 (Pym 42, 2742). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 42 ∧ verseTotal .Hebrew v0_382 = 2742 := ⟨rfl, rfl⟩

/-- 2 Kings 14:21 (Pym 58, 4111). -/
def v0_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 58 ∧ verseTotal .Hebrew v0_383 = 4111 := ⟨rfl, rfl⟩

/-- 2 Kings 14:22 (Pym 41, 2459). -/
def v0_384 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Lamed, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .He],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Kaf, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 41 ∧ verseTotal .Hebrew v0_384 = 2459 := ⟨rfl, rfl⟩

/-- 2 Kings 14:23 (Pym 76, 5804). -/
def v0_385 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Shin, .Nun, .He]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 76 ∧ verseTotal .Hebrew v0_385 = 5804 := ⟨rfl, rfl⟩

/-- 2 Kings 14:24 (Pym 53, 3545). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 53 ∧ verseTotal .Hebrew v0_386 = 3545 := ⟨rfl, rfl⟩

/-- 2 Kings 14:25 (Pym 90, 5768). -/
def v0_387 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Tav],
    [.Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Yod, .Vav, .Nun, .He],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tav, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Mem, .Gimel, .Tav],
    [.He, .Het, .Pe, .Resh]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 90 ∧ verseTotal .Hebrew v0_387 = 5768 := ⟨rfl, rfl⟩

/-- 2 Kings 14:26 (Pym 54, 3284). -/
def v0_388 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Resh, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Pe, .Samekh],
    [.Ayin, .Tsadi, .Vav, .Resh],
    [.Vav, .Alef, .Pe, .Samekh],
    [.Ayin, .Zayin, .Vav, .Bet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Zayin, .Resh],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 54 ∧ verseTotal .Hebrew v0_388 = 3284 := ⟨rfl, rfl⟩

/-- 2 Kings 14:27 (Pym 54, 4427). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Het, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 54 ∧ verseTotal .Hebrew v0_389 = 4427 := ⟨rfl, rfl⟩

/-- 2 Kings 14:28 (Pym 103, 8456). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Tav],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 103 ∧ verseTotal .Hebrew v0_390 = 8456 := ⟨rfl, rfl⟩

/-- 2 Kings 14:29 (Pym 46, 3170). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 46 ∧ verseTotal .Hebrew v0_391 = 3170 := ⟨rfl, rfl⟩

/-- 2 Kings 15:1 (Pym 53, 3788). -/
def v0_392 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .He],
    [.Lamed, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tsadi, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 53 ∧ verseTotal .Hebrew v0_392 = 3788 := ⟨rfl, rfl⟩

/-- 2 Kings 15:2 (Pym 62, 4993). -/
def v0_393 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.He, .Yod, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Yod, .Kaf, .Lamed, .Yod, .He, .Vav],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 62 ∧ verseTotal .Hebrew v0_393 = 4993 := ⟨rfl, rfl⟩

/-- 2 Kings 15:3 (Pym 36, 2186). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Mem, .Tsadi, .Yod, .He, .Vav],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 36 ∧ verseTotal .Hebrew v0_394 = 2186 := ⟨rfl, rfl⟩

/-- 2 Kings 15:4 (Pym 36, 2207). -/
def v0_395 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Bet, .Bet, .Mem, .Vav, .Tav]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 36 ∧ verseTotal .Hebrew v0_395 = 2207 := ⟨rfl, rfl⟩

/-- 2 Kings 15:5 (Pym 73, 5525). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Gimel, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Tsadi, .Resh, .Ayin],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Het, .Pe, .Shin, .Yod, .Tav],
    [.Vav, .Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 73 ∧ verseTotal .Hebrew v0_396 = 5525 := ⟨rfl, rfl⟩

/-- 2 Kings 15:6 (Pym 58, 3542). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Lamed, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 58 ∧ verseTotal .Hebrew v0_397 = 3542 := ⟨rfl, rfl⟩

/-- 2 Kings 15:7 (Pym 57, 4159). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 57 ∧ verseTotal .Hebrew v0_398 = 4159 := ⟨rfl, rfl⟩

/-- 2 Kings 15:8 (Pym 69, 5554). -/
def v0_399 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Shin, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 69 ∧ verseTotal .Hebrew v0_399 = 5554 := ⟨rfl, rfl⟩
