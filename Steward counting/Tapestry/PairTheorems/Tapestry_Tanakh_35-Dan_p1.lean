/-!
# The Tapestry — Tanakh 35-Dan, part 1 of 1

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


/-- Daniel 1:1 (Pym 60, 3772). -/
def v0_0 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 60 ∧ verseTotal .Hebrew v0_0 = 3772 := ⟨rfl, rfl⟩

/-- Daniel 1:2 (Pym 91, 5189). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Qof, .Tsadi, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Shin, .Nun, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Vav, .Tsadi, .Resh],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 91 ∧ verseTotal .Hebrew v0_1 = 5189 := ⟨rfl, rfl⟩

/-- Daniel 1:3 (Pym 58, 3359). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Shin, .Pe, .Nun, .Zayin],
    [.Resh, .Bet],
    [.Samekh, .Resh, .Yod, .Samekh, .Yod, .Vav],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Zayin, .Resh, .Ayin],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Vav, .Mem, .NunFinal],
    [.He, .Pe, .Resh, .Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 58 ∧ verseTotal .Hebrew v0_2 = 3359 := ⟨rfl, rfl⟩

/-- Daniel 1:4 (Pym 102, 4650). -/
def v0_3 : VerseOf .Hebrew := [
    [.Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Alef, .Vav, .MemFinal],
    [.Vav, .Tet, .Vav, .Bet, .Yod],
    [.Mem, .Resh, .Alef, .He],
    [.Vav, .Mem, .Shin, .Kaf, .Yod, .Lamed, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Yod],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .Mem, .Bet, .Yod, .Nun, .Yod],
    [.Mem, .Dalet, .Ayin],
    [.Vav, .Alef, .Shin, .Resh],
    [.Kaf, .Het],
    [.Bet, .He, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Lamed, .Mem, .Dalet, .MemFinal],
    [.Samekh, .Pe, .Resh],
    [.Vav, .Lamed, .Shin, .Vav, .NunFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 102 ∧ verseTotal .Hebrew v0_3 = 4650 := ⟨rfl, rfl⟩

/-- Daniel 1:5 (Pym 74, 4314). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav],
    [.Mem, .Pe, .Tav],
    [.Bet, .Gimel],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Mem, .Yod, .Yod, .NunFinal],
    [.Mem, .Shin, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Gimel, .Dalet, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Vav, .Mem, .Qof, .Tsadi, .Tav, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 74 ∧ verseTotal .Hebrew v0_4 = 4314 := ⟨rfl, rfl⟩

/-- Daniel 1:6 (Pym 37, 1107). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Mem, .Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 37 ∧ verseTotal .Hebrew v0_5 = 1107 := ⟨rfl, rfl⟩

/-- Daniel 1:7 (Pym 72, 5108). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Resh],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Shin, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.Vav, .Lamed, .Het, .Nun, .Nun, .Yod, .He],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Vav, .Lamed, .Mem, .Yod, .Shin, .Alef, .Lamed],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 72 ∧ verseTotal .Hebrew v0_6 = 5108 := ⟨rfl, rfl⟩

/-- Daniel 1:8 (Pym 68, 5300). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Gimel, .Alef, .Lamed],
    [.Bet, .Pe, .Tav, .Bet, .Gimel],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Yod, .Yod, .NunFinal],
    [.Mem, .Shin, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.Mem, .Shin, .Resh],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Gimel, .Alef, .Lamed]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 68 ∧ verseTotal .Hebrew v0_7 = 5300 := ⟨rfl, rfl⟩

/-- Daniel 1:9 (Pym 41, 2544). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Lamed, .Het, .Samekh, .Dalet],
    [.Vav, .Lamed, .Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Resh],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 41 ∧ verseTotal .Hebrew v0_8 = 2544 := ⟨rfl, rfl⟩

/-- Daniel 1:10 (Pym 114, 8376). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Resh],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Yod, .Resh, .Alef],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Nun, .He],
    [.Alef, .Tav],
    [.Mem, .Alef, .Kaf, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .He],
    [.Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Zayin, .Ayin, .Pe, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Gimel, .Yod, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Het, .Yod, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Lamed, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 114 ∧ verseTotal .Hebrew v0_9 = 8376 := ⟨rfl, rfl⟩

/-- Daniel 1:11 (Pym 55, 3226). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Tsadi, .Resh],
    [.Alef, .Shin, .Resh],
    [.Mem, .Nun, .He],
    [.Shin, .Resh],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Mem, .Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 55 ∧ verseTotal .Hebrew v0_10 = 3226 := ⟨rfl, rfl⟩

/-- Daniel 1:12 (Pym 50, 3292). -/
def v0_11 : VerseOf .Hebrew := [
    [.Nun, .Samekh],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Zayin, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Nun, .Alef, .Kaf, .Lamed, .He],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Tav, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 50 ∧ verseTotal .Hebrew v0_11 = 3292 := ⟨rfl, rfl⟩

/-- Daniel 1:13 (Pym 62, 3882). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Resh, .Alef, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Resh, .Alef, .He],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.He, .Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Tav, .Bet, .Gimel],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Resh, .Alef, .He],
    [.Ayin, .Shin, .He],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 62 ∧ verseTotal .Hebrew v0_12 = 3882 := ⟨rfl, rfl⟩

/-- Daniel 1:14 (Pym 28, 1595). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Nun, .Samekh, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 28 ∧ verseTotal .Hebrew v0_13 = 1595 := ⟨rfl, rfl⟩

/-- Daniel 1:15 (Pym 61, 3937). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Qof, .Tsadi, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Nun, .Resh, .Alef, .He],
    [.Mem, .Resh, .Alef, .Yod, .He, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Bet, .Resh, .Yod, .Alef, .Yod],
    [.Bet, .Shin, .Resh],
    [.Mem, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.He, .Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Tav, .Bet, .Gimel],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 61 ∧ verseTotal .Hebrew v0_14 = 3937 := ⟨rfl, rfl⟩

/-- Daniel 1:16 (Pym 42, 3502). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Lamed, .Tsadi, .Resh],
    [.Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.Pe, .Tav, .Bet, .Gimel, .MemFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Mem, .Shin, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Zayin, .Resh, .Ayin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 42 ∧ verseTotal .Hebrew v0_15 = 3502 := ⟨rfl, rfl⟩

/-- Daniel 1:17 (Pym 71, 3252). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Tav, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Dalet, .Ayin],
    [.Vav, .He, .Shin, .Kaf, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Vav, .Het, .Kaf, .Mem, .He],
    [.Vav, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.He, .Bet, .Yod, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Vav, .Het, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 71 ∧ verseTotal .Hebrew v0_16 = 3252 := ⟨rfl, rfl⟩

/-- Daniel 1:18 (Pym 53, 3236). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Qof, .Tsadi, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Shin, .Resh],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Tsadi, .Resh]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 53 ∧ verseTotal .Hebrew v0_17 = 3236 := ⟨rfl, rfl⟩

/-- Daniel 1:19 (Pym 59, 2424). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Mem, .Kaf, .Lamed, .MemFinal],
    [.Kaf, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Mem, .Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 59 ∧ verseTotal .Hebrew v0_18 = 2424 := ⟨rfl, rfl⟩

/-- Daniel 1:20 (Pym 69, 5010). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Het, .Kaf, .Mem, .Tav],
    [.Bet, .Yod, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Shin],
    [.Mem, .He, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Dalet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Het, .Resh, .Tet, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Shin, .Pe, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 69 ∧ verseTotal .Hebrew v0_19 = 5010 := ⟨rfl, rfl⟩

/-- Daniel 1:21 (Pym 26, 2010). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Vav, .Resh, .Shin],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 26 ∧ verseTotal .Hebrew v0_20 = 2010 := ⟨rfl, rfl⟩

/-- Daniel 2:1 (Pym 61, 5992). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Het, .Lamed, .MemFinal],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Het, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Tav, .Tav, .Pe, .Ayin, .MemFinal],
    [.Resh, .Vav, .Het, .Vav],
    [.Vav, .Shin, .Nun, .Tav, .Vav],
    [.Nun, .He, .Yod, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 61 ∧ verseTotal .Hebrew v0_21 = 5992 := ⟨rfl, rfl⟩

/-- Daniel 2:2 (Pym 76, 3515). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .Het, .Resh, .Tet, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef, .Shin, .Pe, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Kaf, .Shin, .Pe, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Het, .Lamed, .Mem, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 76 ∧ verseTotal .Hebrew v0_22 = 3515 := ⟨rfl, rfl⟩

/-- Daniel 2:3 (Pym 41, 2813). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Het, .Lamed, .Mem, .Tav, .Yod],
    [.Vav, .Tav, .Pe, .Ayin, .MemFinal],
    [.Resh, .Vav, .Het, .Yod],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 41 ∧ verseTotal .Hebrew v0_23 = 2813 := ⟨rfl, rfl⟩

/-- Daniel 2:4 (Pym 56, 2835). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .Mem, .Yod, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Ayin, .Lamed, .Mem, .Yod, .NunFinal],
    [.Het, .Yod, .Yod],
    [.Alef, .Mem, .Resh],
    [.Het, .Lamed, .Mem, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Pe, .Shin, .Resh, .Alef],
    [.Nun, .Het, .Vav, .Alef]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 56 ∧ verseTotal .Hebrew v0_24 = 2835 := ⟨rfl, rfl⟩

/-- Daniel 2:5 (Pym 79, 5206). -/
def v0_25 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Shin, .Dalet, .Yod, .Alef],
    [.Mem, .Lamed, .Tav, .Alef],
    [.Mem, .Nun, .Yod],
    [.Alef, .Zayin, .Dalet, .Alef],
    [.He, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .He, .Vav, .Dalet, .Ayin, .Vav, .Nun, .Nun, .Yod],
    [.Het, .Lamed, .Mem, .Alef],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.He, .Dalet, .Mem, .Yod, .NunFinal],
    [.Tav, .Tav, .Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Vav, .Bet, .Tav, .Yod, .Kaf, .Vav, .NunFinal],
    [.Nun, .Vav, .Lamed, .Yod],
    [.Yod, .Tav, .Shin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 79 ∧ verseTotal .Hebrew v0_25 = 5206 := ⟨rfl, rfl⟩

/-- Daniel 2:6 (Pym 64, 4108). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .He, .NunFinal],
    [.Het, .Lamed, .Mem, .Alef],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Tav, .He, .Het, .Vav, .NunFinal],
    [.Mem, .Tav, .Nun, .NunFinal],
    [.Vav, .Nun, .Bet, .Zayin, .Bet, .He],
    [.Vav, .Yod, .Qof, .Resh],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Tav, .Qof, .Bet, .Lamed, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .Mem, .Yod],
    [.Lamed, .He, .NunFinal],
    [.Het, .Lamed, .Mem, .Alef],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.He, .Het, .Vav, .Nun, .Yod]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 64 ∧ verseTotal .Hebrew v0_26 = 4108 := ⟨rfl, rfl⟩

/-- Daniel 2:7 (Pym 44, 2562). -/
def v0_27 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Vav],
    [.Tav, .Nun, .Yod, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Het, .Lamed, .Mem, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet, .Vav, .He, .Yod],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Nun, .He, .Het, .Vav, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 44 ∧ verseTotal .Hebrew v0_27 = 2562 := ⟨rfl, rfl⟩

/-- Daniel 2:8 (Pym 65, 2845). -/
def v0_28 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .NunFinal],
    [.Yod, .Tsadi, .Yod, .Bet],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Nun, .He],
    [.Dalet, .Yod],
    [.Ayin, .Dalet, .Nun, .Alef],
    [.Alef, .Nun, .Tav, .Vav, .NunFinal],
    [.Zayin, .Bet, .Nun, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Het, .Zayin, .Yod, .Tav, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Alef, .Zayin, .Dalet, .Alef],
    [.Mem, .Nun, .Yod],
    [.Mem, .Lamed, .Tav, .Alef]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 65 ∧ verseTotal .Hebrew v0_28 = 2845 := ⟨rfl, rfl⟩

/-- Daniel 2:9 (Pym 103, 5835). -/
def v0_29 : VerseOf .Hebrew := [
    [.Dalet, .Yod],
    [.He, .NunFinal],
    [.Het, .Lamed, .Mem, .Alef],
    [.Lamed, .Alef],
    [.Tav, .He, .Vav, .Dalet, .Ayin, .Nun, .Nun, .Yod],
    [.Het, .Dalet, .He],
    [.He, .Yod, .Alef],
    [.Dalet, .Tav, .Kaf, .Vav, .NunFinal],
    [.Vav, .Mem, .Lamed, .He],
    [.Kaf, .Dalet, .Bet, .He],
    [.Vav, .Shin, .Het, .Yod, .Tav, .He],
    [.He, .Zayin, .Mem, .Nun, .Tav, .Vav, .NunFinal],
    [.Lamed, .Mem, .Alef, .Mem, .Resh],
    [.Qof, .Dalet, .Mem, .Yod],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Ayin, .Dalet, .Nun, .Alef],
    [.Yod, .Shin, .Tav, .Nun, .Alef],
    [.Lamed, .He, .NunFinal],
    [.Het, .Lamed, .Mem, .Alef],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Nun, .Dalet, .Ayin],
    [.Dalet, .Yod],
    [.Pe, .Shin, .Resh, .He],
    [.Tav, .He, .Het, .Vav, .Nun, .Nun, .Yod]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 103 ∧ verseTotal .Hebrew v0_29 = 5835 := ⟨rfl, rfl⟩

/-- Daniel 2:10 (Pym 103, 5797). -/
def v0_30 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Vav],
    [.Kaf, .Shin, .Dalet, .Yod, .Alef],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Shin],
    [.Ayin, .Lamed],
    [.Yod, .Bet, .Shin, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Het, .Vav, .Yod, .He],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Resh, .Bet],
    [.Vav, .Shin, .Lamed, .Yod, .Tet],
    [.Mem, .Lamed, .He],
    [.Kaf, .Dalet, .Nun, .He],
    [.Lamed, .Alef],
    [.Shin, .Alef, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Resh, .Tet, .MemFinal],
    [.Vav, .Alef, .Shin, .PeFinal],
    [.Vav, .Kaf, .Shin, .Dalet, .Yod]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 103 ∧ verseTotal .Hebrew v0_30 = 5797 := ⟨rfl, rfl⟩

/-- Daniel 2:11 (Pym 74, 3863). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .He],
    [.Shin, .Alef, .Lamed],
    [.Yod, .Qof, .Yod, .Resh, .He],
    [.Vav, .Alef, .Het, .Resh, .NunFinal],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Tav, .Yod],
    [.Dalet, .Yod],
    [.Yod, .Het, .Vav, .Nun, .He],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .He, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Mem, .Dalet, .Resh, .He, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Bet, .Shin, .Resh, .Alef],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Tav, .Vav, .He, .Yod]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 74 ∧ verseTotal .Hebrew v0_31 = 3863 := ⟨rfl, rfl⟩

/-- Daniel 2:12 (Pym 44, 1535). -/
def v0_32 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Bet, .Nun, .Samekh],
    [.Vav, .Qof, .Tsadi, .PeFinal],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .Vav, .Bet, .Dalet, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Kaf, .Yod, .Mem, .Yod],
    [.Bet, .Bet, .Lamed]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 44 ∧ verseTotal .Hebrew v0_32 = 1535 := ⟨rfl, rfl⟩

/-- Daniel 2:13 (Pym 45, 2770). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Tav, .Alef],
    [.Nun, .Pe, .Qof, .Tav],
    [.Vav, .Het, .Kaf, .Yod, .Mem, .Yod, .Alef],
    [.Mem, .Tav, .Qof, .Tet, .Lamed, .Yod, .NunFinal],
    [.Vav, .Bet, .Ayin, .Vav],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Het, .Bet, .Resh, .Vav, .He, .Yod],
    [.Lamed, .He, .Tav, .Qof, .Tet, .Lamed, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 45 ∧ verseTotal .Hebrew v0_33 = 2770 := ⟨rfl, rfl⟩

/-- Daniel 2:14 (Pym 59, 1958). -/
def v0_34 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.He, .Tav, .Yod, .Bet],
    [.Ayin, .Tet, .Alef],
    [.Vav, .Tet, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Resh, .Yod, .Vav, .KafFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Nun, .Pe, .Qof],
    [.Lamed, .Qof, .Tet, .Lamed, .He],
    [.Lamed, .Het, .Kaf, .Yod, .Mem, .Yod],
    [.Bet, .Bet, .Lamed]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 59 ∧ verseTotal .Hebrew v0_34 = 1958 := ⟨rfl, rfl⟩

/-- Daniel 2:15 (Pym 69, 3180). -/
def v0_35 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Resh, .Yod, .Vav, .KafFinal],
    [.Shin, .Lamed, .Yod, .Tet, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Dalet, .Tav, .Alef],
    [.Mem, .He, .Het, .Tsadi, .Pe, .He],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Tav, .Alef],
    [.He, .Vav, .Dalet, .Ayin],
    [.Alef, .Resh, .Yod, .Vav, .KafFinal],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 69 ∧ verseTotal .Hebrew v0_35 = 3180 := ⟨rfl, rfl⟩

/-- Daniel 2:16 (Pym 45, 1893). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Vav, .Bet, .Ayin, .He],
    [.Mem, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Zayin, .Mem, .NunFinal],
    [.Yod, .Nun, .Tav, .NunFinal],
    [.Lamed, .He],
    [.Vav, .Pe, .Shin, .Resh, .Alef],
    [.Lamed, .He, .Het, .Vav, .Yod, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 45 ∧ verseTotal .Hebrew v0_36 = 1893 := ⟨rfl, rfl⟩

/-- Daniel 2:17 (Pym 49, 2270). -/
def v0_37 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Lamed, .Bet, .Yod, .Tav, .He],
    [.Alef, .Zayin, .Lamed],
    [.Vav, .Lamed, .Het, .Nun, .Nun, .Yod, .He],
    [.Mem, .Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.Het, .Bet, .Resh, .Vav, .He, .Yod],
    [.Mem, .Lamed, .Tav, .Alef],
    [.He, .Vav, .Dalet, .Ayin]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 49 ∧ verseTotal .Hebrew v0_37 = 2270 := ⟨rfl, rfl⟩

/-- Daniel 2:18 (Pym 66, 2636). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Mem, .Yod, .NunFinal],
    [.Lamed, .Mem, .Bet, .Ayin, .Alef],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Resh, .Zayin, .He],
    [.Dalet, .Nun, .He],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .He, .Bet, .Dalet, .Vav, .NunFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Het, .Bet, .Resh, .Vav, .He, .Yod],
    [.Ayin, .MemFinal],
    [.Shin, .Alef, .Resh],
    [.Het, .Kaf, .Yod, .Mem, .Yod],
    [.Bet, .Bet, .Lamed]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 66 ∧ verseTotal .Hebrew v0_38 = 2636 := ⟨rfl, rfl⟩

/-- Daniel 2:19 (Pym 48, 1363). -/
def v0_39 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Het, .Zayin, .Vav, .Alef],
    [.Dalet, .Yod],
    [.Lamed, .Yod, .Lamed, .Yod, .Alef],
    [.Resh, .Zayin, .He],
    [.Gimel, .Lamed, .Yod],
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Resh, .KafFinal],
    [.Lamed, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 48 ∧ verseTotal .Hebrew v0_39 = 1363 := ⟨rfl, rfl⟩

/-- Daniel 2:20 (Pym 63, 2785). -/
def v0_40 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .Vav, .Alef],
    [.Shin, .Mem, .He],
    [.Dalet, .Yod],
    [.Alef, .Lamed, .He, .Alef],
    [.Mem, .Bet, .Resh, .KafFinal],
    [.Mem, .NunFinal],
    [.Ayin, .Lamed, .Mem, .Alef],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Lamed, .Mem, .Alef],
    [.Dalet, .Yod],
    [.Het, .Kaf, .Mem, .Tav, .Alef],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Lamed, .He],
    [.He, .Yod, .Alef]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 63 ∧ verseTotal .Hebrew v0_40 = 2785 := ⟨rfl, rfl⟩

/-- Daniel 2:21 (Pym 71, 2304). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .He, .Shin, .Nun, .Alef],
    [.Ayin, .Dalet, .Nun, .Yod, .Alef],
    [.Vav, .Zayin, .Mem, .Nun, .Yod, .Alef],
    [.Mem, .He, .Ayin, .Dalet, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Vav, .Mem, .He, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Yod, .He, .Bet],
    [.Het, .Kaf, .Mem, .Tav, .Alef],
    [.Lamed, .Het, .Kaf, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Mem, .Nun, .Dalet, .Ayin, .Alef],
    [.Lamed, .Yod, .Dalet, .Ayin, .Yod],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 71 ∧ verseTotal .Hebrew v0_41 = 2304 := ⟨rfl, rfl⟩

/-- Daniel 2:22 (Pym 42, 3128). -/
def v0_42 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Gimel, .Lamed, .Alef],
    [.Ayin, .Mem, .Yod, .Qof, .Tav, .Alef],
    [.Vav, .Mem, .Samekh, .Tav, .Resh, .Tav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .He],
    [.Bet, .Het, .Shin, .Vav, .Kaf, .Alef],
    [.Vav, .Nun, .He, .Yod, .Resh, .Alef],
    [.Ayin, .Mem, .He],
    [.Shin, .Resh, .Alef]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 42 ∧ verseTotal .Hebrew v0_42 = 3128 := ⟨rfl, rfl⟩

/-- Daniel 2:23 (Pym 80, 4589). -/
def v0_43 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Alef, .Bet, .He, .Tav, .Yod],
    [.Mem, .He, .Vav, .Dalet, .Alef],
    [.Vav, .Mem, .Shin, .Bet, .Het],
    [.Alef, .Nun, .He],
    [.Dalet, .Yod],
    [.Het, .Kaf, .Mem, .Tav, .Alef],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Alef],
    [.Yod, .He, .Bet, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Kaf, .Ayin, .NunFinal],
    [.He, .Vav, .Dalet, .Ayin, .Tav, .Nun, .Yod],
    [.Dalet, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Alef],
    [.Mem, .Nun, .KafFinal],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.He, .Vav, .Dalet, .Ayin, .Tav, .Nun, .Alef]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 80 ∧ verseTotal .Hebrew v0_43 = 4589 := ⟨rfl, rfl⟩

/-- Daniel 2:24 (Pym 99, 3296). -/
def v0_44 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Nun, .He],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Yod, .Vav, .KafFinal],
    [.Dalet, .Yod],
    [.Mem, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .He, .Vav, .Bet, .Dalet, .He],
    [.Lamed, .Het, .Kaf, .Yod, .Mem, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Zayin, .Lamed],
    [.Vav, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Lamed, .Het, .Kaf, .Yod, .Mem, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .He, .Vav, .Bet, .Dalet],
    [.He, .Ayin, .Lamed, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Pe, .Shin, .Resh, .Alef],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Alef, .Het, .Vav, .Alef]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 99 ∧ verseTotal .Hebrew v0_44 = 3296 := ⟨rfl, rfl⟩

/-- Daniel 2:25 (Pym 83, 4012). -/
def v0_45 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Alef, .Resh, .Yod, .Vav, .KafFinal],
    [.Bet, .He, .Tav, .Bet, .He, .Lamed, .He],
    [.He, .Nun, .Ayin, .Lamed],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Dalet, .Yod],
    [.He, .Shin, .Kaf, .Het, .Tav],
    [.Gimel, .Bet, .Resh],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Lamed, .Vav, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Yod, .He, .Vav, .Dalet],
    [.Dalet, .Yod],
    [.Pe, .Shin, .Resh, .Alef],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Yod, .He, .Vav, .Dalet, .Ayin]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 83 ∧ verseTotal .Hebrew v0_45 = 4012 := ⟨rfl, rfl⟩

/-- Daniel 2:26 (Pym 61, 3764). -/
def v0_46 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Yod],
    [.Shin, .Mem, .He],
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.He, .Alef, .Yod, .Tav, .Yod, .KafFinal],
    [.Kaf, .He, .Lamed],
    [.Lamed, .He, .Vav, .Dalet, .Ayin, .Tav, .Nun, .Yod],
    [.Het, .Lamed, .Mem, .Alef],
    [.Dalet, .Yod],
    [.Het, .Zayin, .Yod, .Tav],
    [.Vav, .Pe, .Shin, .Resh, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 61 ∧ verseTotal .Hebrew v0_46 = 3764 := ⟨rfl, rfl⟩

/-- Daniel 2:27 (Pym 71, 2852). -/
def v0_47 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Resh, .Zayin, .He],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Het, .Kaf, .Yod, .Mem, .Yod, .NunFinal],
    [.Alef, .Shin, .Pe, .Yod, .NunFinal],
    [.Het, .Resh, .Tet, .Mem, .Yod, .NunFinal],
    [.Gimel, .Zayin, .Resh, .Yod, .NunFinal],
    [.Yod, .Kaf, .Lamed, .Yod, .NunFinal],
    [.Lamed, .He, .Het, .Vav, .Yod, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 71 ∧ verseTotal .Hebrew v0_47 = 2852 := ⟨rfl, rfl⟩

/-- Daniel 2:28 (Pym 85, 3985). -/
def v0_48 : VerseOf .Hebrew := [
    [.Bet, .Resh, .MemFinal],
    [.Alef, .Yod, .Tav, .Yod],
    [.Alef, .Lamed, .He],
    [.Bet, .Shin, .Mem, .Yod, .Alef],
    [.Gimel, .Lamed, .Alef],
    [.Resh, .Zayin, .Yod, .NunFinal],
    [.Vav, .He, .Vav, .Dalet, .Ayin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .He],
    [.Dalet, .Yod],
    [.Lamed, .He, .Vav, .Alef],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.Yod, .Vav, .Mem, .Yod, .Alef],
    [.Het, .Lamed, .Mem, .KafFinal],
    [.Vav, .Het, .Zayin, .Vav, .Yod],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .KafFinal],
    [.Dalet, .Nun, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 85 ∧ verseTotal .Hebrew v0_48 = 3985 := ⟨rfl, rfl⟩

/-- Daniel 2:29 (Pym 61, 2424). -/
def v0_49 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Tav, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Resh, .Ayin, .Yod, .Vav, .Nun, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .KafFinal],
    [.Samekh, .Lamed, .Qof, .Vav],
    [.Mem, .He],
    [.Dalet, .Yod],
    [.Lamed, .He, .Vav, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Nun, .He],
    [.Vav, .Gimel, .Lamed, .Alef],
    [.Resh, .Zayin, .Yod, .Alef],
    [.He, .Vav, .Dalet, .Ayin, .KafFinal],
    [.Mem, .He],
    [.Dalet, .Yod],
    [.Lamed, .He, .Vav, .Alef]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 61 ∧ verseTotal .Hebrew v0_49 = 2424 := ⟨rfl, rfl⟩

/-- Daniel 2:30 (Pym 80, 3722). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .He],
    [.Lamed, .Alef],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Dalet, .Yod],
    [.Alef, .Yod, .Tav, .Yod],
    [.Bet, .Yod],
    [.Mem, .NunFinal],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Yod, .Alef],
    [.Resh, .Zayin, .Alef],
    [.Dalet, .Nun, .He],
    [.Gimel, .Lamed, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Dalet, .Yod],
    [.Pe, .Shin, .Resh, .Alef],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Yod, .He, .Vav, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Resh, .Ayin, .Yod, .Vav, .Nun, .Yod],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Tav, .Nun, .Dalet, .Ayin]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 80 ∧ verseTotal .Hebrew v0_50 = 3722 := ⟨rfl, rfl⟩

/-- Daniel 2:31 (Pym 62, 3200). -/
def v0_51 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Tav, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Vav, .Alef, .Lamed, .Vav],
    [.Tsadi, .Lamed, .MemFinal],
    [.Het, .Dalet],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Tsadi, .Lamed, .Mem, .Alef],
    [.Dalet, .Kaf, .NunFinal],
    [.Resh, .Bet],
    [.Vav, .Zayin, .Yod, .Vav, .He],
    [.Yod, .Tav, .Yod, .Resh],
    [.Qof, .Alef, .MemFinal],
    [.Lamed, .Qof, .Bet, .Lamed, .KafFinal],
    [.Vav, .Resh, .Vav, .He],
    [.Dalet, .Het, .Yod, .Lamed]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 62 ∧ verseTotal .Hebrew v0_51 = 3200 := ⟨rfl, rfl⟩

/-- Daniel 2:32 (Pym 51, 2367). -/
def v0_52 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Tsadi, .Lamed, .Mem, .Alef],
    [.Resh, .Alef, .Shin, .He],
    [.Dalet, .Yod],
    [.Dalet, .He, .Bet],
    [.Tet, .Bet],
    [.Het, .Dalet, .Vav, .He, .Yod],
    [.Vav, .Dalet, .Resh, .Ayin, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Ayin, .Vav, .He, .Yod],
    [.Vav, .Yod, .Resh, .Kaf, .Tav, .He],
    [.Dalet, .Yod],
    [.Nun, .Het, .Shin]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 51 ∧ verseTotal .Hebrew v0_52 = 2367 := ⟨rfl, rfl⟩

/-- Daniel 2:33 (Pym 39, 1807). -/
def v0_53 : VerseOf .Hebrew := [
    [.Shin, .Qof, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Vav, .He, .Yod],
    [.Mem, .Nun, .He, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed],
    [.Vav, .Mem, .Nun, .He, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Het, .Samekh, .PeFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 39 ∧ verseTotal .Hebrew v0_53 = 1807 := ⟨rfl, rfl⟩

/-- Daniel 2:34 (Pym 67, 3820). -/
def v0_54 : VerseOf .Hebrew := [
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.He, .Tav, .Gimel, .Zayin, .Resh, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Yod, .Dalet, .Yod, .NunFinal],
    [.Vav, .Mem, .Het, .Tav],
    [.Lamed, .Tsadi, .Lamed, .Mem, .Alef],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Vav, .Het, .Samekh, .Pe, .Alef],
    [.Vav, .He, .Dalet, .Qof, .Tav],
    [.He, .Mem, .Vav, .NunFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 67 ∧ verseTotal .Hebrew v0_54 = 3820 := ⟨rfl, rfl⟩

/-- Daniel 2:35 (Pym 114, 6516). -/
def v0_55 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Qof, .Vav],
    [.Kaf, .Het, .Dalet, .He],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Het, .Samekh, .Pe, .Alef],
    [.Nun, .Het, .Shin, .Alef],
    [.Kaf, .Samekh, .Pe, .Alef],
    [.Vav, .Dalet, .He, .Bet, .Alef],
    [.Vav, .He, .Vav, .Vav],
    [.Kaf, .Ayin, .Vav, .Resh],
    [.Mem, .NunFinal],
    [.Alef, .Dalet, .Resh, .Yod],
    [.Qof, .Yod, .Tet],
    [.Vav, .Nun, .Shin, .Alef],
    [.He, .Mem, .Vav, .NunFinal],
    [.Resh, .Vav, .Het, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Tav, .Resh],
    [.Lamed, .Alef],
    [.He, .Shin, .Tav, .Kaf, .Het],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Vav, .Alef, .Bet, .Nun, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Het, .Tav],
    [.Lamed, .Tsadi, .Lamed, .Mem, .Alef],
    [.He, .Vav, .Tav],
    [.Lamed, .Tet, .Vav, .Resh],
    [.Resh, .Bet],
    [.Vav, .Mem, .Lamed, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Ayin, .Alef]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 114 ∧ verseTotal .Hebrew v0_55 = 6516 := ⟨rfl, rfl⟩

/-- Daniel 2:36 (Pym 23, 1255). -/
def v0_56 : VerseOf .Hebrew := [
    [.Dalet, .Nun, .He],
    [.Het, .Lamed, .Mem, .Alef],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Nun, .Alef, .Mem, .Resh],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 23 ∧ verseTotal .Hebrew v0_56 = 1255 := ⟨rfl, rfl⟩

/-- Daniel 2:37 (Pym 50, 2726). -/
def v0_57 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Tav, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Het, .Samekh, .Nun, .Alef],
    [.Vav, .Tav, .Qof, .Pe, .Alef],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 50 ∧ verseTotal .Hebrew v0_57 = 2726 := ⟨rfl, rfl⟩

/-- Daniel 2:38 (Pym 69, 3427). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Dalet, .Yod],
    [.Dalet, .Alef, .Resh, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Alef],
    [.Het, .Yod, .Vav, .Tav],
    [.Bet, .Resh, .Alef],
    [.Vav, .Ayin, .Vav, .PeFinal],
    [.Shin, .Mem, .Yod, .Alef],
    [.Yod, .He, .Bet],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .He, .Shin, .Lamed, .Tet, .KafFinal],
    [.Bet, .Kaf, .Lamed, .He, .Vav, .NunFinal],
    [.Alef, .Nun, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Resh, .Alef, .Shin, .He],
    [.Dalet, .Yod],
    [.Dalet, .He, .Bet, .Alef]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 69 ∧ verseTotal .Hebrew v0_58 = 3427 := ⟨rfl, rfl⟩

/-- Daniel 2:39 (Pym 58, 4493). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav, .Resh, .KafFinal],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Resh, .Ayin, .Alef],
    [.Mem, .Nun, .KafFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav],
    [.Tav, .Lamed, .Yod, .Tav, .Yod, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Yod],
    [.Nun, .Het, .Shin, .Alef],
    [.Dalet, .Yod],
    [.Tav, .Shin, .Lamed, .Tet],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .Ayin, .Alef]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 58 ∧ verseTotal .Hebrew v0_59 = 4493 := ⟨rfl, rfl⟩

/-- Daniel 2:40 (Pym 75, 4861). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Kaf, .Vav],
    [.Resh, .Bet, .Yod, .Ayin, .Yod, .He],
    [.Tav, .He, .Vav, .Alef],
    [.Tav, .Qof, .Yod, .Pe, .He],
    [.Kaf, .Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Mem, .He, .Dalet, .Qof],
    [.Vav, .Het, .Shin, .Lamed],
    [.Kaf, .Lamed, .Alef],
    [.Vav, .Kaf, .Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Resh, .Ayin, .Ayin],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .Yod, .NunFinal],
    [.Tav, .Dalet, .Qof],
    [.Vav, .Tav, .Resh, .Ayin]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 75 ∧ verseTotal .Hebrew v0_60 = 4861 := ⟨rfl, rfl⟩

/-- Daniel 2:41 (Pym 106, 5475). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Yod],
    [.Het, .Zayin, .Yod, .Tav, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .Alef],
    [.Vav, .Alef, .Tsadi, .Bet, .Ayin, .Tav, .Alef],
    [.Mem, .Nun, .He, .Vav, .NunFinal],
    [.Het, .Samekh, .PeFinal],
    [.Dalet, .Yod],
    [.Pe, .Het, .Resh],
    [.Vav, .Mem, .Nun, .He, .Vav, .NunFinal],
    [.Pe, .Resh, .Zayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Pe, .Lamed, .Yod, .Gimel, .He],
    [.Tav, .He, .Vav, .He],
    [.Vav, .Mem, .NunFinal],
    [.Nun, .Tsadi, .Bet, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Lamed, .He, .Vav, .Alef],
    [.Bet, .He],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Het, .Zayin, .Yod, .Tav, .He],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Mem, .Ayin, .Resh, .Bet],
    [.Bet, .Het, .Samekh, .PeFinal],
    [.Tet, .Yod, .Nun, .Alef]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 106 ∧ verseTotal .Hebrew v0_61 = 5475 := ⟨rfl, rfl⟩

/-- Daniel 2:42 (Pym 62, 4908). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tsadi, .Bet, .Ayin, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Alef],
    [.Mem, .Nun, .He, .Vav, .NunFinal],
    [.Pe, .Resh, .Zayin, .Lamed],
    [.Vav, .Mem, .Nun, .He, .Vav, .NunFinal],
    [.Het, .Samekh, .PeFinal],
    [.Mem, .NunFinal],
    [.Qof, .Tsadi, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Tav, .He, .Vav, .He],
    [.Tav, .Qof, .Yod, .Pe, .He],
    [.Vav, .Mem, .Nun, .He],
    [.Tav, .He, .Vav, .He],
    [.Tav, .Bet, .Yod, .Resh, .He]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 62 ∧ verseTotal .Hebrew v0_62 = 4908 := ⟨rfl, rfl⟩

/-- Daniel 2:43 (Pym 85, 4665). -/
def v0_63 : VerseOf .Hebrew := [
    [.Dalet, .Yod],
    [.Het, .Zayin, .Yod, .Tav],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Mem, .Ayin, .Resh, .Bet],
    [.Bet, .Het, .Samekh, .PeFinal],
    [.Tet, .Yod, .Nun, .Alef],
    [.Mem, .Tav, .Ayin, .Resh, .Bet, .Yod, .NunFinal],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Bet, .Zayin, .Resh, .Ayin],
    [.Alef, .Nun, .Shin, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Dalet, .Bet, .Qof, .Yod, .NunFinal],
    [.Dalet, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Dalet, .Nun, .He],
    [.He, .Alef],
    [.Kaf, .Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Lamed, .Alef],
    [.Mem, .Tav, .Ayin, .Resh, .Bet],
    [.Ayin, .MemFinal],
    [.Het, .Samekh, .Pe, .Alef]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 85 ∧ verseTotal .Hebrew v0_63 = 4665 := ⟨rfl, rfl⟩

/-- Daniel 2:44 (Pym 105, 6701). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .Mem, .Yod, .He, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .Alef],
    [.Alef, .Nun, .Vav, .NunFinal],
    [.Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Dalet, .Yod],
    [.Lamed, .Ayin, .Lamed, .Mem, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Het, .Bet, .Lamed],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Het, .Resh, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Bet, .Qof],
    [.Tav, .Dalet, .Qof],
    [.Vav, .Tav, .Samekh, .Yod, .PeFinal],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Vav, .He, .Yod, .Alef],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Mem, .Yod, .Alef]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 105 ∧ verseTotal .Hebrew v0_64 = 6701 := ⟨rfl, rfl⟩

/-- Daniel 2:45 (Pym 111, 5352). -/
def v0_65 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Het, .Zayin, .Yod, .Tav],
    [.Dalet, .Yod],
    [.Mem, .Tet, .Vav, .Resh, .Alef],
    [.Alef, .Tav, .Gimel, .Zayin, .Resh, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Yod, .Dalet, .Yod, .NunFinal],
    [.Vav, .He, .Dalet, .Qof, .Tav],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Nun, .Het, .Shin, .Alef],
    [.Het, .Samekh, .Pe, .Alef],
    [.Kaf, .Samekh, .Pe, .Alef],
    [.Vav, .Dalet, .He, .Bet, .Alef],
    [.Alef, .Lamed, .He],
    [.Resh, .Bet],
    [.He, .Vav, .Dalet, .Ayin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Mem, .He],
    [.Dalet, .Yod],
    [.Lamed, .He, .Vav, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Nun, .He],
    [.Vav, .Yod, .Tsadi, .Yod, .Bet],
    [.Het, .Lamed, .Mem, .Alef],
    [.Vav, .Mem, .He, .Yod, .Mem, .NunFinal],
    [.Pe, .Shin, .Resh, .He]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 111 ∧ verseTotal .Hebrew v0_65 = 5352 := ⟨rfl, rfl⟩

/-- Daniel 2:46 (Pym 60, 1882). -/
def v0_66 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Nun, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Nun, .Pe, .Vav, .He, .Yod],
    [.Vav, .Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Samekh, .Gimel, .Dalet],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Vav, .Nun, .Yod, .Het, .Het, .Yod, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Samekh, .Kaf, .He],
    [.Lamed, .He]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 60 ∧ verseTotal .Hebrew v0_66 = 1882 := ⟨rfl, rfl⟩

/-- Daniel 2:47 (Pym 75, 2914). -/
def v0_67 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .NunFinal],
    [.Qof, .Shin, .Tet],
    [.Dalet, .Yod],
    [.Alef, .Lamed, .He, .Kaf, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .He, .Yod, .NunFinal],
    [.Vav, .Mem, .Resh, .Alef],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Vav, .Gimel, .Lamed, .He],
    [.Resh, .Zayin, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .Kaf, .Lamed, .Tav],
    [.Lamed, .Mem, .Gimel, .Lamed, .Alef],
    [.Resh, .Zayin, .He],
    [.Dalet, .Nun, .He]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 75 ∧ verseTotal .Hebrew v0_67 = 2914 := ⟨rfl, rfl⟩

/-- Daniel 2:48 (Pym 75, 3605). -/
def v0_68 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Resh, .Bet, .Yod],
    [.Vav, .Mem, .Tav, .Nun, .NunFinal],
    [.Resh, .Bet, .Resh, .Bet, .NunFinal],
    [.Shin, .Gimel, .Yod, .Alef, .NunFinal],
    [.Yod, .He, .Bet],
    [.Lamed, .He],
    [.Vav, .He, .Shin, .Lamed, .Tet, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Resh, .Bet],
    [.Samekh, .Gimel, .Nun, .Yod, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Kaf, .Yod, .Mem, .Yod],
    [.Bet, .Bet, .Lamed]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 75 ∧ verseTotal .Hebrew v0_68 = 3605 := ⟨rfl, rfl⟩

/-- Daniel 2:49 (Pym 67, 3529). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Ayin, .Alef],
    [.Mem, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Mem, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Yod, .Dalet, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Dalet, .Yod, .Nun, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Vav, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Tav, .Resh, .Ayin],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 67 ∧ verseTotal .Hebrew v0_69 = 3529 := ⟨rfl, rfl⟩

/-- Daniel 3:1 (Pym 68, 4663). -/
def v0_70 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Bet, .Dalet],
    [.Tsadi, .Lamed, .MemFinal],
    [.Dalet, .Yod],
    [.Dalet, .He, .Bet],
    [.Resh, .Vav, .Mem, .He],
    [.Alef, .Mem, .Yod, .NunFinal],
    [.Shin, .Tav, .Yod, .NunFinal],
    [.Pe, .Tav, .Yod, .He],
    [.Alef, .Mem, .Yod, .NunFinal],
    [.Shin, .Tav],
    [.Alef, .Qof, .Yod, .Mem, .He],
    [.Bet, .Bet, .Qof, .Ayin, .Tav],
    [.Dalet, .Vav, .Resh, .Alef],
    [.Bet, .Mem, .Dalet, .Yod, .Nun, .Tav],
    [.Bet, .Bet, .Lamed]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 68 ∧ verseTotal .Hebrew v0_70 = 4663 := ⟨rfl, rfl⟩

/-- Daniel 3:2 (Pym 112, 7542). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Mem, .Kaf, .Nun, .Shin],
    [.Lamed, .Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .Alef],
    [.Samekh, .Gimel, .Nun, .Yod, .Alef],
    [.Vav, .Pe, .Het, .Vav, .Tav, .Alef],
    [.Alef, .Dalet, .Resh, .Gimel, .Zayin, .Resh, .Yod, .Alef],
    [.Gimel, .Dalet, .Bet, .Resh, .Yod, .Alef],
    [.Dalet, .Tav, .Bet, .Resh, .Yod, .Alef],
    [.Tav, .Pe, .Tav, .Yod, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Lamed, .Tet, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .Nun, .Tav, .Alef],
    [.Lamed, .Mem, .Tav, .Alef],
    [.Lamed, .Het, .Nun, .Kaf, .Tav],
    [.Tsadi, .Lamed, .Mem, .Alef],
    [.Dalet, .Yod],
    [.He, .Qof, .Yod, .MemFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 112 ∧ verseTotal .Hebrew v0_71 = 7542 := ⟨rfl, rfl⟩

/-- Daniel 3:3 (Pym 126, 7802). -/
def v0_72 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Tav, .Kaf, .Nun, .Shin, .Yod, .NunFinal],
    [.Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .Alef],
    [.Samekh, .Gimel, .Nun, .Yod, .Alef],
    [.Vav, .Pe, .Het, .Vav, .Tav, .Alef],
    [.Alef, .Dalet, .Resh, .Gimel, .Zayin, .Resh, .Yod, .Alef],
    [.Gimel, .Dalet, .Bet, .Resh, .Yod, .Alef],
    [.Dalet, .Tav, .Bet, .Resh, .Yod, .Alef],
    [.Tav, .Pe, .Tav, .Yod, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Lamed, .Tet, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .Nun, .Tav, .Alef],
    [.Lamed, .Het, .Nun, .Kaf, .Tav],
    [.Tsadi, .Lamed, .Mem, .Alef],
    [.Dalet, .Yod],
    [.He, .Qof, .Yod, .MemFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Qof, .Alef, .Mem, .Yod, .NunFinal],
    [.Lamed, .Qof, .Bet, .Lamed],
    [.Tsadi, .Lamed, .Mem, .Alef],
    [.Dalet, .Yod],
    [.He, .Qof, .Yod, .MemFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 126 ∧ verseTotal .Hebrew v0_72 = 7802 := ⟨rfl, rfl⟩

/-- Daniel 3:4 (Pym 37, 1608). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Resh, .Vav, .Zayin, .Alef],
    [.Qof, .Resh, .Alef],
    [.Bet, .Het, .Yod, .Lamed],
    [.Lamed, .Kaf, .Vav, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Ayin, .Mem, .Mem, .Yod, .Alef],
    [.Alef, .Mem, .Yod, .Alef],
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .Alef]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 37 ∧ verseTotal .Hebrew v0_73 = 1608 := ⟨rfl, rfl⟩

/-- Daniel 3:5 (Pym 99, 6855). -/
def v0_74 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Dalet, .Nun, .Alef],
    [.Dalet, .Yod],
    [.Tav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Qof, .Lamed],
    [.Qof, .Resh, .Nun, .Alef],
    [.Mem, .Shin, .Resh, .Vav, .Qof, .Yod, .Tav, .Alef],
    [.Qof, .Yod, .Tav, .Resh, .Vav, .Samekh],
    [.Samekh, .Bet, .Kaf, .Alef],
    [.Pe, .Samekh, .Nun, .Tav, .Resh, .Yod, .NunFinal],
    [.Samekh, .Vav, .Mem, .Pe, .Nun, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Nun, .Yod],
    [.Zayin, .Mem, .Resh, .Alef],
    [.Tav, .Pe, .Lamed, .Vav, .NunFinal],
    [.Vav, .Tav, .Samekh, .Gimel, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Tsadi, .Lamed, .MemFinal],
    [.Dalet, .He, .Bet, .Alef],
    [.Dalet, .Yod],
    [.He, .Qof, .Yod, .MemFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 99 ∧ verseTotal .Hebrew v0_74 = 6855 := ⟨rfl, rfl⟩

/-- Daniel 3:6 (Pym 43, 3042). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Lamed],
    [.Vav, .Yod, .Samekh, .Gimel, .Dalet],
    [.Bet, .He],
    [.Shin, .Ayin, .Tav, .Alef],
    [.Yod, .Tav, .Resh, .Mem, .Alef],
    [.Lamed, .Gimel, .Vav, .Alef],
    [.Alef, .Tav, .Vav, .NunFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Yod, .Qof, .Dalet, .Tav, .Alef]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 43 ∧ verseTotal .Hebrew v0_75 = 3042 := ⟨rfl, rfl⟩

/-- Daniel 3:7 (Pym 122, 6413). -/
def v0_76 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Nun, .He],
    [.Bet, .He],
    [.Zayin, .Mem, .Nun, .Alef],
    [.Kaf, .Dalet, .Yod],
    [.Shin, .Mem, .Ayin, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Mem, .Yod, .Alef],
    [.Qof, .Lamed],
    [.Qof, .Resh, .Nun, .Alef],
    [.Mem, .Shin, .Resh, .Vav, .Qof, .Yod, .Tav, .Alef],
    [.Qof, .Yod, .Tav, .Resh, .Samekh],
    [.Shin, .Bet, .Kaf, .Alef],
    [.Pe, .Samekh, .Nun, .Tet, .Resh, .Yod, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Nun, .Yod],
    [.Zayin, .Mem, .Resh, .Alef],
    [.Nun, .Pe, .Lamed, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Mem, .Yod, .Alef],
    [.Alef, .Mem, .Yod, .Alef],
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .Alef],
    [.Samekh, .Gimel, .Dalet, .Yod, .NunFinal],
    [.Lamed, .Tsadi, .Lamed, .MemFinal],
    [.Dalet, .He, .Bet, .Alef],
    [.Dalet, .Yod],
    [.He, .Qof, .Yod, .MemFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 122 ∧ verseTotal .Hebrew v0_76 = 6413 := ⟨rfl, rfl⟩

/-- Daniel 3:8 (Pym 49, 1878). -/
def v0_77 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Nun, .He],
    [.Bet, .He],
    [.Zayin, .Mem, .Nun, .Alef],
    [.Qof, .Resh, .Bet, .Vav],
    [.Gimel, .Bet, .Resh, .Yod, .NunFinal],
    [.Kaf, .Shin, .Dalet, .Alef, .Yod, .NunFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Qof, .Resh, .Tsadi, .Yod, .He, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Alef]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 49 ∧ verseTotal .Hebrew v0_77 = 1878 := ⟨rfl, rfl⟩

/-- Daniel 3:9 (Pym 35, 1325). -/
def v0_78 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Lamed, .Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Ayin, .Lamed, .Mem, .Yod, .NunFinal],
    [.Het, .Yod, .Yod]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 35 ∧ verseTotal .Hebrew v0_78 = 1325 := ⟨rfl, rfl⟩

/-- Daniel 3:10 (Pym 89, 6727). -/
def v0_79 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Tav, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .Mem, .Tav],
    [.Tet, .Ayin, .MemFinal],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin],
    [.Dalet, .Yod],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Qof, .Lamed],
    [.Qof, .Resh, .Nun, .Alef],
    [.Mem, .Shin, .Resh, .Qof, .Yod, .Tav, .Alef],
    [.Qof, .Yod, .Tav, .Resh, .Samekh],
    [.Shin, .Bet, .Kaf, .Alef],
    [.Pe, .Samekh, .Nun, .Tav, .Resh, .Yod, .NunFinal],
    [.Vav, .Samekh, .Yod, .Pe, .Nun, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Nun, .Yod],
    [.Zayin, .Mem, .Resh, .Alef],
    [.Yod, .Pe, .Lamed],
    [.Vav, .Yod, .Samekh, .Gimel, .Dalet],
    [.Lamed, .Tsadi, .Lamed, .MemFinal],
    [.Dalet, .He, .Bet, .Alef]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 89 ∧ verseTotal .Hebrew v0_79 = 6727 := ⟨rfl, rfl⟩

/-- Daniel 3:11 (Pym 37, 2264). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Lamed],
    [.Vav, .Yod, .Samekh, .Gimel, .Dalet],
    [.Yod, .Tav, .Resh, .Mem, .Alef],
    [.Lamed, .Gimel, .Vav, .Alef],
    [.Alef, .Tav, .Vav, .NunFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Yod, .Qof, .Dalet, .Tav, .Alef]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 37 ∧ verseTotal .Hebrew v0_80 = 2264 := ⟨rfl, rfl⟩

/-- Daniel 3:12 (Pym 117, 6140). -/
def v0_81 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Tav, .Yod],
    [.Gimel, .Bet, .Resh, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .Dalet, .Alef, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Mem, .Nun, .Yod, .Tav],
    [.Yod, .Tav, .He, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Yod, .Dalet, .Tav],
    [.Mem, .Dalet, .Yod, .Nun, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Tet, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Pe, .Lamed, .Het, .Yod, .NunFinal],
    [.Vav, .Lamed, .Tsadi, .Lamed, .MemFinal],
    [.Dalet, .He, .Bet, .Alef],
    [.Dalet, .Yod],
    [.He, .Qof, .Yod, .Mem, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Gimel, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 117 ∧ verseTotal .Hebrew v0_81 = 6140 := ⟨rfl, rfl⟩

/-- Daniel 3:13 (Pym 71, 3526). -/
def v0_82 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Bet, .Resh, .Gimel, .Zayin],
    [.Vav, .Het, .Mem, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .He, .Yod, .Tav, .Yod, .He],
    [.Lamed, .Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.He, .Yod, .Tav, .Yod, .Vav],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 71 ∧ verseTotal .Hebrew v0_82 = 3526 := ⟨rfl, rfl⟩

/-- Daniel 3:14 (Pym 79, 3731). -/
def v0_83 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .Vav, .NunFinal],
    [.He, .Tsadi, .Dalet, .Alef],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Tav, .Yod, .Kaf, .Vav, .NunFinal],
    [.Pe, .Lamed, .Het, .Yod, .NunFinal],
    [.Vav, .Lamed, .Tsadi, .Lamed, .MemFinal],
    [.Dalet, .He, .Bet, .Alef],
    [.Dalet, .Yod],
    [.He, .Qof, .Yod, .Mem, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Gimel, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 79 ∧ verseTotal .Hebrew v0_83 = 3731 := ⟨rfl, rfl⟩

/-- Daniel 3:15 (Pym 169, 12631). -/
def v0_84 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .NunFinal],
    [.He, .NunFinal],
    [.Alef, .Yod, .Tav, .Yod, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Tav, .Yod, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Bet, .Ayin, .Dalet, .Nun, .Alef],
    [.Dalet, .Yod],
    [.Tav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Qof, .Lamed],
    [.Qof, .Resh, .Nun, .Alef],
    [.Mem, .Shin, .Resh, .Vav, .Qof, .Yod, .Tav, .Alef],
    [.Qof, .Yod, .Tav, .Resh, .Samekh],
    [.Shin, .Bet, .Kaf, .Alef],
    [.Pe, .Samekh, .Nun, .Tav, .Resh, .Yod, .NunFinal],
    [.Vav, .Samekh, .Vav, .Mem, .Pe, .Nun, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Nun, .Yod],
    [.Zayin, .Mem, .Resh, .Alef],
    [.Tav, .Pe, .Lamed, .Vav, .NunFinal],
    [.Vav, .Tav, .Samekh, .Gimel, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Tsadi, .Lamed, .Mem, .Alef],
    [.Dalet, .Yod],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Vav, .He, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Gimel, .Dalet, .Vav, .NunFinal],
    [.Bet, .He],
    [.Shin, .Ayin, .Tav, .He],
    [.Tav, .Tav, .Resh, .Mem, .Vav, .NunFinal],
    [.Lamed, .Gimel, .Vav, .Alef],
    [.Alef, .Tav, .Vav, .NunFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Yod, .Qof, .Dalet, .Tav, .Alef],
    [.Vav, .Mem, .NunFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He],
    [.Dalet, .Yod],
    [.Yod, .Shin, .Yod, .Zayin, .Bet, .Nun, .Kaf, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.Yod, .Dalet, .Yod]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 169 ∧ verseTotal .Hebrew v0_84 = 12631 := ⟨rfl, rfl⟩

/-- Daniel 3:16 (Pym 65, 4077). -/
def v0_85 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Vav],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Lamed, .Alef],
    [.Het, .Shin, .Het, .Yod, .NunFinal],
    [.Alef, .Nun, .Het, .Nun, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Nun, .He],
    [.Pe, .Tav, .Gimel, .MemFinal],
    [.Lamed, .He, .Tav, .Bet, .Vav, .Tav, .KafFinal]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 65 ∧ verseTotal .Hebrew v0_85 = 4077 := ⟨rfl, rfl⟩

/-- Daniel 3:17 (Pym 65, 3600). -/
def v0_86 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Yod, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Nun, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Nun, .Het, .Nun, .Alef],
    [.Pe, .Lamed, .Het, .Yod, .NunFinal],
    [.Yod, .Kaf, .Lamed],
    [.Lamed, .Shin, .Yod, .Zayin, .Bet, .Vav, .Tav, .Nun, .Alef],
    [.Mem, .NunFinal],
    [.Alef, .Tav, .Vav, .NunFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Yod, .Qof, .Dalet, .Tav, .Alef],
    [.Vav, .Mem, .NunFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Yod, .Shin, .Yod, .Zayin, .Bet]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 65 ∧ verseTotal .Hebrew v0_86 = 3600 := ⟨rfl, rfl⟩

/-- Daniel 3:18 (Pym 62, 2085). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .He, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Yod, .Ayin],
    [.Lamed, .He, .Vav, .Alef],
    [.Lamed, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Tav, .Yod, .Nun, .Alef],
    [.Pe, .Lamed, .Het, .Yod, .NunFinal],
    [.Vav, .Lamed, .Tsadi, .Lamed, .MemFinal],
    [.Dalet, .He, .Bet, .Alef],
    [.Dalet, .Yod],
    [.He, .Qof, .Yod, .Mem, .Tav],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Gimel, .Dalet]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 62 ∧ verseTotal .Hebrew v0_87 = 2085 := ⟨rfl, rfl⟩

/-- Daniel 3:19 (Pym 88, 4786). -/
def v0_88 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.He, .Tav, .Mem, .Lamed, .Yod],
    [.Het, .Mem, .Alef],
    [.Vav, .Tsadi, .Lamed, .MemFinal],
    [.Alef, .Nun, .Pe, .Vav, .He, .Yod],
    [.Alef, .Shin, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Ayin, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Zayin, .Alef],
    [.Lamed, .Alef, .Tav, .Vav, .Nun, .Alef],
    [.Het, .Dalet],
    [.Shin, .Bet, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Yod],
    [.Het, .Zayin, .He],
    [.Lamed, .Mem, .Zayin, .Yod, .He]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 88 ∧ verseTotal .Hebrew v0_88 = 4786 := ⟨rfl, rfl⟩

/-- Daniel 3:20 (Pym 64, 4044). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Gimel, .Bet, .Resh, .Yod, .NunFinal],
    [.Gimel, .Bet, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Dalet, .Yod],
    [.Bet, .Het, .Yod, .Lamed, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Pe, .Tav, .He],
    [.Lamed, .Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Lamed, .Mem, .Resh, .Mem, .Alef],
    [.Lamed, .Alef, .Tav, .Vav, .NunFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Yod, .Qof, .Dalet, .Tav, .Alef]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 64 ∧ verseTotal .Hebrew v0_89 = 4044 := ⟨rfl, rfl⟩

/-- Daniel 3:21 (Pym 73, 4334). -/
def v0_90 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Kaf, .Pe, .Tav, .Vav],
    [.Bet, .Samekh, .Resh, .Bet, .Lamed, .Yod, .He, .Vav, .NunFinal],
    [.Pe, .Tet, .Yod, .Shin, .Yod, .He, .Vav, .NunFinal],
    [.Vav, .Kaf, .Resh, .Bet, .Lamed, .Tav, .He, .Vav, .NunFinal],
    [.Vav, .Lamed, .Bet, .Shin, .Yod, .He, .Vav, .NunFinal],
    [.Vav, .Resh, .Mem, .Yod, .Vav],
    [.Lamed, .Gimel, .Vav, .Alef],
    [.Alef, .Tav, .Vav, .NunFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Yod, .Qof, .Dalet, .Tav, .Alef]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 73 ∧ verseTotal .Hebrew v0_90 = 4334 := ⟨rfl, rfl⟩

/-- Daniel 3:22 (Pym 86, 4570). -/
def v0_91 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Nun, .He],
    [.Mem, .NunFinal],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Mem, .Het, .Tsadi, .Pe, .He],
    [.Vav, .Alef, .Tav, .Vav, .Nun, .Alef],
    [.Alef, .Zayin, .He],
    [.Yod, .Tav, .Yod, .Resh, .Alef],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Dalet, .Yod],
    [.He, .Samekh, .Qof, .Vav],
    [.Lamed, .Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Qof, .Tet, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.Shin, .Bet, .Yod, .Bet, .Alef],
    [.Dalet, .Yod],
    [.Nun, .Vav, .Resh, .Alef]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 86 ∧ verseTotal .Hebrew v0_91 = 4570 := ⟨rfl, rfl⟩

/-- Daniel 3:23 (Pym 57, 4234). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Tav, .Lamed, .Tav, .He, .Vav, .NunFinal],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Lamed, .Gimel, .Vav, .Alef],
    [.Alef, .Tav, .Vav, .NunFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Yod, .Qof, .Dalet, .Tav, .Alef],
    [.Mem, .Kaf, .Pe, .Tav, .Yod, .NunFinal]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 57 ∧ verseTotal .Hebrew v0_92 = 4234 := ⟨rfl, rfl⟩

/-- Daniel 3:24 (Pym 99, 5360). -/
def v0_93 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Tav, .Vav, .He],
    [.Vav, .Qof, .MemFinal],
    [.Bet, .He, .Tav, .Bet, .He, .Lamed, .He],
    [.Ayin, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .Dalet, .Bet, .Resh, .Vav, .He, .Yod],
    [.He, .Lamed, .Alef],
    [.Gimel, .Bet, .Resh, .Yod, .NunFinal],
    [.Tav, .Lamed, .Tav, .Alef],
    [.Resh, .Mem, .Yod, .Nun, .Alef],
    [.Lamed, .Gimel, .Vav, .Alef],
    [.Nun, .Vav, .Resh, .Alef],
    [.Mem, .Kaf, .Pe, .Tav, .Yod, .NunFinal],
    [.Ayin, .Nun, .Yod, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Yod, .Tsadi, .Yod, .Bet, .Alef],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 99 ∧ verseTotal .Hebrew v0_93 = 5360 := ⟨rfl, rfl⟩

/-- Daniel 3:25 (Pym 80, 3443). -/
def v0_94 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Alef],
    [.Alef, .Nun, .He],
    [.Het, .Zayin, .He],
    [.Gimel, .Bet, .Resh, .Yod, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Shin, .Resh, .Yod, .NunFinal],
    [.Mem, .He, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Bet, .Gimel, .Vav, .Alef],
    [.Nun, .Vav, .Resh, .Alef],
    [.Vav, .Het, .Bet, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Tav, .Yod],
    [.Bet, .He, .Vav, .NunFinal],
    [.Vav, .Resh, .Vav, .He],
    [.Dalet, .Yod],
    [.Resh, .Bet, .Yod, .Ayin, .Yod, .Alef],
    [.Dalet, .Mem, .He],
    [.Lamed, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .NunFinal]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 80 ∧ verseTotal .Hebrew v0_94 = 3443 := ⟨rfl, rfl⟩

/-- Daniel 3:26 (Pym 112, 6734). -/
def v0_95 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Qof, .Resh, .Bet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Lamed, .Tav, .Resh, .Ayin],
    [.Alef, .Tav, .Vav, .NunFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Yod, .Qof, .Dalet, .Tav, .Alef],
    [.Ayin, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.Alef, .Lamed, .He, .Alef],
    [.Ayin, .Lamed, .Yod, .Alef],
    [.Pe, .Qof, .Vav],
    [.Vav, .Alef, .Tav, .Vav],
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Nun, .Pe, .Qof, .Yod, .NunFinal],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Mem, .NunFinal],
    [.Gimel, .Vav, .Alef],
    [.Nun, .Vav, .Resh, .Alef]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 112 ∧ verseTotal .Hebrew v0_95 = 6734 := ⟨rfl, rfl⟩

/-- Daniel 3:27 (Pym 116, 7498). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav, .Kaf, .Nun, .Shin, .Yod, .NunFinal],
    [.Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .Alef],
    [.Samekh, .Gimel, .Nun, .Yod, .Alef],
    [.Vav, .Pe, .Het, .Vav, .Tav, .Alef],
    [.Vav, .He, .Dalet, .Bet, .Resh, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Het, .Zayin, .Yod, .NunFinal],
    [.Lamed, .Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Tet],
    [.Nun, .Vav, .Resh, .Alef],
    [.Bet, .Gimel, .Shin, .Mem, .He, .Vav, .NunFinal],
    [.Vav, .Shin, .Ayin, .Resh],
    [.Resh, .Alef, .Shin, .He, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Tav, .Het, .Resh, .KafFinal],
    [.Vav, .Samekh, .Resh, .Bet, .Lamed, .Yod, .He, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Shin, .Nun, .Vav],
    [.Vav, .Resh, .Yod, .Het],
    [.Nun, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .He, .Vav, .NunFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 116 ∧ verseTotal .Hebrew v0_96 = 7498 := ⟨rfl, rfl⟩

/-- Daniel 3:28 (Pym 136, 6019). -/
def v0_97 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Vav, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Yod, .KafFinal],
    [.Alef, .Lamed, .He, .He, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Shin, .Yod, .Zayin, .Bet],
    [.Lamed, .Ayin, .Bet, .Dalet, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.He, .Tav, .Resh, .Het, .Tsadi, .Vav],
    [.Ayin, .Lamed, .Vav, .He, .Yod],
    [.Vav, .Mem, .Lamed, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .He, .Bet, .Vav],
    [.Gimel, .Shin, .Mem, .Yod, .He, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Lamed, .Het, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Gimel, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Lamed, .He, .NunFinal],
    [.Lamed, .Alef, .Lamed, .He, .He, .Vav, .NunFinal]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 136 ∧ verseTotal .Hebrew v0_97 = 6019 := ⟨rfl, rfl⟩

/-- Daniel 3:29 (Pym 116, 6119). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Yod],
    [.Shin, .Yod, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Lamed, .Shin, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .He, .He, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav, .Alef],
    [.He, .Dalet, .Mem, .Yod, .NunFinal],
    [.Yod, .Tav, .Ayin, .Bet, .Dalet],
    [.Vav, .Bet, .Yod, .Tav, .He],
    [.Nun, .Vav, .Lamed, .Yod],
    [.Yod, .Shin, .Tav, .Vav, .He],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Tav, .Yod],
    [.Alef, .Lamed, .He],
    [.Alef, .Het, .Resh, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .Kaf, .Lamed],
    [.Lamed, .He, .Tsadi, .Lamed, .He],
    [.Kaf, .Dalet, .Nun, .He]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 116 ∧ verseTotal .Hebrew v0_98 = 6119 := ⟨rfl, rfl⟩

/-- Daniel 3:30 (Pym 38, 1896). -/
def v0_99 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.He, .Tsadi, .Lamed, .Het],
    [.Lamed, .Shin, .Dalet, .Resh, .KafFinal],
    [.Mem, .Yod, .Shin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Nun, .Gimel, .Vav],
    [.Bet, .Mem, .Dalet, .Yod, .Nun, .Tav],
    [.Bet, .Bet, .Lamed]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 38 ∧ verseTotal .Hebrew v0_99 = 1896 := ⟨rfl, rfl⟩

/-- Daniel 3:31 (Pym 54, 2566). -/
def v0_100 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Mem, .Yod, .Alef],
    [.Alef, .Mem, .Yod, .Alef],
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .Alef, .Resh, .Yod, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .Ayin, .Alef],
    [.Shin, .Lamed, .Mem, .Kaf, .Vav, .NunFinal],
    [.Yod, .Shin, .Gimel, .Alef]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 54 ∧ verseTotal .Hebrew v0_100 = 2566 := ⟨rfl, rfl⟩

/-- Daniel 3:32 (Pym 39, 2030). -/
def v0_101 : VerseOf .Hebrew := [
    [.Alef, .Tav, .Yod, .Alef],
    [.Vav, .Tav, .Mem, .He, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Lamed, .He, .Alef],
    [.Ayin, .Lamed, .Yod, .Alef],
    [.Shin, .Pe, .Resh],
    [.Qof, .Dalet, .Mem, .Yod],
    [.Lamed, .He, .Het, .Vav, .Yod, .He]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 39 ∧ verseTotal .Hebrew v0_101 = 2030 := ⟨rfl, rfl⟩

/-- Daniel 3:33 (Pym 57, 4199). -/
def v0_102 : VerseOf .Hebrew := [
    [.Alef, .Tav, .Vav, .He, .Yod],
    [.Kaf, .Mem, .He],
    [.Resh, .Bet, .Resh, .Bet, .Yod, .NunFinal],
    [.Vav, .Tav, .Mem, .He, .Vav, .He, .Yod],
    [.Kaf, .Mem, .He],
    [.Tav, .Qof, .Yod, .Pe, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Ayin, .Lamed, .MemFinal],
    [.Vav, .Shin, .Lamed, .Tet, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Dalet, .Resh],
    [.Vav, .Dalet, .Resh]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 57 ∧ verseTotal .Hebrew v0_102 = 4199 := ⟨rfl, rfl⟩

/-- Daniel 4:1 (Pym 34, 2111). -/
def v0_103 : VerseOf .Hebrew := [
    [.Alef, .Nun, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Shin, .Lamed, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Bet, .Bet, .Yod, .Tav, .Yod],
    [.Vav, .Resh, .Ayin, .Nun, .NunFinal],
    [.Bet, .He, .Yod, .Kaf, .Lamed, .Yod]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 34 ∧ verseTotal .Hebrew v0_103 = 2111 := ⟨rfl, rfl⟩

/-- Daniel 4:2 (Pym 45, 2324). -/
def v0_104 : VerseOf .Hebrew := [
    [.Het, .Lamed, .MemFinal],
    [.Het, .Zayin, .Yod, .Tav],
    [.Vav, .Yod, .Dalet, .Het, .Lamed, .Nun, .Nun, .Yod],
    [.Vav, .He, .Resh, .He, .Resh, .Yod, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Yod],
    [.Vav, .Het, .Zayin, .Vav, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.Yod, .Bet, .He, .Lamed, .Nun, .Nun, .Yod]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 45 ∧ verseTotal .Hebrew v0_104 = 2324 := ⟨rfl, rfl⟩

/-- Daniel 4:3 (Pym 48, 1999). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Yod],
    [.Shin, .Yod, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Lamed, .He, .Nun, .Ayin, .Lamed, .He],
    [.Qof, .Dalet, .Mem, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Kaf, .Yod, .Mem, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Pe, .Shin, .Resh],
    [.Het, .Lamed, .Mem, .Alef],
    [.Yod, .He, .Vav, .Dalet, .Ayin, .Nun, .Nun, .Yod]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 48 ∧ verseTotal .Hebrew v0_105 = 1999 := ⟨rfl, rfl⟩

/-- Daniel 4:4 (Pym 66, 2923). -/
def v0_106 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Lamed, .Lamed, .Yod, .NunFinal],
    [.Het, .Resh, .Tet, .Mem, .Yod, .Alef],
    [.Alef, .Shin, .Pe, .Yod, .Alef],
    [.Kaf, .Shin, .Dalet, .Yod, .Alef],
    [.Vav, .Gimel, .Zayin, .Resh, .Yod, .Alef],
    [.Vav, .Het, .Lamed, .Mem, .Alef],
    [.Alef, .Mem, .Resh],
    [.Alef, .Nun, .He],
    [.Qof, .Dalet, .Mem, .Yod, .He, .Vav, .NunFinal],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Lamed, .Alef],
    [.Mem, .He, .Vav, .Dalet, .Ayin, .Yod, .NunFinal],
    [.Lamed, .Yod]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 66 ∧ verseTotal .Hebrew v0_106 = 2923 := ⟨rfl, rfl⟩

/-- Daniel 4:5 (Pym 72, 3797). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Het, .Resh, .Yod, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Dalet, .Mem, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Yod],
    [.Shin, .Mem, .He],
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.Kaf, .Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Vav, .Dalet, .Yod],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .NunFinal],
    [.Qof, .Dalet, .Yod, .Shin, .Yod, .NunFinal],
    [.Bet, .He],
    [.Vav, .Het, .Lamed, .Mem, .Alef],
    [.Qof, .Dalet, .Mem, .Vav, .He, .Yod],
    [.Alef, .Mem, .Resh, .Tav]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 72 ∧ verseTotal .Hebrew v0_107 = 3797 := ⟨rfl, rfl⟩

/-- Daniel 4:6 (Pym 76, 4321). -/
def v0_108 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.Resh, .Bet],
    [.Het, .Resh, .Tet, .Mem, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Nun, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Dalet, .Yod],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .NunFinal],
    [.Qof, .Dalet, .Yod, .Shin, .Yod, .NunFinal],
    [.Bet, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Resh, .Zayin],
    [.Lamed, .Alef],
    [.Alef, .Nun, .Samekh],
    [.Lamed, .KafFinal],
    [.Het, .Zayin, .Vav, .Yod],
    [.Het, .Lamed, .Mem, .Yod],
    [.Dalet, .Yod],
    [.Het, .Zayin, .Yod, .Tav],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Alef, .Mem, .Resh]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 76 ∧ verseTotal .Hebrew v0_108 = 4321 := ⟨rfl, rfl⟩

/-- Daniel 4:7 (Pym 48, 2450). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Het, .Zayin, .Vav, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Yod],
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Vav, .Alef, .Lamed, .Vav],
    [.Alef, .Yod, .Lamed, .NunFinal],
    [.Bet, .Gimel, .Vav, .Alef],
    [.Alef, .Resh, .Ayin, .Alef],
    [.Vav, .Resh, .Vav, .Mem, .He],
    [.Shin, .Gimel, .Yod, .Alef]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 48 ∧ verseTotal .Hebrew v0_109 = 2450 := ⟨rfl, rfl⟩

/-- Daniel 4:8 (Pym 42, 2513). -/
def v0_110 : VerseOf .Hebrew := [
    [.Resh, .Bet, .He],
    [.Alef, .Yod, .Lamed, .Nun, .Alef],
    [.Vav, .Tav, .Qof, .PeFinal],
    [.Vav, .Resh, .Vav, .Mem, .He],
    [.Yod, .Mem, .Tet, .Alef],
    [.Lamed, .Shin, .Mem, .Yod, .Alef],
    [.Vav, .Het, .Zayin, .Vav, .Tav, .He],
    [.Lamed, .Samekh, .Vav, .PeFinal],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Ayin, .Alef]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 42 ∧ verseTotal .Hebrew v0_110 = 2513 := ⟨rfl, rfl⟩

/-- Daniel 4:9 (Pym 81, 5616). -/
def v0_111 : VerseOf .Hebrew := [
    [.Ayin, .Pe, .Yod, .He],
    [.Shin, .Pe, .Yod, .Resh],
    [.Vav, .Alef, .Nun, .Bet, .He],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Vav, .Mem, .Zayin, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed, .Alef],
    [.Bet, .He],
    [.Tav, .Het, .Tav, .Vav, .He, .Yod],
    [.Tav, .Tet, .Lamed, .Lamed],
    [.Het, .Yod, .Vav, .Tav],
    [.Bet, .Resh, .Alef],
    [.Vav, .Bet, .Ayin, .Nun, .Pe, .Vav, .He, .Yod],
    [.Yod, .Dalet, .Resh, .Vav, .NunFinal],
    [.Tsadi, .Pe, .Resh, .Yod],
    [.Shin, .Mem, .Yod, .Alef],
    [.Vav, .Mem, .Nun, .He],
    [.Yod, .Tav, .Zayin, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh, .Alef]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 81 ∧ verseTotal .Hebrew v0_111 = 5616 := ⟨rfl, rfl⟩

/-- Daniel 4:10 (Pym 44, 3099). -/
def v0_112 : VerseOf .Hebrew := [
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Bet, .Het, .Zayin, .Vav, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Yod],
    [.Vav, .Alef, .Lamed, .Vav],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Qof, .Dalet, .Yod, .Shin],
    [.Mem, .NunFinal],
    [.Shin, .Mem, .Yod, .Alef],
    [.Nun, .Het, .Tav]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 44 ∧ verseTotal .Hebrew v0_112 = 3099 := ⟨rfl, rfl⟩

/-- Daniel 4:11 (Pym 79, 4830). -/
def v0_113 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef],
    [.Bet, .Het, .Yod, .Lamed],
    [.Vav, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Gimel, .Dalet, .Vav],
    [.Alef, .Yod, .Lamed, .Nun, .Alef],
    [.Vav, .Qof, .Tsadi, .Tsadi, .Vav],
    [.Ayin, .Nun, .Pe, .Vav, .He, .Yod],
    [.Alef, .Tav, .Resh, .Vav],
    [.Ayin, .Pe, .Yod, .He],
    [.Vav, .Bet, .Dalet, .Resh, .Vav],
    [.Alef, .Nun, .Bet, .He],
    [.Tav, .Nun, .Dalet],
    [.Het, .Yod, .Vav, .Tav, .Alef],
    [.Mem, .NunFinal],
    [.Tav, .Het, .Tav, .Vav, .He, .Yod],
    [.Vav, .Tsadi, .Pe, .Resh, .Yod, .Alef],
    [.Mem, .NunFinal],
    [.Ayin, .Nun, .Pe, .Vav, .He, .Yod]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 79 ∧ verseTotal .Hebrew v0_113 = 4830 := ⟨rfl, rfl⟩

/-- Daniel 4:12 (Pym 80, 5619). -/
def v0_114 : VerseOf .Hebrew := [
    [.Bet, .Resh, .MemFinal],
    [.Ayin, .Qof, .Resh],
    [.Shin, .Resh, .Shin, .Vav, .He, .Yod],
    [.Bet, .Alef, .Resh, .Ayin, .Alef],
    [.Shin, .Bet, .Qof, .Vav],
    [.Vav, .Bet, .Alef, .Samekh, .Vav, .Resh],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed],
    [.Vav, .Nun, .Het, .Shin],
    [.Bet, .Dalet, .Tav, .Alef, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Resh, .Alef],
    [.Vav, .Bet, .Tet, .Lamed],
    [.Shin, .Mem, .Yod, .Alef],
    [.Yod, .Tsadi, .Tet, .Bet, .Ayin],
    [.Vav, .Ayin, .MemFinal],
    [.Het, .Yod, .Vav, .Tav, .Alef],
    [.Het, .Lamed, .Qof, .He],
    [.Bet, .Ayin, .Shin, .Bet],
    [.Alef, .Resh, .Ayin, .Alef]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 80 ∧ verseTotal .Hebrew v0_114 = 5619 := ⟨rfl, rfl⟩

/-- Daniel 4:13 (Pym 52, 2306). -/
def v0_115 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Bet, .He],
    [.Mem, .NunFinal],
    [.Alef, .Nun, .Vav, .Shin, .Alef],
    [.Yod, .Shin, .Nun, .Vav, .NunFinal],
    [.Vav, .Lamed, .Bet, .Bet],
    [.Het, .Yod, .Vav, .He],
    [.Yod, .Tav, .Yod, .He, .Bet],
    [.Lamed, .He],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Ayin, .Dalet, .Nun, .Yod, .NunFinal],
    [.Yod, .Het, .Lamed, .Pe, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Vav, .He, .Yod]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 52 ∧ verseTotal .Hebrew v0_115 = 2306 := ⟨rfl, rfl⟩

/-- Daniel 4:14 (Pym 102, 7062). -/
def v0_116 : VerseOf .Hebrew := [
    [.Bet, .Gimel, .Zayin, .Resh, .Tav],
    [.Ayin, .Yod, .Resh, .Yod, .NunFinal],
    [.Pe, .Tav, .Gimel, .Mem, .Alef],
    [.Vav, .Mem, .Alef, .Mem, .Resh],
    [.Qof, .Dalet, .Yod, .Shin, .Yod, .NunFinal],
    [.Shin, .Alef, .Lamed, .Tav, .Alef],
    [.Ayin, .Dalet],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Dalet, .Yod],
    [.Yod, .Nun, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Het, .Yod, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Yod, .Tet],
    [.Ayin, .Lamed, .Yod, .Alef],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Nun, .Vav, .Shin, .Alef],
    [.Vav, .Lamed, .Mem, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .Tsadi, .Bet, .Alef],
    [.Yod, .Tav, .Nun, .Nun, .He],
    [.Vav, .Shin, .Pe, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 102 ∧ verseTotal .Hebrew v0_116 = 7062 := ⟨rfl, rfl⟩

/-- Daniel 4:15 (Pym 110, 6532). -/
def v0_117 : VerseOf .Hebrew := [
    [.Dalet, .Nun, .He],
    [.Het, .Lamed, .Mem, .Alef],
    [.Het, .Zayin, .Yod, .Tav],
    [.Alef, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Vav, .Alef, .Nun, .Tav, .He],
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.Pe, .Shin, .Resh, .Alef],
    [.Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Het, .Kaf, .Yod, .Mem, .Yod],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Yod, .NunFinal],
    [.Pe, .Shin, .Resh, .Alef],
    [.Lamed, .He, .Vav, .Dalet, .Ayin, .Tav, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Tav, .He],
    [.Kaf, .He, .Lamed],
    [.Dalet, .Yod],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .NunFinal],
    [.Qof, .Dalet, .Yod, .Shin, .Yod, .NunFinal],
    [.Bet, .KafFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 110 ∧ verseTotal .Hebrew v0_117 = 6532 := ⟨rfl, rfl⟩

/-- Daniel 4:16 (Pym 119, 7328). -/
def v0_118 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Yod],
    [.Shin, .Mem, .He],
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.Alef, .Shin, .Tav, .Vav, .Mem, .MemFinal],
    [.Kaf, .Shin, .Ayin, .He],
    [.Het, .Dalet, .He],
    [.Vav, .Resh, .Ayin, .Yod, .Nun, .He, .Yod],
    [.Yod, .Bet, .He, .Lamed, .Nun, .He],
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.Het, .Lamed, .Mem, .Alef],
    [.Vav, .Pe, .Shin, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Yod, .Bet, .He, .Lamed, .KafFinal],
    [.Ayin, .Nun, .He],
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .Resh, .Alef, .Yod],
    [.Het, .Lamed, .Mem, .Alef],
    [.Lamed, .Shin, .Nun, .Alef, .Yod, .KafFinal],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Lamed, .Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 119 ∧ verseTotal .Hebrew v0_118 = 7328 := ⟨rfl, rfl⟩

/-- Daniel 4:17 (Pym 47, 2820). -/
def v0_119 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Lamed, .Nun, .Alef],
    [.Dalet, .Yod],
    [.Het, .Zayin, .Yod, .Tav],
    [.Dalet, .Yod],
    [.Resh, .Bet, .He],
    [.Vav, .Tav, .Qof, .PeFinal],
    [.Vav, .Resh, .Vav, .Mem, .He],
    [.Yod, .Mem, .Tet, .Alef],
    [.Lamed, .Shin, .Mem, .Yod, .Alef],
    [.Vav, .Het, .Zayin, .Vav, .Tav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Resh, .Ayin, .Alef]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 47 ∧ verseTotal .Hebrew v0_119 = 2820 := ⟨rfl, rfl⟩

/-- Daniel 4:18 (Pym 67, 4792). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Pe, .Yod, .He],
    [.Shin, .Pe, .Yod, .Resh],
    [.Vav, .Alef, .Nun, .Bet, .He],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Vav, .Mem, .Zayin, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed, .Alef],
    [.Bet, .He],
    [.Tav, .Het, .Tav, .Vav, .He, .Yod],
    [.Tav, .Dalet, .Vav, .Resh],
    [.Het, .Yod, .Vav, .Tav],
    [.Bet, .Resh, .Alef],
    [.Vav, .Bet, .Ayin, .Nun, .Pe, .Vav, .He, .Yod],
    [.Yod, .Shin, .Kaf, .Nun, .NunFinal],
    [.Tsadi, .Pe, .Resh, .Yod],
    [.Shin, .Mem, .Yod, .Alef]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 67 ∧ verseTotal .Hebrew v0_120 = 4792 := ⟨rfl, rfl⟩

/-- Daniel 4:19 (Pym 54, 5106). -/
def v0_121 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Resh, .Bet, .Yod, .Tav],
    [.Vav, .Tav, .Qof, .Pe, .Tav],
    [.Vav, .Resh, .Bet, .Vav, .Tav, .KafFinal],
    [.Resh, .Bet, .Tav],
    [.Vav, .Mem, .Tet, .Tav],
    [.Lamed, .Shin, .Mem, .Yod, .Alef],
    [.Vav, .Shin, .Lamed, .Tet, .Nun, .KafFinal],
    [.Lamed, .Samekh, .Vav, .PeFinal],
    [.Alef, .Resh, .Ayin, .Alef]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 54 ∧ verseTotal .Hebrew v0_121 = 5106 := ⟨rfl, rfl⟩

/-- Daniel 4:20 (Pym 144, 8278). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Yod],
    [.Het, .Zayin, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Qof, .Dalet, .Yod, .Shin],
    [.Nun, .Het, .Tav],
    [.Mem, .NunFinal],
    [.Shin, .Mem, .Yod, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Gimel, .Dalet, .Vav],
    [.Alef, .Yod, .Lamed, .Nun, .Alef],
    [.Vav, .Het, .Bet, .Lamed, .Vav, .He, .Yod],
    [.Bet, .Resh, .MemFinal],
    [.Ayin, .Qof, .Resh],
    [.Shin, .Resh, .Shin, .Vav, .He, .Yod],
    [.Bet, .Alef, .Resh, .Ayin, .Alef],
    [.Shin, .Bet, .Qof, .Vav],
    [.Vav, .Bet, .Alef, .Samekh, .Vav, .Resh],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed],
    [.Vav, .Nun, .Het, .Shin],
    [.Bet, .Dalet, .Tav, .Alef, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Resh, .Alef],
    [.Vav, .Bet, .Tet, .Lamed],
    [.Shin, .Mem, .Yod, .Alef],
    [.Yod, .Tsadi, .Tet, .Bet, .Ayin],
    [.Vav, .Ayin, .MemFinal],
    [.Het, .Yod, .Vav, .Tav],
    [.Bet, .Resh, .Alef],
    [.Het, .Lamed, .Qof, .He],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Shin, .Bet, .Ayin, .He],
    [.Ayin, .Dalet, .Nun, .Yod, .NunFinal],
    [.Yod, .Het, .Lamed, .Pe, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Vav, .He, .Yod]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 144 ∧ verseTotal .Hebrew v0_122 = 8278 := ⟨rfl, rfl⟩

/-- Daniel 4:21 (Pym 38, 2379). -/
def v0_123 : VerseOf .Hebrew := [
    [.Dalet, .Nun, .He],
    [.Pe, .Shin, .Resh, .Alef],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Gimel, .Zayin, .Resh, .Tav],
    [.Ayin, .Lamed, .Yod, .Alef],
    [.He, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Tet, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Resh, .Alef, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 38 ∧ verseTotal .Hebrew v0_123 = 2379 := ⟨rfl, rfl⟩

/-- Daniel 4:22 (Pym 130, 7447). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .KafFinal],
    [.Tet, .Resh, .Dalet, .Yod, .NunFinal],
    [.Mem, .NunFinal],
    [.Alef, .Nun, .Shin, .Alef],
    [.Vav, .Ayin, .MemFinal],
    [.Het, .Yod, .Vav, .Tav],
    [.Bet, .Resh, .Alef],
    [.Lamed, .He, .Vav, .He],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Vav, .Ayin, .Shin, .Bet, .Alef],
    [.Kaf, .Tav, .Vav, .Resh, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.Yod, .Tet, .Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Mem, .Tet, .Lamed],
    [.Shin, .Mem, .Yod, .Alef],
    [.Lamed, .KafFinal],
    [.Mem, .Tsadi, .Bet, .Ayin, .Yod, .NunFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Ayin, .Dalet, .Nun, .Yod, .NunFinal],
    [.Yod, .Het, .Lamed, .Pe, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Tav, .Nun, .Dalet, .Ayin],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Yod, .Tet],
    [.Ayin, .Lamed, .Yod, .Alef],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Nun, .Shin, .Alef],
    [.Vav, .Lamed, .Mem, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .Tsadi, .Bet, .Alef],
    [.Yod, .Tav, .Nun, .Nun, .He]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 130 ∧ verseTotal .Hebrew v0_124 = 7447 := ⟨rfl, rfl⟩

/-- Daniel 4:23 (Pym 58, 4139). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Mem, .Shin, .Bet, .Qof],
    [.Ayin, .Qof, .Resh],
    [.Shin, .Resh, .Shin, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.Alef, .Yod, .Lamed, .Nun, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal],
    [.Lamed, .KafFinal],
    [.Qof, .Yod, .Mem, .He],
    [.Mem, .NunFinal],
    [.Dalet, .Yod],
    [.Tav, .Nun, .Dalet, .Ayin],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Tet, .NunFinal],
    [.Shin, .Mem, .Yod, .Alef]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 58 ∧ verseTotal .Hebrew v0_125 = 4139 := ⟨rfl, rfl⟩

/-- Daniel 4:24 (Pym 62, 3901). -/
def v0_126 : VerseOf .Hebrew := [
    [.Lamed, .He, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Het, .Tet, .Yod, .KafFinal],
    [.Bet, .Tsadi, .Dalet, .Qof, .He],
    [.Pe, .Resh, .Qof],
    [.Vav, .Ayin, .Vav, .Yod, .Tav, .KafFinal],
    [.Bet, .Mem, .Het, .NunFinal],
    [.Ayin, .Nun, .Yod, .NunFinal],
    [.He, .NunFinal],
    [.Tav, .He, .Vav, .Alef],
    [.Alef, .Resh, .Kaf, .He],
    [.Lamed, .Shin, .Lamed, .Vav, .Tav, .KafFinal]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 62 ∧ verseTotal .Hebrew v0_126 = 3901 := ⟨rfl, rfl⟩

/-- Daniel 4:25 (Pym 20, 714). -/
def v0_127 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .Alef],
    [.Mem, .Tet, .Alef],
    [.Ayin, .Lamed],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 20 ∧ verseTotal .Hebrew v0_127 = 714 := ⟨rfl, rfl⟩

/-- Daniel 4:26 (Pym 39, 2899). -/
def v0_128 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Tsadi, .Tav],
    [.Yod, .Resh, .Het, .Yod, .NunFinal],
    [.Tav, .Resh, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Yod, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Mem, .He, .Lamed, .KafFinal],
    [.He, .Vav, .He]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 39 ∧ verseTotal .Hebrew v0_128 = 2899 := ⟨rfl, rfl⟩

/-- Daniel 4:27 (Pym 61, 3507). -/
def v0_129 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Alef],
    [.Dalet, .Alef],
    [.He, .Yod, .Alef],
    [.Bet, .Bet, .Lamed],
    [.Resh, .Bet, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Nun, .He],
    [.Bet, .Nun, .Yod, .Tav, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Bet, .Tav, .Qof, .PeFinal],
    [.Het, .Samekh, .Nun, .Yod],
    [.Vav, .Lamed, .Yod, .Qof, .Resh],
    [.He, .Dalet, .Resh, .Yod]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 61 ∧ verseTotal .Hebrew v0_129 = 3507 := ⟨rfl, rfl⟩

/-- Daniel 4:28 (Pym 56, 3444). -/
def v0_130 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Tav, .Alef],
    [.Bet, .Pe, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Qof, .Lamed],
    [.Mem, .NunFinal],
    [.Shin, .Mem, .Yod, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Lamed, .KafFinal],
    [.Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Ayin, .Dalet, .Tav],
    [.Mem, .Nun, .KafFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 56 ∧ verseTotal .Hebrew v0_130 = 3444 := ⟨rfl, rfl⟩

/-- Daniel 4:29 (Pym 109, 6647). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Alef, .Nun, .Shin, .Alef],
    [.Lamed, .KafFinal],
    [.Tet, .Resh, .Dalet, .Yod, .NunFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Het, .Yod, .Vav, .Tav],
    [.Bet, .Resh, .Alef],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Ayin, .Shin, .Bet, .Alef],
    [.Kaf, .Tav, .Vav, .Resh, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.Yod, .Tet, .Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Ayin, .Dalet, .Nun, .Yod, .NunFinal],
    [.Yod, .Het, .Lamed, .Pe, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Tav, .Nun, .Dalet, .Ayin],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Yod, .Tet],
    [.Ayin, .Lamed, .Yod, .Alef],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Nun, .Shin, .Alef],
    [.Vav, .Lamed, .Mem, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .Tsadi, .Bet, .Alef],
    [.Yod, .Tav, .Nun, .Nun, .He]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 109 ∧ verseTotal .Hebrew v0_131 = 6647 := ⟨rfl, rfl⟩

/-- Daniel 4:30 (Pym 96, 7339). -/
def v0_132 : VerseOf .Hebrew := [
    [.Bet, .He],
    [.Shin, .Ayin, .Tav, .Alef],
    [.Mem, .Lamed, .Tav, .Alef],
    [.Samekh, .Pe, .Tav],
    [.Ayin, .Lamed],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Vav, .Mem, .NunFinal],
    [.Alef, .Nun, .Shin, .Alef],
    [.Tet, .Resh, .Yod, .Dalet],
    [.Vav, .Ayin, .Shin, .Bet, .Alef],
    [.Kaf, .Tav, .Vav, .Resh, .Yod, .NunFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Tet, .Lamed],
    [.Shin, .Mem, .Yod, .Alef],
    [.Gimel, .Shin, .Mem, .He],
    [.Yod, .Tsadi, .Tet, .Bet, .Ayin],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Shin, .Ayin, .Resh, .He],
    [.Kaf, .Nun, .Shin, .Resh, .Yod, .NunFinal],
    [.Resh, .Bet, .He],
    [.Vav, .Tet, .Pe, .Resh, .Vav, .He, .Yod],
    [.Kaf, .Tsadi, .Pe, .Resh, .Yod, .NunFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 96 ∧ verseTotal .Hebrew v0_132 = 7339 := ⟨rfl, rfl⟩

/-- Daniel 4:31 (Pym 102, 7150). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Tsadi, .Tav],
    [.Yod, .Vav, .Mem, .Yod, .He],
    [.Alef, .Nun, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Shin, .Mem, .Yod, .Alef],
    [.Nun, .Tet, .Lamed, .Tav],
    [.Vav, .Mem, .Nun, .Dalet, .Ayin, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Tav, .Vav, .Bet],
    [.Vav, .Lamed, .Ayin, .Lamed, .Yod, .Alef],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Vav, .Lamed, .Het, .Yod],
    [.Ayin, .Lamed, .Mem, .Alef],
    [.Shin, .Bet, .Het, .Tav],
    [.Vav, .He, .Dalet, .Resh, .Tav],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Tet, .Nun, .He],
    [.Shin, .Lamed, .Tet, .NunFinal],
    [.Ayin, .Lamed, .MemFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Ayin, .MemFinal],
    [.Dalet, .Resh],
    [.Vav, .Dalet, .Resh]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 102 ∧ verseTotal .Hebrew v0_133 = 7150 := ⟨rfl, rfl⟩

/-- Daniel 4:32 (Pym 77, 3486). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Alef, .Resh, .Yod],
    [.Alef, .Resh, .Ayin, .Alef],
    [.Kaf, .Lamed, .He],
    [.Het, .Shin, .Yod, .Bet, .Yod, .NunFinal],
    [.Vav, .Kaf, .Mem, .Tsadi, .Bet, .Yod, .He],
    [.Ayin, .Bet, .Dalet],
    [.Bet, .Het, .Yod, .Lamed],
    [.Shin, .Mem, .Yod, .Alef],
    [.Vav, .Dalet, .Alef, .Resh, .Yod],
    [.Alef, .Resh, .Ayin, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Yod, .Tav, .Yod],
    [.Dalet, .Yod],
    [.Yod, .Mem, .Het, .Alef],
    [.Bet, .Yod, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Mem, .He],
    [.Ayin, .Bet, .Dalet, .Tav]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 77 ∧ verseTotal .Hebrew v0_134 = 3486 := ⟨rfl, rfl⟩

/-- Daniel 4:33 (Pym 94, 6307). -/
def v0_135 : VerseOf .Hebrew := [
    [.Bet, .He],
    [.Zayin, .Mem, .Nun, .Alef],
    [.Mem, .Nun, .Dalet, .Ayin, .Yod],
    [.Yod, .Tav, .Vav, .Bet],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Lamed, .Yod, .Qof, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Yod],
    [.He, .Dalet, .Resh, .Yod],
    [.Vav, .Zayin, .Vav, .Yod],
    [.Yod, .Tav, .Vav, .Bet],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Lamed, .Yod],
    [.He, .Dalet, .Bet, .Resh, .Yod],
    [.Vav, .Resh, .Bet, .Resh, .Bet, .Nun, .Yod],
    [.Yod, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Yod],
    [.He, .Tav, .Qof, .Nun, .Tav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Yod, .Tav, .Yod, .Resh, .He],
    [.He, .Vav, .Samekh, .Pe, .Tav],
    [.Lamed, .Yod]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 94 ∧ verseTotal .Hebrew v0_135 = 6307 := ⟨rfl, rfl⟩

/-- Daniel 4:34 (Pym 82, 4021). -/
def v0_136 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .NunFinal],
    [.Alef, .Nun, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Shin, .Bet, .Het],
    [.Vav, .Mem, .Resh, .Vav, .Mem, .MemFinal],
    [.Vav, .Mem, .He, .Dalet, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Bet, .Dalet, .Vav, .He, .Yod],
    [.Qof, .Shin, .Tet],
    [.Vav, .Alef, .Resh, .Het, .Tav, .He],
    [.Dalet, .Yod, .NunFinal],
    [.Vav, .Dalet, .Yod],
    [.Mem, .He, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Bet, .Gimel, .Vav, .He],
    [.Yod, .Kaf, .Lamed],
    [.Lamed, .He, .Shin, .Pe, .Lamed, .He]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 82 ∧ verseTotal .Hebrew v0_136 = 4021 := ⟨rfl, rfl⟩

/-- Daniel 5:1 (Pym 46, 2920). -/
def v0_137 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Shin, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .Het, .MemFinal],
    [.Resh, .Bet],
    [.Lamed, .Resh, .Bet, .Resh, .Bet, .Nun, .Vav, .He, .Yod],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Lamed, .Qof, .Bet, .Lamed],
    [.Alef, .Lamed, .Pe, .Alef],
    [.Het, .Mem, .Resh, .Alef],
    [.Shin, .Tav, .He]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 46 ∧ verseTotal .Hebrew v0_137 = 2920 := ⟨rfl, rfl⟩

/-- Daniel 5:2 (Pym 106, 6101). -/
def v0_138 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Shin, .Alef, .Tsadi, .Resh],
    [.Alef, .Mem, .Resh],
    [.Bet, .Tet, .Ayin, .MemFinal],
    [.Het, .Mem, .Resh, .Alef],
    [.Lamed, .He, .Yod, .Tav, .Yod, .He],
    [.Lamed, .Mem, .Alef, .Nun, .Yod],
    [.Dalet, .He, .Bet, .Alef],
    [.Vav, .Kaf, .Samekh, .Pe, .Alef],
    [.Dalet, .Yod],
    [.He, .Nun, .Pe, .Qof],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Alef, .Bet, .Vav, .He, .Yod],
    [.Mem, .NunFinal],
    [.He, .Yod, .Kaf, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Vav, .NunFinal],
    [.Bet, .He, .Vav, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Resh, .Bet, .Resh, .Bet, .Nun, .Vav, .He, .Yod],
    [.Shin, .Gimel, .Lamed, .Tav, .He],
    [.Vav, .Lamed, .Het, .Nun, .Tav, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 106 ∧ verseTotal .Hebrew v0_138 = 6101 := ⟨rfl, rfl⟩

/-- Daniel 5:3 (Pym 84, 4682). -/
def v0_139 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.He, .Yod, .Tav, .Yod, .Vav],
    [.Mem, .Alef, .Nun, .Yod],
    [.Dalet, .He, .Bet, .Alef],
    [.Dalet, .Yod],
    [.He, .Nun, .Pe, .Qof, .Vav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Kaf, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Shin, .Tav, .Yod, .Vav],
    [.Bet, .He, .Vav, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Resh, .Bet, .Resh, .Bet, .Nun, .Vav, .He, .Yod],
    [.Shin, .Gimel, .Lamed, .Tav, .He],
    [.Vav, .Lamed, .Het, .Nun, .Tav, .He]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 84 ∧ verseTotal .Hebrew v0_139 = 4682 := ⟨rfl, rfl⟩

/-- Daniel 5:4 (Pym 45, 2352). -/
def v0_140 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Tav, .Yod, .Vav],
    [.Het, .Mem, .Resh, .Alef],
    [.Vav, .Shin, .Bet, .Het, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Dalet, .He, .Bet, .Alef],
    [.Vav, .Kaf, .Samekh, .Pe, .Alef],
    [.Nun, .Het, .Shin, .Alef],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Alef, .Ayin, .Alef],
    [.Vav, .Alef, .Bet, .Nun, .Alef]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 45 ∧ verseTotal .Hebrew v0_140 = 2352 := ⟨rfl, rfl⟩

/-- Daniel 5:5 (Pym 78, 4869). -/
def v0_141 : VerseOf .Hebrew := [
    [.Bet, .He],
    [.Shin, .Ayin, .Tav, .He],
    [.Nun, .Pe, .Qof, .Vav],
    [.Alef, .Tsadi, .Bet, .Ayin, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .Dalet],
    [.Alef, .Nun, .Shin],
    [.Vav, .Kaf, .Tav, .Bet, .NunFinal],
    [.Lamed, .Qof, .Bet, .Lamed],
    [.Nun, .Bet, .Resh, .Shin, .Tav, .Alef],
    [.Ayin, .Lamed],
    [.Gimel, .Yod, .Resh, .Alef],
    [.Dalet, .Yod],
    [.Kaf, .Tav, .Lamed],
    [.He, .Yod, .Kaf, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Mem, .Lamed, .Kaf, .Alef],
    [.Het, .Zayin, .He],
    [.Pe, .Samekh],
    [.Yod, .Dalet, .He],
    [.Dalet, .Yod],
    [.Kaf, .Tav, .Bet, .He]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 78 ∧ verseTotal .Hebrew v0_141 = 4869 := ⟨rfl, rfl⟩

/-- Daniel 5:6 (Pym 63, 3826). -/
def v0_142 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Zayin, .Yod, .Vav, .He, .Yod],
    [.Shin, .Nun, .Vav, .He, .Yod],
    [.Vav, .Resh, .Ayin, .Yod, .Nun, .He, .Yod],
    [.Yod, .Bet, .He, .Lamed, .Vav, .Nun, .He],
    [.Vav, .Qof, .Tet, .Resh, .Yod],
    [.Het, .Resh, .Tsadi, .He],
    [.Mem, .Shin, .Tav, .Resh, .Yod, .NunFinal],
    [.Vav, .Alef, .Resh, .Kaf, .Bet, .Tav, .He],
    [.Dalet, .Alef],
    [.Lamed, .Dalet, .Alef],
    [.Nun, .Qof, .Shin, .NunFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 63 ∧ verseTotal .Hebrew v0_142 = 3826 := ⟨rfl, rfl⟩

/-- Daniel 5:7 (Pym 130, 6989). -/
def v0_143 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Bet, .Het, .Yod, .Lamed],
    [.Lamed, .He, .Ayin, .Lamed, .He],
    [.Lamed, .Alef, .Shin, .Pe, .Yod, .Alef],
    [.Kaf, .Shin, .Dalet, .Yod, .Alef],
    [.Vav, .Gimel, .Zayin, .Resh, .Yod, .Alef],
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Het, .Kaf, .Yod, .Mem, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin],
    [.Dalet, .Yod],
    [.Yod, .Qof, .Resh, .He],
    [.Kaf, .Tav, .Bet, .He],
    [.Dalet, .Nun, .He],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Yod, .Het, .Vav, .Nun, .Nun, .Yod],
    [.Alef, .Resh, .Gimel, .Vav, .Nun, .Alef],
    [.Yod, .Lamed, .Bet, .Shin],
    [.Vav, .He, .Mem, .Vav, .Nun, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .He, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .He],
    [.Vav, .Tav, .Lamed, .Tav, .Yod],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Yod, .Shin, .Lamed, .Tet]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 130 ∧ verseTotal .Hebrew v0_143 = 6989 := ⟨rfl, rfl⟩

/-- Daniel 5:8 (Pym 53, 2258). -/
def v0_144 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Lamed, .Lamed, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Het, .Kaf, .Yod, .Mem, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .He, .Lamed, .Yod, .NunFinal],
    [.Kaf, .Tav, .Bet, .Alef],
    [.Lamed, .Mem, .Qof, .Resh, .Alef],
    [.Vav, .Pe, .Shin, .Resh, .Alef],
    [.Lamed, .He, .Vav, .Dalet, .Ayin, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 53 ∧ verseTotal .Hebrew v0_144 = 2258 := ⟨rfl, rfl⟩

/-- Daniel 5:9 (Pym 54, 3728). -/
def v0_145 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Bet, .Lamed, .Shin, .Alef, .Tsadi, .Resh],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Mem, .Tav, .Bet, .He, .Lamed],
    [.Vav, .Zayin, .Yod, .Vav, .He, .Yod],
    [.Shin, .Nun, .Yod, .NunFinal],
    [.Ayin, .Lamed, .Vav, .He, .Yod],
    [.Vav, .Resh, .Bet, .Resh, .Bet, .Nun, .Vav, .He, .Yod],
    [.Mem, .Shin, .Tav, .Bet, .Shin, .Yod, .NunFinal]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 54 ∧ verseTotal .Hebrew v0_145 = 3728 := ⟨rfl, rfl⟩

/-- Daniel 5:10 (Pym 91, 6351). -/
def v0_146 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Kaf, .Tav, .Alef],
    [.Lamed, .Qof, .Bet, .Lamed],
    [.Mem, .Lamed, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Resh, .Bet, .Resh, .Bet, .Nun, .Vav, .He, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Mem, .Shin, .Tav, .Yod, .Alef],
    [.Ayin, .Lamed, .Lamed, .Tav],
    [.Ayin, .Nun, .Tav],
    [.Mem, .Lamed, .Kaf, .Tav, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Ayin, .Lamed, .Mem, .Yod, .NunFinal],
    [.Het, .Yod, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Bet, .He, .Lamed, .Vav, .KafFinal],
    [.Resh, .Ayin, .Yod, .Vav, .Nun, .KafFinal],
    [.Vav, .Zayin, .Yod, .Vav, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Tav, .Nun, .Vav]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 91 ∧ verseTotal .Hebrew v0_146 = 6351 := ⟨rfl, rfl⟩

/-- Daniel 5:11 (Pym 130, 7375). -/
def v0_147 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Tav, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal],
    [.Dalet, .Yod],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .NunFinal],
    [.Qof, .Dalet, .Yod, .Shin, .Yod, .NunFinal],
    [.Bet, .He],
    [.Vav, .Bet, .Yod, .Vav, .Mem, .Yod],
    [.Alef, .Bet, .Vav, .KafFinal],
    [.Nun, .He, .Yod, .Resh, .Vav],
    [.Vav, .Shin, .Kaf, .Lamed, .Tav, .Nun, .Vav],
    [.Vav, .Het, .Kaf, .Mem, .He],
    [.Kaf, .Het, .Kaf, .Mem, .Tav],
    [.Alef, .Lamed, .He, .Yod, .NunFinal],
    [.He, .Shin, .Tav, .Kaf, .Het, .Tav],
    [.Bet, .He],
    [.Vav, .Mem, .Lamed, .Kaf, .Alef],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Alef, .Bet, .Vav, .KafFinal],
    [.Resh, .Bet],
    [.Het, .Resh, .Tet, .Mem, .Yod, .NunFinal],
    [.Alef, .Shin, .Pe, .Yod, .NunFinal],
    [.Kaf, .Shin, .Dalet, .Alef, .Yod, .NunFinal],
    [.Gimel, .Zayin, .Resh, .Yod, .NunFinal],
    [.He, .Qof, .Yod, .Mem, .He],
    [.Alef, .Bet, .Vav, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 130 ∧ verseTotal .Hebrew v0_147 = 7375 := ⟨rfl, rfl⟩

/-- Daniel 5:12 (Pym 112, 8434). -/
def v0_148 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Resh, .Vav, .Het],
    [.Yod, .Tav, .Yod, .Resh, .He],
    [.Vav, .Mem, .Nun, .Dalet, .Ayin],
    [.Vav, .Shin, .Kaf, .Lamed, .Tav, .Nun, .Vav],
    [.Mem, .Pe, .Shin, .Resh],
    [.Het, .Lamed, .Mem, .Yod, .NunFinal],
    [.Vav, .Alef, .Het, .Vav, .Yod, .Tav],
    [.Alef, .Het, .Yod, .Dalet, .NunFinal],
    [.Vav, .Mem, .Shin, .Resh, .Alef],
    [.Qof, .Tet, .Resh, .Yod, .NunFinal],
    [.He, .Shin, .Tav, .Kaf, .Het, .Tav],
    [.Bet, .He],
    [.Bet, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .MemFinal],
    [.Shin, .Mem, .He],
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.Kaf, .Ayin, .NunFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Yod, .Tav, .Qof, .Resh, .Yod],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Yod, .He, .Het, .Vav, .He]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 112 ∧ verseTotal .Hebrew v0_148 = 8434 := ⟨rfl, rfl⟩

/-- Daniel 5:13 (Pym 86, 2956). -/
def v0_149 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.He, .Ayin, .Lamed],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Alef, .Nun, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Yod],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Lamed, .Vav, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Yod, .He, .Vav, .Dalet],
    [.Dalet, .Yod],
    [.He, .Yod, .Tav, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Alef, .Bet, .Yod],
    [.Mem, .NunFinal],
    [.Yod, .He, .Vav, .Dalet]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 86 ∧ verseTotal .Hebrew v0_149 = 2956 := ⟨rfl, rfl⟩

/-- Daniel 5:14 (Pym 52, 4240). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Dalet, .Yod],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .NunFinal],
    [.Bet, .KafFinal],
    [.Vav, .Nun, .He, .Yod, .Resh, .Vav],
    [.Vav, .Shin, .Kaf, .Lamed, .Tav, .Nun, .Vav],
    [.Vav, .Het, .Kaf, .Mem, .He],
    [.Yod, .Tav, .Yod, .Resh, .He],
    [.He, .Shin, .Tav, .Kaf, .Het, .Tav],
    [.Bet, .KafFinal]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 52 ∧ verseTotal .Hebrew v0_150 = 4240 := ⟨rfl, rfl⟩

/-- Daniel 5:15 (Pym 71, 4191). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Ayin, .NunFinal],
    [.He, .Ayin, .Lamed, .Vav],
    [.Qof, .Dalet, .Mem, .Yod],
    [.Het, .Kaf, .Yod, .Mem, .Yod, .Alef],
    [.Alef, .Shin, .Pe, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Kaf, .Tav, .Bet, .He],
    [.Dalet, .Nun, .He],
    [.Yod, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Lamed, .He, .Vav, .Dalet, .Ayin, .Tav, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .He, .Lamed, .Yod, .NunFinal],
    [.Pe, .Shin, .Resh],
    [.Mem, .Lamed, .Tav, .Alef],
    [.Lamed, .He, .Het, .Vav, .Yod, .He]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 71 ∧ verseTotal .Hebrew v0_151 = 4191 := ⟨rfl, rfl⟩

/-- Daniel 5:16 (Pym 116, 9958). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .He],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Dalet, .Yod],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Pe, .Shin, .Resh, .Yod, .NunFinal],
    [.Lamed, .Mem, .Pe, .Shin, .Resh],
    [.Vav, .Qof, .Tet, .Resh, .Yod, .NunFinal],
    [.Lamed, .Mem, .Shin, .Resh, .Alef],
    [.Kaf, .Ayin, .NunFinal],
    [.He, .NunFinal],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Kaf, .Tav, .Bet, .Alef],
    [.Lamed, .Mem, .Qof, .Resh, .Alef],
    [.Vav, .Pe, .Shin, .Resh, .He],
    [.Lamed, .He, .Vav, .Dalet, .Ayin, .Tav, .Nun, .Yod],
    [.Alef, .Resh, .Gimel, .Vav, .Nun, .Alef],
    [.Tav, .Lamed, .Bet, .Shin],
    [.Vav, .He, .Mem, .Vav, .Nun, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .He, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal],
    [.Vav, .Tav, .Lamed, .Tav, .Alef],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Tav, .Shin, .Lamed, .Tet]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 116 ∧ verseTotal .Hebrew v0_152 = 9958 := ⟨rfl, rfl⟩

/-- Daniel 5:17 (Pym 79, 4439). -/
def v0_153 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Nun, .He],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Mem, .Tav, .Nun, .Tav, .KafFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .He, .Vav, .Yod, .NunFinal],
    [.Vav, .Nun, .Bet, .Zayin, .Bet, .Yod, .Tav, .KafFinal],
    [.Lamed, .Alef, .Het, .Resh, .NunFinal],
    [.He, .Bet],
    [.Bet, .Resh, .MemFinal],
    [.Kaf, .Tav, .Bet, .Alef],
    [.Alef, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Pe, .Shin, .Resh, .Alef],
    [.Alef, .He, .Vav, .Dalet, .Ayin, .Nun, .He]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 79 ∧ verseTotal .Hebrew v0_153 = 4439 := ⟨rfl, rfl⟩

/-- Daniel 5:18 (Pym 53, 2836). -/
def v0_154 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Tav, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Alef, .Lamed, .He, .Alef],
    [.Ayin, .Lamed, .Yod, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Vav, .Resh, .Bet, .Vav, .Tav, .Alef],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Vav, .He, .Dalet, .Resh, .He],
    [.Yod, .He, .Bet],
    [.Lamed, .Nun, .Bet, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Alef, .Bet, .Vav, .KafFinal]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 53 ∧ verseTotal .Hebrew v0_154 = 2836 := ⟨rfl, rfl⟩

/-- Daniel 5:19 (Pym 116, 3457). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Resh, .Bet, .Vav, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Yod, .He, .Bet],
    [.Lamed, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Mem, .Yod, .Alef],
    [.Alef, .Mem, .Yod, .Alef],
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .Alef],
    [.He, .Vav, .Vav],
    [.Zayin, .Alef, .Ayin, .Yod, .NunFinal],
    [.Vav, .Dalet, .Het, .Lamed, .Yod, .NunFinal],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .Mem, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.He, .Vav, .He],
    [.Tsadi, .Bet, .Alef],
    [.He, .Vav, .Alef],
    [.Qof, .Tet, .Lamed],
    [.Vav, .Dalet, .Yod],
    [.He, .Vav, .He],
    [.Tsadi, .Bet, .Alef],
    [.He, .Vav, .He],
    [.Mem, .Het, .Alef],
    [.Vav, .Dalet, .Yod],
    [.He, .Vav, .He],
    [.Tsadi, .Bet, .Alef],
    [.He, .Vav, .He],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Dalet, .Yod],
    [.He, .Vav, .He],
    [.Tsadi, .Bet, .Alef],
    [.He, .Vav, .He],
    [.Mem, .Shin, .Pe, .Yod, .Lamed]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 116 ∧ verseTotal .Hebrew v0_155 = 3457 := ⟨rfl, rfl⟩

/-- Daniel 5:20 (Pym 53, 3421). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Dalet, .Yod],
    [.Resh, .MemFinal],
    [.Lamed, .Bet, .Bet, .He],
    [.Vav, .Resh, .Vav, .Het, .He],
    [.Tav, .Qof, .Pe, .Tav],
    [.Lamed, .He, .Zayin, .Dalet, .He],
    [.He, .Nun, .Het, .Tav],
    [.Mem, .NunFinal],
    [.Kaf, .Resh, .Samekh, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Vav, .Yod, .Qof, .Resh, .He],
    [.He, .Ayin, .Dalet, .Yod, .Vav],
    [.Mem, .Nun, .He]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 53 ∧ verseTotal .Hebrew v0_156 = 3421 := ⟨rfl, rfl⟩

/-- Daniel 5:21 (Pym 126, 6559). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Alef],
    [.Tet, .Resh, .Yod, .Dalet],
    [.Vav, .Lamed, .Bet, .Bet, .He],
    [.Ayin, .MemFinal],
    [.Het, .Yod, .Vav, .Tav, .Alef],
    [.Shin, .Vav, .Yod],
    [.Vav, .Ayin, .MemFinal],
    [.Ayin, .Resh, .Dalet, .Yod, .Alef],
    [.Mem, .Dalet, .Vav, .Resh, .He],
    [.Ayin, .Shin, .Bet, .Alef],
    [.Kaf, .Tav, .Vav, .Resh, .Yod, .NunFinal],
    [.Yod, .Tet, .Ayin, .Mem, .Vav, .Nun, .He],
    [.Vav, .Mem, .Tet, .Lamed],
    [.Shin, .Mem, .Yod, .Alef],
    [.Gimel, .Shin, .Mem, .He],
    [.Yod, .Tsadi, .Tet, .Bet, .Ayin],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Yod, .Tet],
    [.Alef, .Lamed, .He, .Alef],
    [.Ayin, .Lamed, .Yod, .Alef],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Nun, .Shin, .Alef],
    [.Vav, .Lamed, .Mem, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .Tsadi, .Bet, .He],
    [.Yod, .He, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 126 ∧ verseTotal .Hebrew v0_157 = 6559 := ⟨rfl, rfl⟩

/-- Daniel 5:22 (Pym 41, 2981). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Tav, .He],
    [.Bet, .Resh, .He],
    [.Bet, .Lamed, .Shin, .Alef, .Tsadi, .Resh],
    [.Lamed, .Alef],
    [.He, .Shin, .Pe, .Lamed, .Tav],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Dalet, .Nun, .He],
    [.Yod, .Dalet, .Ayin, .Tav]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 41 ∧ verseTotal .Hebrew v0_158 = 2981 := ⟨rfl, rfl⟩

/-- Daniel 5:23 (Pym 169, 11120). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Resh, .Alef],
    [.Shin, .Mem, .Yod, .Alef],
    [.He, .Tav, .Resh, .Vav, .Mem, .Mem, .Tav],
    [.Vav, .Lamed, .Mem, .Alef, .Nun, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Tav, .He],
    [.He, .Yod, .Tav, .Yod, .Vav],
    [.Qof, .Dalet, .Mem, .Yod, .KafFinal],
    [.Vav, .Alef, .Nun, .Tav, .He],
    [.Vav, .Resh, .Bet, .Resh, .Bet, .Nun, .Yod, .KafFinal],
    [.Shin, .Gimel, .Lamed, .Tav, .KafFinal],
    [.Vav, .Lamed, .Het, .Nun, .Tav, .KafFinal],
    [.Het, .Mem, .Resh, .Alef],
    [.Shin, .Tav, .Yod, .NunFinal],
    [.Bet, .He, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .He, .Yod],
    [.Kaf, .Samekh, .Pe, .Alef],
    [.Vav, .Dalet, .He, .Bet, .Alef],
    [.Nun, .Het, .Shin, .Alef],
    [.Pe, .Resh, .Zayin, .Lamed, .Alef],
    [.Alef, .Ayin, .Alef],
    [.Vav, .Alef, .Bet, .Nun, .Alef],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Het, .Zayin, .Yod, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Yod, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Yod, .NunFinal],
    [.Shin, .Bet, .Het, .Tav],
    [.Vav, .Lamed, .Alef, .Lamed, .He, .Alef],
    [.Dalet, .Yod],
    [.Nun, .Shin, .Mem, .Tav, .KafFinal],
    [.Bet, .Yod, .Dalet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Resh, .Het, .Tav, .KafFinal],
    [.Lamed, .He],
    [.Lamed, .Alef],
    [.He, .Dalet, .Resh, .Tav]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 169 ∧ verseTotal .Hebrew v0_159 = 11120 := ⟨rfl, rfl⟩

/-- Daniel 5:24 (Pym 37, 1878). -/
def v0_160 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .Mem, .Vav, .He, .Yod],
    [.Shin, .Lamed, .Yod, .Het],
    [.Pe, .Samekh, .Alef],
    [.Dalet, .Yod],
    [.Yod, .Dalet, .Alef],
    [.Vav, .Kaf, .Tav, .Bet, .Alef],
    [.Dalet, .Nun, .He],
    [.Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 37 ∧ verseTotal .Hebrew v0_160 = 1878 := ⟨rfl, rfl⟩

/-- Daniel 5:25 (Pym 29, 2170). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Nun, .He],
    [.Kaf, .Tav, .Bet, .Alef],
    [.Dalet, .Yod],
    [.Resh, .Shin, .Yod, .MemFinal],
    [.Mem, .Nun, .Alef],
    [.Mem, .Nun, .Alef],
    [.Tav, .Qof, .Lamed],
    [.Vav, .Pe, .Resh, .Samekh, .Yod, .NunFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 29 ∧ verseTotal .Hebrew v0_161 = 2170 := ⟨rfl, rfl⟩

/-- Daniel 5:26 (Pym 32, 2235). -/
def v0_162 : VerseOf .Hebrew := [
    [.Dalet, .Nun, .He],
    [.Pe, .Shin, .Resh],
    [.Mem, .Lamed, .Tav, .Alef],
    [.Mem, .Nun, .Alef],
    [.Mem, .Nun, .He],
    [.Alef, .Lamed, .He, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal],
    [.Vav, .He, .Shin, .Lamed, .Mem, .He]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 32 ∧ verseTotal .Hebrew v0_162 = 2235 := ⟨rfl, rfl⟩

/-- Daniel 5:27 (Pym 27, 3003). -/
def v0_163 : VerseOf .Hebrew := [
    [.Tav, .Qof, .Lamed],
    [.Tav, .Qof, .Yod, .Lamed, .Tav, .He],
    [.Bet, .Mem, .Alef, .Zayin, .Nun, .Yod, .Alef],
    [.Vav, .He, .Shin, .Tav, .Kaf, .Het, .Tav],
    [.Het, .Samekh, .Yod, .Resh]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 27 ∧ verseTotal .Hebrew v0_163 = 3003 := ⟨rfl, rfl⟩

/-- Daniel 5:28 (Pym 28, 2469). -/
def v0_164 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Samekh],
    [.Pe, .Resh, .Yod, .Samekh, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal],
    [.Vav, .Yod, .He, .Yod, .Bet, .Tav],
    [.Lamed, .Mem, .Dalet, .Yod],
    [.Vav, .Pe, .Resh, .Samekh]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 28 ∧ verseTotal .Hebrew v0_164 = 2469 := ⟨rfl, rfl⟩

/-- Daniel 5:29 (Pym 85, 4332). -/
def v0_165 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Shin, .Alef, .Tsadi, .Resh],
    [.Vav, .He, .Lamed, .Bet, .Yod, .Shin, .Vav],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Alef, .Resh, .Gimel, .Vav, .Nun, .Alef],
    [.Vav, .He, .Mem, .Vav, .Nun, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .He, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .He],
    [.Vav, .He, .Kaf, .Resh, .Zayin, .Vav],
    [.Ayin, .Lamed, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.Lamed, .He, .Vav, .Alef],
    [.Shin, .Lamed, .Yod, .Tet],
    [.Tav, .Lamed, .Tav, .Alef],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 85 ∧ verseTotal .Hebrew v0_165 = 4332 := ⟨rfl, rfl⟩

/-- Daniel 5:30 (Pym 27, 1288). -/
def v0_166 : VerseOf .Hebrew := [
    [.Bet, .He],
    [.Bet, .Lamed, .Yod, .Lamed, .Yod, .Alef],
    [.Qof, .Tet, .Yod, .Lamed],
    [.Bet, .Lamed, .Alef, .Shin, .Tsadi, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Kaf, .Shin, .Dalet, .Yod, .Alef]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 27 ∧ verseTotal .Hebrew v0_166 = 1288 := ⟨rfl, rfl⟩

/-- Daniel 6:1 (Pym 36, 3668). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Dalet, .Yod, .Alef],
    [.Qof, .Bet, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Kaf, .Bet, .Resh],
    [.Shin, .Nun, .Yod, .NunFinal],
    [.Shin, .Tav, .Yod, .NunFinal],
    [.Vav, .Tav, .Resh, .Tav, .Yod, .NunFinal]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 36 ∧ verseTotal .Hebrew v0_167 = 3668 := ⟨rfl, rfl⟩

/-- Daniel 6:2 (Pym 58, 4022). -/
def v0_168 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Resh],
    [.Qof, .Dalet, .MemFinal],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Vav, .He, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Lamed, .Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .Alef],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 58 ∧ verseTotal .Hebrew v0_168 = 4022 := ⟨rfl, rfl⟩

/-- Daniel 6:3 (Pym 78, 3166). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Alef],
    [.Mem, .Nun, .He, .Vav, .NunFinal],
    [.Samekh, .Resh, .Kaf, .Yod, .NunFinal],
    [.Tav, .Lamed, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Het, .Dalet],
    [.Mem, .Nun, .He, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .Alef],
    [.Alef, .Lamed, .Yod, .NunFinal],
    [.Yod, .He, .Bet, .Yod, .NunFinal],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Tet, .Ayin, .Mem, .Alef],
    [.Vav, .Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Alef],
    [.Lamed, .He, .Vav, .Alef],
    [.Nun, .Zayin, .Qof]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 78 ∧ verseTotal .Hebrew v0_169 = 3166 := ⟨rfl, rfl⟩

/-- Daniel 6:4 (Pym 80, 5018). -/
def v0_170 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Tav, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Samekh, .Resh, .Kaf, .Yod, .Alef],
    [.Vav, .Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .Alef],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Resh, .Vav, .Het],
    [.Yod, .Tav, .Yod, .Resh, .Alef],
    [.Bet, .He],
    [.Vav, .Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .He, .Qof, .Mem, .Vav, .Tav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 80 ∧ verseTotal .Hebrew v0_170 = 5018 := ⟨rfl, rfl⟩

/-- Daniel 6:5 (Pym 115, 6562). -/
def v0_171 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Samekh, .Resh, .Kaf, .Yod, .Alef],
    [.Vav, .Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .Alef],
    [.He, .Vav, .Vav],
    [.Bet, .Ayin, .Yod, .NunFinal],
    [.Ayin, .Lamed, .He],
    [.Lamed, .He, .Shin, .Kaf, .Het, .He],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Mem, .Tsadi, .Dalet],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Lamed, .He],
    [.Vav, .Shin, .Het, .Yod, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Yod, .NunFinal],
    [.Lamed, .He, .Shin, .Kaf, .Het, .He],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Mem, .He, .Yod, .Mem, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Lamed, .Vav],
    [.Vav, .Shin, .Het, .Yod, .Tav, .He],
    [.Lamed, .Alef],
    [.He, .Shin, .Tav, .Kaf, .Het, .Tav],
    [.Ayin, .Lamed, .Vav, .He, .Yod]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 115 ∧ verseTotal .Hebrew v0_171 = 6562 := ⟨rfl, rfl⟩

/-- Daniel 6:6 (Pym 61, 2437). -/
def v0_172 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Nun, .He, .Shin, .Kaf, .Het],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Nun, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Lamed, .Alef],
    [.Lamed, .He, .NunFinal],
    [.He, .Shin, .Kaf, .Het, .Nun, .He],
    [.Ayin, .Lamed, .Vav, .He, .Yod],
    [.Bet, .Dalet, .Tav],
    [.Alef, .Lamed, .He, .He]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 61 ∧ verseTotal .Hebrew v0_172 = 2437 := ⟨rfl, rfl⟩

/-- Daniel 6:7 (Pym 61, 3083). -/
def v0_173 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Samekh, .Resh, .Kaf, .Yod, .Alef],
    [.Vav, .Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .Alef],
    [.Alef, .Lamed, .NunFinal],
    [.He, .Resh, .Gimel, .Shin, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Ayin, .Lamed, .Mem, .Yod, .NunFinal],
    [.Het, .Yod, .Yod]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 61 ∧ verseTotal .Hebrew v0_173 = 3083 := ⟨rfl, rfl⟩

/-- Daniel 6:8 (Pym 126, 7594). -/
def v0_174 : VerseOf .Hebrew := [
    [.Alef, .Tav, .Yod, .Ayin, .Tet, .Vav],
    [.Kaf, .Lamed],
    [.Samekh, .Resh, .Kaf, .Yod],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Samekh, .Gimel, .Nun, .Yod, .Alef],
    [.Vav, .Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .Alef],
    [.He, .Dalet, .Bet, .Resh, .Yod, .Alef],
    [.Vav, .Pe, .Het, .Vav, .Tav, .Alef],
    [.Lamed, .Qof, .Yod, .Mem, .He],
    [.Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Lamed, .Tav, .Qof, .Pe, .He],
    [.Alef, .Samekh, .Resh],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Dalet, .Yod],
    [.Yod, .Bet, .Ayin, .He],
    [.Bet, .Ayin, .Vav],
    [.Mem, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Vav, .Alef, .Nun, .Shin],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .Mem, .Yod, .NunFinal],
    [.Tav, .Lamed, .Tav, .Yod, .NunFinal],
    [.Lamed, .He, .NunFinal],
    [.Mem, .Nun, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Yod, .Tav, .Resh, .Mem, .Alef],
    [.Lamed, .Gimel, .Bet],
    [.Alef, .Resh, .Yod, .Vav, .Tav, .Alef]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 126 ∧ verseTotal .Hebrew v0_174 = 7594 := ⟨rfl, rfl⟩

/-- Daniel 6:9 (Pym 52, 4201). -/
def v0_175 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Tav, .Qof, .Yod, .MemFinal],
    [.Alef, .Samekh, .Resh, .Alef],
    [.Vav, .Tav, .Resh, .Shin, .MemFinal],
    [.Kaf, .Tav, .Bet, .Alef],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .He, .Shin, .Nun, .Yod, .He],
    [.Kaf, .Dalet, .Tav],
    [.Mem, .Dalet, .Yod],
    [.Vav, .Pe, .Resh, .Samekh],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Dalet, .Alef]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 52 ∧ verseTotal .Hebrew v0_175 = 4201 := ⟨rfl, rfl⟩

/-- Daniel 6:10 (Pym 29, 2083). -/
def v0_176 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Resh, .Shin, .MemFinal],
    [.Kaf, .Tav, .Bet, .Alef],
    [.Vav, .Alef, .Samekh, .Resh, .Alef]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 29 ∧ verseTotal .Hebrew v0_176 = 2083 := ⟨rfl, rfl⟩

/-- Daniel 6:11 (Pym 124, 6608). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Kaf, .Dalet, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Dalet, .Yod],
    [.Resh, .Shin, .Yod, .MemFinal],
    [.Kaf, .Tav, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Yod, .Tav, .He],
    [.Vav, .Kaf, .Vav, .Yod, .NunFinal],
    [.Pe, .Tav, .Yod, .Het, .NunFinal],
    [.Lamed, .He],
    [.Bet, .Ayin, .Lamed, .Yod, .Tav, .He],
    [.Nun, .Gimel, .Dalet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Zayin, .Mem, .Nun, .Yod, .NunFinal],
    [.Tav, .Lamed, .Tav, .He],
    [.Bet, .Yod, .Vav, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Bet, .Resh, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Vav, .He, .Yod],
    [.Vav, .Mem, .Tsadi, .Lamed, .Alef],
    [.Vav, .Mem, .Vav, .Dalet, .Alef],
    [.Qof, .Dalet, .MemFinal],
    [.Alef, .Lamed, .He, .He],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.He, .Vav, .Alef],
    [.Ayin, .Bet, .Dalet],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .Mem, .Tav],
    [.Dalet, .Nun, .He]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 124 ∧ verseTotal .Hebrew v0_177 = 6608 := ⟨rfl, rfl⟩

/-- Daniel 6:12 (Pym 45, 2128). -/
def v0_178 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.He, .Resh, .Gimel, .Shin, .Vav],
    [.Vav, .He, .Shin, .Kaf, .Het, .Vav],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Ayin, .Alef],
    [.Vav, .Mem, .Tav, .Het, .Nun, .NunFinal],
    [.Qof, .Dalet, .MemFinal],
    [.Alef, .Lamed, .He, .He]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 45 ∧ verseTotal .Hebrew v0_178 = 2128 := ⟨rfl, rfl⟩

/-- Daniel 6:13 (Pym 141, 8732). -/
def v0_179 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Qof, .Resh, .Yod, .Bet, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Lamed],
    [.Alef, .Samekh, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.He, .Lamed, .Alef],
    [.Alef, .Samekh, .Resh],
    [.Resh, .Shin, .Mem, .Tav],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin],
    [.Dalet, .Yod],
    [.Yod, .Bet, .Ayin, .He],
    [.Mem, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Vav, .Alef, .Nun, .Shin],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .Mem, .Yod, .NunFinal],
    [.Tav, .Lamed, .Tav, .Yod, .NunFinal],
    [.Lamed, .He, .NunFinal],
    [.Mem, .Nun, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Yod, .Tav, .Resh, .Mem, .Alef],
    [.Lamed, .Gimel, .Vav, .Bet],
    [.Alef, .Resh, .Yod, .Vav, .Tav, .Alef],
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Yod, .Tsadi, .Yod, .Bet, .Alef],
    [.Mem, .Lamed, .Tav, .Alef],
    [.Kaf, .Dalet, .Tav],
    [.Mem, .Dalet, .Yod],
    [.Vav, .Pe, .Resh, .Samekh],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Dalet, .Alef]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 141 ∧ verseTotal .Hebrew v0_179 = 8732 := ⟨rfl, rfl⟩

/-- Daniel 6:14 (Pym 97, 5135). -/
def v0_180 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Nun, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Yod],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Lamed, .Vav, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Yod, .He, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Tet, .Ayin, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Samekh, .Resh, .Alef],
    [.Dalet, .Yod],
    [.Resh, .Shin, .Mem, .Tav],
    [.Vav, .Zayin, .Mem, .Nun, .Yod, .NunFinal],
    [.Tav, .Lamed, .Tav, .He],
    [.Bet, .Yod, .Vav, .Mem, .Alef],
    [.Bet, .Ayin, .Alef],
    [.Bet, .Ayin, .Vav, .Tav, .He]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 97 ∧ verseTotal .Hebrew v0_180 = 5135 := ⟨rfl, rfl⟩

/-- Daniel 6:15 (Pym 76, 5535). -/
def v0_181 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Kaf, .Dalet, .Yod],
    [.Mem, .Lamed, .Tav, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Bet, .Alef, .Shin],
    [.Ayin, .Lamed, .Vav, .He, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Shin, .MemFinal],
    [.Bet, .Lamed],
    [.Lamed, .Shin, .Yod, .Zayin, .Bet, .Vav, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Shin, .Mem, .Shin, .Alef],
    [.He, .Vav, .Alef],
    [.Mem, .Shin, .Tav, .Dalet, .Resh],
    [.Lamed, .He, .Tsadi, .Lamed, .Vav, .Tav, .He]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 76 ∧ verseTotal .Hebrew v0_181 = 5535 := ⟨rfl, rfl⟩

/-- Daniel 6:16 (Pym 83, 3662). -/
def v0_182 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.He, .Resh, .Gimel, .Shin, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Ayin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .Tav],
    [.Lamed, .Mem, .Dalet, .Yod],
    [.Vav, .Pe, .Resh, .Samekh],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Samekh, .Resh],
    [.Vav, .Qof, .Yod, .MemFinal],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Yod, .He, .Qof, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Lamed, .He, .Shin, .Nun, .Yod, .He]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 83 ∧ verseTotal .Hebrew v0_182 = 3662 := ⟨rfl, rfl⟩

/-- Daniel 6:17 (Pym 88, 4176). -/
def v0_183 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Alef, .Mem, .Resh],
    [.Vav, .He, .Yod, .Tav, .Yod, .Vav],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Resh, .Mem, .Vav],
    [.Lamed, .Gimel, .Bet, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Resh, .Yod, .Vav, .Tav, .Alef],
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .KafFinal],
    [.Dalet, .Yod],
    [.Alef, .Nun, .Tav, .He],
    [.Pe, .Lamed, .Het],
    [.Lamed, .He],
    [.Bet, .Tav, .Dalet, .Yod, .Resh, .Alef],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Yod, .Zayin, .Bet, .Nun, .KafFinal]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 88 ∧ verseTotal .Hebrew v0_183 = 4176 := ⟨rfl, rfl⟩

/-- Daniel 6:18 (Pym 69, 5058). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .Yod, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.Het, .Dalet, .He],
    [.Vav, .Shin, .Mem, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .MemFinal],
    [.Gimel, .Bet, .Alef],
    [.Vav, .Het, .Tav, .Mem, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Bet, .Ayin, .Zayin, .Qof, .Tav, .He],
    [.Vav, .Bet, .Ayin, .Zayin, .Qof, .Tav],
    [.Resh, .Bet, .Resh, .Bet, .Nun, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Nun, .Alef],
    [.Tsadi, .Bet, .Vav],
    [.Bet, .Dalet, .Nun, .Yod, .Alef, .Lamed]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 69 ∧ verseTotal .Hebrew v0_184 = 5058 := ⟨rfl, rfl⟩

/-- Daniel 6:19 (Pym 53, 2878). -/
def v0_185 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Alef, .Zayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .He, .Yod, .Kaf, .Lamed, .He],
    [.Vav, .Bet, .Tav],
    [.Tet, .Vav, .Tav],
    [.Vav, .Dalet, .Het, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Nun, .Ayin, .Lamed],
    [.Qof, .Dalet, .Mem, .Vav, .He, .Yod],
    [.Vav, .Shin, .Nun, .Tav, .He],
    [.Nun, .Dalet, .Tav],
    [.Ayin, .Lamed, .Vav, .He, .Yod]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 53 ∧ verseTotal .Hebrew v0_185 = 2878 := ⟨rfl, rfl⟩

/-- Daniel 6:20 (Pym 48, 2399). -/
def v0_186 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Bet, .Shin, .Pe, .Resh, .Pe, .Resh, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Bet, .Nun, .Gimel, .He, .Alef],
    [.Vav, .Bet, .He, .Tav, .Bet, .He, .Lamed, .He],
    [.Lamed, .Gimel, .Bet, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Resh, .Yod, .Vav, .Tav, .Alef],
    [.Alef, .Zayin, .Lamed]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 48 ∧ verseTotal .Hebrew v0_186 = 2399 := ⟨rfl, rfl⟩

/-- Daniel 6:21 (Pym 100, 4674). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Mem, .Qof, .Resh, .Bet, .He],
    [.Lamed, .Gimel, .Bet, .Alef],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Qof, .Lamed],
    [.Ayin, .Tsadi, .Yod, .Bet],
    [.Zayin, .Ayin, .Qof],
    [.Ayin, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Lamed, .He, .Alef],
    [.Het, .Yod, .Alef],
    [.Alef, .Lamed, .He, .KafFinal],
    [.Dalet, .Yod],
    [.Alef, .Nun, .Tav, .He],
    [.Pe, .Lamed, .Het],
    [.Lamed, .He],
    [.Bet, .Tav, .Dalet, .Yod, .Resh, .Alef],
    [.He, .Yod, .Kaf, .Lamed],
    [.Lamed, .Shin, .Yod, .Zayin, .Bet, .Vav, .Tav, .KafFinal],
    [.Mem, .NunFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav, .Alef]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 100 ∧ verseTotal .Hebrew v0_187 = 4674 := ⟨rfl, rfl⟩

/-- Daniel 6:22 (Pym 31, 810). -/
def v0_188 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Mem, .Lamed, .Lamed],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Ayin, .Lamed, .Mem, .Yod, .NunFinal],
    [.Het, .Yod, .Yod]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 31 ∧ verseTotal .Hebrew v0_188 = 810 := ⟨rfl, rfl⟩

/-- Daniel 6:23 (Pym 80, 4107). -/
def v0_189 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod],
    [.Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Samekh, .Gimel, .Resh],
    [.Pe, .MemFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Het, .Bet, .Lamed, .Vav, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Qof, .Dalet, .Mem, .Vav, .He, .Yod],
    [.Zayin, .Kaf, .Vav],
    [.He, .Shin, .Tav, .Kaf, .Het, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .PeFinal],
    [.Qof, .Dalet, .Mem, .Yod, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Het, .Bet, .Vav, .Lamed, .He],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Dalet, .Tav]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 80 ∧ verseTotal .Hebrew v0_189 = 4107 := ⟨rfl, rfl⟩

/-- Daniel 6:24 (Pym 82, 2714). -/
def v0_190 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Tet, .Alef, .Bet],
    [.Ayin, .Lamed, .Vav, .He, .Yod],
    [.Vav, .Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Alef, .Mem, .Resh],
    [.Lamed, .He, .Nun, .Samekh, .Qof, .He],
    [.Mem, .NunFinal],
    [.Gimel, .Bet, .Alef],
    [.Vav, .He, .Samekh, .Qof],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.Gimel, .Bet, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Bet, .Lamed],
    [.Lamed, .Alef],
    [.He, .Shin, .Tav, .Kaf, .Het],
    [.Bet, .He],
    [.Dalet, .Yod],
    [.He, .Yod, .Mem, .NunFinal],
    [.Bet, .Alef, .Lamed, .He, .He]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 82 ∧ verseTotal .Hebrew v0_190 = 2714 := ⟨rfl, rfl⟩

/-- Daniel 6:25 (Pym 118, 5603). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .He, .Yod, .Tav, .Yod, .Vav],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Dalet, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Qof, .Resh, .Tsadi, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Lamed, .Gimel, .Bet],
    [.Alef, .Resh, .Yod, .Vav, .Tav, .Alef],
    [.Resh, .Mem, .Vav],
    [.Alef, .Nun, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod, .He, .Vav, .NunFinal],
    [.Vav, .Nun, .Shin, .Yod, .He, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tet, .Vav],
    [.Lamed, .Alef, .Resh, .Ayin, .Yod, .Tav],
    [.Gimel, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Tet, .Vav],
    [.Bet, .He, .Vav, .NunFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Resh, .Mem, .Yod, .He, .Vav, .NunFinal],
    [.He, .Dalet, .Qof, .Vav]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 118 ∧ verseTotal .Hebrew v0_191 = 5603 := ⟨rfl, rfl⟩

/-- Daniel 6:26 (Pym 59, 3153). -/
def v0_192 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Kaf, .Tav, .Bet],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Mem, .Yod, .Alef],
    [.Alef, .Mem, .Yod, .Alef],
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .Alef, .Resh, .Yod, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .Ayin, .Alef],
    [.Shin, .Lamed, .Mem, .Kaf, .Vav, .NunFinal],
    [.Yod, .Shin, .Gimel, .Alef]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 59 ∧ verseTotal .Hebrew v0_192 = 3153 := ⟨rfl, rfl⟩

/-- Daniel 6:27 (Pym 108, 4876). -/
def v0_193 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .Mem, .Yod],
    [.Shin, .Yod, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Dalet, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Lamed, .Tet, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Yod],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Zayin, .Alef, .Ayin, .Yod, .NunFinal],
    [.Vav, .Dalet, .Het, .Lamed, .Yod, .NunFinal],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .MemFinal],
    [.Alef, .Lamed, .He, .He],
    [.Dalet, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He, .Alef],
    [.Het, .Yod, .Alef],
    [.Vav, .Qof, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Mem, .Yod, .NunFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Het, .Bet, .Lamed],
    [.Vav, .Shin, .Lamed, .Tet, .Nun, .He],
    [.Ayin, .Dalet],
    [.Samekh, .Vav, .Pe, .Alef]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 108 ∧ verseTotal .Hebrew v0_193 = 4876 := ⟨rfl, rfl⟩

/-- Daniel 6:28 (Pym 57, 3402). -/
def v0_194 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Yod, .Zayin, .Bet],
    [.Vav, .Mem, .Tsadi, .Lamed],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav, .Yod, .NunFinal],
    [.Vav, .Tav, .Mem, .He, .Yod, .NunFinal],
    [.Bet, .Shin, .Mem, .Yod, .Alef],
    [.Vav, .Bet, .Alef, .Resh, .Ayin, .Alef],
    [.Dalet, .Yod],
    [.Shin, .Yod, .Zayin, .Yod, .Bet],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.Yod, .Dalet],
    [.Alef, .Resh, .Yod, .Vav, .Tav, .Alef]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 57 ∧ verseTotal .Hebrew v0_194 = 3402 := ⟨rfl, rfl⟩

/-- Daniel 6:29 (Pym 40, 2692). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Dalet, .Nun, .He],
    [.He, .Tsadi, .Lamed, .Het],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Vav, .Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Pe, .Resh, .Samekh, .Yod, .Alef]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 40 ∧ verseTotal .Hebrew v0_195 = 2692 := ⟨rfl, rfl⟩

/-- Daniel 7:1 (Pym 69, 4189). -/
def v0_196 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Het, .Dalet, .He],
    [.Lamed, .Bet, .Lamed, .Alef, .Shin, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Het, .Lamed, .MemFinal],
    [.Het, .Zayin, .He],
    [.Vav, .Het, .Zayin, .Vav, .Yod],
    [.Resh, .Alef, .Shin, .He],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .He],
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Het, .Lamed, .Mem, .Alef],
    [.Kaf, .Tav, .Bet],
    [.Resh, .Alef, .Shin],
    [.Mem, .Lamed, .Yod, .NunFinal],
    [.Alef, .Mem, .Resh]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 69 ∧ verseTotal .Hebrew v0_196 = 4189 := ⟨rfl, rfl⟩

/-- Daniel 7:2 (Pym 59, 2588). -/
def v0_197 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .He],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Bet, .Het, .Zayin, .Vav, .Yod],
    [.Ayin, .MemFinal],
    [.Lamed, .Yod, .Lamed, .Yod, .Alef],
    [.Vav, .Alef, .Resh, .Vav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Vav, .Het, .Yod],
    [.Shin, .Mem, .Yod, .Alef],
    [.Mem, .Gimel, .Yod, .Het, .NunFinal],
    [.Lamed, .Yod, .Mem, .Alef],
    [.Resh, .Bet, .Alef]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 59 ∧ verseTotal .Hebrew v0_197 = 2588 := ⟨rfl, rfl⟩

/-- Daniel 7:3 (Pym 33, 1698). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Het, .Yod, .Vav, .NunFinal],
    [.Resh, .Bet, .Resh, .Bet, .NunFinal],
    [.Samekh, .Lamed, .Qof, .NunFinal],
    [.Mem, .NunFinal],
    [.Yod, .Mem, .Alef],
    [.Shin, .Nun, .Yod, .NunFinal],
    [.Dalet, .Alef],
    [.Mem, .NunFinal],
    [.Dalet, .Alef]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 33 ∧ verseTotal .Hebrew v0_198 = 1698 := ⟨rfl, rfl⟩

/-- Daniel 7:4 (Pym 85, 5076). -/
def v0_199 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Mem, .Yod, .Tav, .Alef],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Vav, .Gimel, .Pe, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Nun, .Shin, .Resh],
    [.Lamed, .He],
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Mem, .Resh, .Yod, .Tet, .Vav],
    [.Gimel, .Pe, .Yod, .He],
    [.Vav, .Nun, .Tet, .Yod, .Lamed, .Tav],
    [.Mem, .NunFinal],
    [.Alef, .Resh, .Ayin, .Alef],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .NunFinal],
    [.Kaf, .Alef, .Nun, .Shin],
    [.He, .Qof, .Yod, .Mem, .Tav],
    [.Vav, .Lamed, .Bet, .Bet],
    [.Alef, .Nun, .Shin],
    [.Yod, .He, .Yod, .Bet],
    [.Lamed, .He]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 85 ∧ verseTotal .Hebrew v0_199 = 5076 := ⟨rfl, rfl⟩

/-- Daniel 7:5 (Pym 80, 5238). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Vav],
    [.Het, .Yod, .Vav, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Tav, .Nun, .Yod, .Nun, .He],
    [.Dalet, .Mem, .Yod, .He],
    [.Lamed, .Dalet, .Bet],
    [.Vav, .Lamed, .Shin, .Tet, .Resh],
    [.Het, .Dalet],
    [.He, .Qof, .Mem, .Tav],
    [.Vav, .Tav, .Lamed, .Tav],
    [.Ayin, .Lamed, .Ayin, .Yod, .NunFinal],
    [.Bet, .Pe, .Mem, .He],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod, .He],
    [.Vav, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Qof, .Vav, .Mem, .Yod],
    [.Alef, .Kaf, .Lamed, .Yod],
    [.Bet, .Shin, .Resh],
    [.Shin, .Gimel, .Yod, .Alef]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 80 ∧ verseTotal .Hebrew v0_200 = 5238 := ⟨rfl, rfl⟩

/-- Daniel 7:6 (Pym 76, 4349). -/
def v0_201 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Tav, .Resh],
    [.Dalet, .Nun, .He],
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Vav, .Alef, .Resh, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .Nun, .Mem, .Resh],
    [.Vav, .Lamed, .He],
    [.Gimel, .Pe, .Yod, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Dalet, .Yod],
    [.Ayin, .Vav, .PeFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Yod, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Resh, .Alef, .Shin, .Yod, .NunFinal],
    [.Lamed, .Het, .Yod, .Vav, .Tav, .Alef],
    [.Vav, .Shin, .Lamed, .Tet, .NunFinal],
    [.Yod, .He, .Yod, .Bet],
    [.Lamed, .He]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 76 ∧ verseTotal .Hebrew v0_201 = 4349 := ⟨rfl, rfl⟩

/-- Daniel 7:7 (Pym 139, 8284). -/
def v0_202 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Tav, .Resh],
    [.Dalet, .Nun, .He],
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Bet, .Het, .Zayin, .Vav, .Yod],
    [.Lamed, .Yod, .Lamed, .Yod, .Alef],
    [.Vav, .Alef, .Resh, .Vav],
    [.Het, .Yod, .Vav, .He],
    [.Resh, .Bet, .Yod, .Ayin, .Yod, .He],
    [.Dalet, .Het, .Yod, .Lamed, .He],
    [.Vav, .Alef, .Yod, .Mem, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .Qof, .Yod, .Pe, .Alef],
    [.Yod, .Tav, .Yod, .Resh, .Alef],
    [.Vav, .Shin, .Nun, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed],
    [.Lamed, .He],
    [.Resh, .Bet, .Resh, .Bet, .NunFinal],
    [.Alef, .Kaf, .Lamed, .He],
    [.Vav, .Mem, .Dalet, .Qof, .He],
    [.Vav, .Shin, .Alef, .Resh, .Alef],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .He],
    [.Resh, .Pe, .Samekh, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Shin, .Nun, .Yod, .He],
    [.Mem, .NunFinal],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Vav, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Qof, .Dalet, .Mem, .Yod, .He],
    [.Vav, .Qof, .Resh, .Nun, .Yod, .NunFinal],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .He]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 139 ∧ verseTotal .Hebrew v0_202 = 8284 := ⟨rfl, rfl⟩

/-- Daniel 7:8 (Pym 109, 7892). -/
def v0_203 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Tav, .Kaf, .Lamed],
    [.He, .Vav, .Yod, .Tav],
    [.Bet, .Qof, .Resh, .Nun, .Yod, .Alef],
    [.Vav, .Alef, .Lamed, .Vav],
    [.Qof, .Resh, .NunFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Zayin, .Ayin, .Yod, .Resh, .He],
    [.Samekh, .Lamed, .Qof, .Tav],
    [.Bet, .Yod, .Nun, .Yod, .He, .Vav, .NunFinal],
    [.Vav, .Tav, .Lamed, .Tav],
    [.Mem, .NunFinal],
    [.Qof, .Resh, .Nun, .Yod, .Alef],
    [.Qof, .Dalet, .Mem, .Yod, .Tav, .Alef],
    [.Alef, .Tav, .Ayin, .Qof, .Resh, .Vav],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .Mem, .Yod, .He],
    [.Vav, .Alef, .Lamed, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .NunFinal],
    [.Kaf, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Alef],
    [.Bet, .Qof, .Resh, .Nun, .Alef],
    [.Dalet, .Alef],
    [.Vav, .Pe, .MemFinal],
    [.Mem, .Mem, .Lamed, .Lamed],
    [.Resh, .Bet, .Resh, .Bet, .NunFinal]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 109 ∧ verseTotal .Hebrew v0_203 = 7892 := ⟨rfl, rfl⟩

/-- Daniel 7:9 (Pym 89, 6224). -/
def v0_204 : VerseOf .Hebrew := [
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Kaf, .Resh, .Samekh, .Vav, .NunFinal],
    [.Resh, .Mem, .Yod, .Vav],
    [.Vav, .Ayin, .Tav, .Yod, .Qof],
    [.Yod, .Vav, .Mem, .Yod, .NunFinal],
    [.Yod, .Tav, .Bet],
    [.Lamed, .Bet, .Vav, .Shin, .He],
    [.Kaf, .Tav, .Lamed, .Gimel],
    [.Het, .Vav, .Resh],
    [.Vav, .Shin, .Ayin, .Resh],
    [.Resh, .Alef, .Shin, .He],
    [.Kaf, .Ayin, .Mem, .Resh],
    [.Nun, .Qof, .Alef],
    [.Kaf, .Resh, .Samekh, .Yod, .He],
    [.Shin, .Bet, .Yod, .Bet, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Nun, .Vav, .Resh],
    [.Gimel, .Lamed, .Gimel, .Lamed, .Vav, .He, .Yod],
    [.Nun, .Vav, .Resh],
    [.Dalet, .Lamed, .Qof]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 89 ∧ verseTotal .Hebrew v0_204 = 6224 := ⟨rfl, rfl⟩

/-- Daniel 7:10 (Pym 76, 4292). -/
def v0_205 : VerseOf .Hebrew := [
    [.Nun, .He, .Resh],
    [.Dalet, .Yod],
    [.Nun, .Vav, .Resh],
    [.Nun, .Gimel, .Dalet],
    [.Vav, .Nun, .Pe, .Qof],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .Mem, .Vav, .He, .Yod],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Shin, .Vav, .Nun, .He],
    [.Vav, .Resh, .Bet, .Vav],
    [.Resh, .Bet, .Vav, .NunFinal],
    [.Qof, .Dalet, .Mem, .Vav, .He, .Yod],
    [.Yod, .Qof, .Vav, .Mem, .Vav, .NunFinal],
    [.Dalet, .Yod, .Nun, .Alef],
    [.Yod, .Tav, .Bet],
    [.Vav, .Samekh, .Pe, .Resh, .Yod, .NunFinal],
    [.Pe, .Tav, .Yod, .Het, .Vav]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 76 ∧ verseTotal .Hebrew v0_205 = 4292 := ⟨rfl, rfl⟩

/-- Daniel 7:11 (Pym 81, 5277). -/
def v0_206 : VerseOf .Hebrew := [
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .NunFinal],
    [.Qof, .Lamed],
    [.Mem, .Lamed, .Yod, .Alef],
    [.Resh, .Bet, .Resh, .Bet, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Qof, .Resh, .Nun, .Alef],
    [.Mem, .Mem, .Lamed, .Lamed, .He],
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Qof, .Tet, .Yod, .Lamed, .Tav],
    [.Het, .Yod, .Vav, .Tav, .Alef],
    [.Vav, .He, .Vav, .Bet, .Dalet],
    [.Gimel, .Shin, .Mem, .He],
    [.Vav, .Yod, .He, .Yod, .Bet, .Tav],
    [.Lamed, .Yod, .Qof, .Dalet, .Tav],
    [.Alef, .Shin, .Alef]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 81 ∧ verseTotal .Hebrew v0_206 = 5277 := ⟨rfl, rfl⟩

/-- Daniel 7:12 (Pym 49, 2608). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh],
    [.Het, .Yod, .Vav, .Tav, .Alef],
    [.He, .Ayin, .Dalet, .Yod, .Vav],
    [.Shin, .Lamed, .Tet, .Nun, .He, .Vav, .NunFinal],
    [.Vav, .Alef, .Resh, .Kaf, .He],
    [.Bet, .Het, .Yod, .Yod, .NunFinal],
    [.Yod, .He, .Yod, .Bet, .Tav],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Zayin, .Mem, .NunFinal],
    [.Vav, .Ayin, .Dalet, .NunFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 49 ∧ verseTotal .Hebrew v0_207 = 2608 := ⟨rfl, rfl⟩

/-- Daniel 7:13 (Pym 72, 3684). -/
def v0_208 : VerseOf .Hebrew := [
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Bet, .Het, .Zayin, .Vav, .Yod],
    [.Lamed, .Yod, .Lamed, .Yod, .Alef],
    [.Vav, .Alef, .Resh, .Vav],
    [.Ayin, .MemFinal],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Shin, .Mem, .Yod, .Alef],
    [.Kaf, .Bet, .Resh],
    [.Alef, .Nun, .Shin],
    [.Alef, .Tav, .He],
    [.He, .Vav, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Tav, .Yod, .Qof],
    [.Yod, .Vav, .Mem, .Yod, .Alef],
    [.Mem, .Tet, .He],
    [.Vav, .Qof, .Dalet, .Mem, .Vav, .He, .Yod],
    [.He, .Qof, .Resh, .Bet, .Vav, .He, .Yod]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 72 ∧ verseTotal .Hebrew v0_208 = 3684 := ⟨rfl, rfl⟩

/-- Daniel 7:14 (Pym 82, 4209). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .He],
    [.Yod, .He, .Yod, .Bet],
    [.Shin, .Lamed, .Tet, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Mem, .Mem, .Yod, .Alef],
    [.Alef, .Mem, .Yod, .Alef],
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .Alef],
    [.Lamed, .He],
    [.Yod, .Pe, .Lamed, .Het, .Vav, .NunFinal],
    [.Shin, .Lamed, .Tet, .Nun, .He],
    [.Shin, .Lamed, .Tet, .NunFinal],
    [.Ayin, .Lamed, .MemFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Dalet, .He],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Het, .Bet, .Lamed]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 82 ∧ verseTotal .Hebrew v0_209 = 4209 := ⟨rfl, rfl⟩

/-- Daniel 7:15 (Pym 42, 2232). -/
def v0_210 : VerseOf .Hebrew := [
    [.Alef, .Tav, .Kaf, .Resh, .Yod, .Tav],
    [.Resh, .Vav, .Het, .Yod],
    [.Alef, .Nun, .He],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Gimel, .Vav, .Alef],
    [.Nun, .Dalet, .Nun, .He],
    [.Vav, .Het, .Zayin, .Vav, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.Yod, .Bet, .He, .Lamed, .Nun, .Nun, .Yod]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 42 ∧ verseTotal .Hebrew v0_210 = 2232 := ⟨rfl, rfl⟩

/-- Daniel 7:16 (Pym 57, 2712). -/
def v0_211 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Het, .Dalet],
    [.Mem, .NunFinal],
    [.Qof, .Alef, .Mem, .Yod, .Alef],
    [.Vav, .Yod, .Tsadi, .Yod, .Bet, .Alef],
    [.Alef, .Bet, .Ayin, .Alef],
    [.Mem, .Nun, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Dalet, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Vav, .Pe, .Shin, .Resh],
    [.Mem, .Lamed, .Yod, .Alef],
    [.Yod, .He, .Vav, .Dalet, .Ayin, .Nun, .Nun, .Yod]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 57 ∧ verseTotal .Hebrew v0_211 = 2712 := ⟨rfl, rfl⟩

/-- Daniel 7:17 (Pym 47, 2721). -/
def v0_212 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .NunFinal],
    [.Het, .Yod, .Vav, .Tav, .Alef],
    [.Resh, .Bet, .Resh, .Bet, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Nun, .Yod, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Yod, .Qof, .Vav, .Mem, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.Alef, .Resh, .Ayin, .Alef]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 47 ∧ verseTotal .Hebrew v0_212 = 2721 := ⟨rfl, rfl⟩

/-- Daniel 7:18 (Pym 55, 2624). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Lamed, .Vav, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Qof, .Dalet, .Yod, .Shin, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav, .Nun, .Yod, .NunFinal],
    [.Vav, .Yod, .Het, .Samekh, .Nun, .Vav, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Ayin, .Dalet],
    [.Ayin, .Lamed, .Mem, .Alef],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Lamed, .MemFinal],
    [.Ayin, .Lamed, .Mem, .Yod, .Alef]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 55 ∧ verseTotal .Hebrew v0_213 = 2624 := ⟨rfl, rfl⟩

/-- Daniel 7:19 (Pym 97, 6277). -/
def v0_214 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Tsadi, .Bet, .Yod, .Tav],
    [.Lamed, .Yod, .Tsadi, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Het, .Yod, .Vav, .Tav, .Alef],
    [.Resh, .Bet, .Yod, .Ayin, .Yod, .Tav, .Alef],
    [.Dalet, .Yod],
    [.He, .Vav, .Tav],
    [.Shin, .Nun, .Yod, .He],
    [.Mem, .NunFinal],
    [.Kaf, .Lamed, .He, .Vav, .NunFinal],
    [.Dalet, .Het, .Yod, .Lamed, .He],
    [.Yod, .Tav, .Yod, .Resh, .He],
    [.Shin, .Nun, .Yod, .He],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Zayin, .Lamed],
    [.Vav, .Tet, .Pe, .Resh, .Yod, .He],
    [.Dalet, .Yod],
    [.Nun, .Het, .Shin],
    [.Alef, .Kaf, .Lamed, .He],
    [.Mem, .Dalet, .Qof, .He],
    [.Vav, .Shin, .Alef, .Resh, .Alef],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .He],
    [.Resh, .Pe, .Samekh, .He]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 97 ∧ verseTotal .Hebrew v0_214 = 6277 := ⟨rfl, rfl⟩

/-- Daniel 7:20 (Pym 86, 5960). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Yod, .Alef],
    [.Ayin, .Shin, .Resh],
    [.Dalet, .Yod],
    [.Bet, .Resh, .Alef, .Shin, .He],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Dalet, .Yod],
    [.Samekh, .Lamed, .Qof, .Tav],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .Mem, .Yod, .He],
    [.Tav, .Lamed, .Tav],
    [.Vav, .Qof, .Resh, .Nun, .Alef],
    [.Dalet, .Kaf, .NunFinal],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Vav, .Pe, .MemFinal],
    [.Mem, .Mem, .Lamed, .Lamed],
    [.Resh, .Bet, .Resh, .Bet, .NunFinal],
    [.Vav, .Het, .Zayin, .Vav, .He],
    [.Resh, .Bet],
    [.Mem, .NunFinal],
    [.Het, .Bet, .Resh, .Tav, .He]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 86 ∧ verseTotal .Hebrew v0_215 = 5960 := ⟨rfl, rfl⟩

/-- Daniel 7:21 (Pym 39, 2001). -/
def v0_216 : VerseOf .Hebrew := [
    [.Het, .Zayin, .He],
    [.He, .Vav, .Yod, .Tav],
    [.Vav, .Qof, .Resh, .Nun, .Alef],
    [.Dalet, .Kaf, .NunFinal],
    [.Ayin, .Bet, .Dalet, .He],
    [.Qof, .Resh, .Bet],
    [.Ayin, .MemFinal],
    [.Qof, .Dalet, .Yod, .Shin, .Yod, .NunFinal],
    [.Vav, .Yod, .Kaf, .Lamed, .He],
    [.Lamed, .He, .Vav, .NunFinal]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 39 ∧ verseTotal .Hebrew v0_216 = 2001 := ⟨rfl, rfl⟩

/-- Daniel 7:22 (Pym 63, 3173). -/
def v0_217 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Dalet, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Tav, .Yod, .Qof],
    [.Yod, .Vav, .Mem, .Yod, .Alef],
    [.Vav, .Dalet, .Yod, .Nun, .Alef],
    [.Yod, .He, .Bet],
    [.Lamed, .Qof, .Dalet, .Yod, .Shin, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav, .Nun, .Yod, .NunFinal],
    [.Vav, .Zayin, .Mem, .Nun, .Alef],
    [.Mem, .Tet, .He],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.He, .Het, .Samekh, .Nun, .Vav],
    [.Qof, .Dalet, .Yod, .Shin, .Yod, .NunFinal]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 63 ∧ verseTotal .Hebrew v0_217 = 3173 := ⟨rfl, rfl⟩

/-- Daniel 7:23 (Pym 76, 6021). -/
def v0_218 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Het, .Yod, .Vav, .Tav, .Alef],
    [.Resh, .Bet, .Yod, .Ayin, .Yod, .Tav, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Resh, .Bet, .Yod, .Ayin, .Yod, .Alef],
    [.Tav, .He, .Vav, .Alef],
    [.Bet, .Alef, .Resh, .Ayin, .Alef],
    [.Dalet, .Yod],
    [.Tav, .Shin, .Nun, .Alef],
    [.Mem, .NunFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Alef],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Ayin, .Alef],
    [.Vav, .Tav, .Dalet, .Vav, .Shin, .Nun, .He],
    [.Vav, .Tav, .Dalet, .Qof, .Nun, .He]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 76 ∧ verseTotal .Hebrew v0_218 = 6021 := ⟨rfl, rfl⟩

/-- Daniel 7:24 (Pym 78, 5205). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Nun, .Yod, .Alef],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Yod, .Qof, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Het, .Resh, .NunFinal],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .Vav, .NunFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Nun, .Alef],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .Mem, .Yod, .Alef],
    [.Vav, .Tav, .Lamed, .Tav, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Yod, .He, .Shin, .Pe, .Lamed]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 78 ∧ verseTotal .Hebrew v0_219 = 5205 := ⟨rfl, rfl⟩

/-- Daniel 7:25 (Pym 83, 3596). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Yod, .NunFinal],
    [.Lamed, .Tsadi, .Dalet],
    [.Ayin, .Lamed, .Yod, .Alef],
    [.Yod, .Mem, .Lamed, .Lamed],
    [.Vav, .Lamed, .Qof, .Dalet, .Yod, .Shin, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav, .Nun, .Yod, .NunFinal],
    [.Yod, .Bet, .Lamed, .Alef],
    [.Vav, .Yod, .Samekh, .Bet, .Resh],
    [.Lamed, .He, .Shin, .Nun, .Yod, .He],
    [.Zayin, .Mem, .Nun, .Yod, .NunFinal],
    [.Vav, .Dalet, .Tav],
    [.Vav, .Yod, .Tav, .Yod, .He, .Bet, .Vav, .NunFinal],
    [.Bet, .Yod, .Dalet, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Dalet, .Nun, .Yod, .NunFinal],
    [.Vav, .Pe, .Lamed, .Gimel],
    [.Ayin, .Dalet, .NunFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 83 ∧ verseTotal .Hebrew v0_220 = 3596 := ⟨rfl, rfl⟩

/-- Daniel 7:26 (Pym 39, 1691). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Yod, .Nun, .Alef],
    [.Yod, .Tav, .Bet],
    [.Vav, .Shin, .Lamed, .Tet, .Nun, .He],
    [.Yod, .He, .Ayin, .Dalet, .Vav, .NunFinal],
    [.Lamed, .He, .Shin, .Mem, .Dalet, .He],
    [.Vav, .Lamed, .He, .Vav, .Bet, .Dalet, .He],
    [.Ayin, .Dalet],
    [.Samekh, .Vav, .Pe, .Alef]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 39 ∧ verseTotal .Hebrew v0_221 = 1691 := ⟨rfl, rfl⟩

/-- Daniel 7:27 (Pym 95, 7154). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Vav, .Shin, .Lamed, .Tet, .Nun, .Alef],
    [.Vav, .Resh, .Bet, .Vav, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Tav, .Het, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .Yod, .Alef],
    [.Yod, .He, .Yod, .Bet, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.Qof, .Dalet, .Yod, .Shin, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav, .Nun, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Ayin, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Lamed, .Tet, .Nun, .Yod, .Alef],
    [.Lamed, .He],
    [.Yod, .Pe, .Lamed, .Het, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Tav, .Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 95 ∧ verseTotal .Hebrew v0_222 = 7154 := ⟨rfl, rfl⟩

/-- Daniel 7:28 (Pym 66, 3844). -/
def v0_223 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Kaf, .He],
    [.Samekh, .Vav, .Pe, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Tav, .Alef],
    [.Alef, .Nun, .He],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Shin, .Gimel, .Yod, .Alef],
    [.Resh, .Ayin, .Yod, .Vav, .Nun, .Yod],
    [.Yod, .Bet, .He, .Lamed, .Nun, .Nun, .Yod],
    [.Vav, .Zayin, .Yod, .Vav, .Yod],
    [.Yod, .Shin, .Tav, .Nun, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Mem, .Lamed, .Tav, .Alef],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Nun, .Tet, .Resh, .Tav]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 66 ∧ verseTotal .Hebrew v0_223 = 3844 := ⟨rfl, rfl⟩

/-- Daniel 8:1 (Pym 60, 4122). -/
def v0_224 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Bet, .Lamed, .Alef, .Shin, .Tsadi, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Tav, .Het, .Lamed, .He]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 60 ∧ verseTotal .Hebrew v0_224 = 4122 := ⟨rfl, rfl⟩

/-- Daniel 8:2 (Pym 76, 3618). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Bet, .Het, .Zayin, .Vav, .NunFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Lamed, .MemFinal],
    [.He, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Bet, .Het, .Zayin, .Vav, .NunFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Vav, .Bet, .Lamed],
    [.Alef, .Vav, .Lamed, .Yod]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 76 ∧ verseTotal .Hebrew v0_225 = 3618 := ⟨rfl, rfl⟩

/-- Daniel 8:3 (Pym 85, 4059). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Bet, .Lamed],
    [.Vav, .Lamed, .Vav],
    [.Qof, .Resh, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Resh, .Nun, .Yod, .MemFinal],
    [.Gimel, .Bet, .He, .Vav, .Tav],
    [.Vav, .He, .Alef, .Het, .Tav],
    [.Gimel, .Bet, .He, .He],
    [.Mem, .NunFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Vav, .He, .Gimel, .Bet, .He, .He],
    [.Ayin, .Lamed, .He],
    [.Bet, .Alef, .Het, .Resh, .Nun, .He]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 85 ∧ verseTotal .Hebrew v0_226 = 4059 := ⟨rfl, rfl⟩

/-- Daniel 8:4 (Pym 75, 3446). -/
def v0_227 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Mem, .Nun, .Gimel, .Het],
    [.Yod, .Mem, .He],
    [.Vav, .Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Nun, .Gimel, .Bet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Yod, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .Resh, .Tsadi, .Nun, .Vav],
    [.Vav, .He, .Gimel, .Dalet, .Yod, .Lamed]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 75 ∧ verseTotal .Hebrew v0_227 = 3446 := ⟨rfl, rfl⟩

/-- Daniel 8:5 (Pym 79, 4037). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Tsadi, .Pe, .Yod, .Resh],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Bet, .Alef],
    [.Mem, .NunFinal],
    [.He, .Mem, .Ayin, .Resh, .Bet],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Nun, .Vav, .Gimel, .Ayin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Tsadi, .Pe, .Yod, .Resh],
    [.Qof, .Resh, .NunFinal],
    [.Het, .Zayin, .Vav, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 79 ∧ verseTotal .Hebrew v0_228 = 4037 := ⟨rfl, rfl⟩

/-- Daniel 8:6 (Pym 53, 2927). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.He, .Alef, .Yod, .Lamed],
    [.Bet, .Ayin, .Lamed],
    [.He, .Qof, .Resh, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Bet, .Lamed],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Het, .Mem, .Tav],
    [.Kaf, .Het, .Vav]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 53 ∧ verseTotal .Hebrew v0_229 = 2927 := ⟨rfl, rfl⟩

/-- Daniel 8:7 (Pym 111, 6160). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod, .Vav],
    [.Mem, .Gimel, .Yod, .Ayin],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Alef, .Yod, .Lamed],
    [.Vav, .Yod, .Tav, .Mem, .Resh, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Qof, .Resh, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Het],
    [.Bet, .Alef, .Yod, .Lamed],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .He, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Resh, .Mem, .Samekh, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Mem, .Tsadi, .Yod, .Lamed],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.Mem, .Yod, .Dalet, .Vav]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 111 ∧ verseTotal .Hebrew v0_230 = 6160 := ⟨rfl, rfl⟩

/-- Daniel 8:8 (Pym 75, 5282). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Pe, .Yod, .Resh],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Kaf, .Ayin, .Tsadi, .Mem, .Vav],
    [.Nun, .Shin, .Bet, .Resh, .He],
    [.He, .Qof, .Resh, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Tav, .Ayin, .Lamed, .Nun, .He],
    [.Het, .Zayin, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Vav, .Het, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 75 ∧ verseTotal .Hebrew v0_231 = 5282 := ⟨rfl, rfl⟩

/-- Daniel 8:9 (Pym 54, 3455). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Alef, .Het, .Tav],
    [.Mem, .He, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Qof, .Resh, .NunFinal],
    [.Alef, .Het, .Tav],
    [.Mem, .Tsadi, .Ayin, .Yod, .Resh, .He],
    [.Vav, .Tav, .Gimel, .Dalet, .Lamed],
    [.Yod, .Tav, .Resh],
    [.Alef, .Lamed],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Alef, .Lamed],
    [.He, .Mem, .Zayin, .Resh, .Het],
    [.Vav, .Alef, .Lamed],
    [.He, .Tsadi, .Bet, .Yod]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 54 ∧ verseTotal .Hebrew v0_232 = 3455 := ⟨rfl, rfl⟩

/-- Daniel 8:10 (Pym 45, 2950). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Dalet],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Alef, .Resh, .Tsadi, .He],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Mem, .NunFinal],
    [.He, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Resh, .Mem, .Samekh, .MemFinal]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 45 ∧ verseTotal .Hebrew v0_233 = 2950 := ⟨rfl, rfl⟩

/-- Daniel 8:11 (Pym 42, 2513). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Resh],
    [.He, .Tsadi, .Bet, .Alef],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Vav, .Mem, .Mem, .Nun, .Vav],
    [.He, .Resh, .Yod, .MemFinal],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .He, .Shin, .Lamed, .KafFinal],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.Mem, .Qof, .Dalet, .Shin, .Vav]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 42 ∧ verseTotal .Hebrew v0_234 = 2513 := ⟨rfl, rfl⟩

/-- Daniel 8:12 (Pym 43, 4438). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Bet, .Alef],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Bet, .Pe, .Shin, .Ayin],
    [.Vav, .Tav, .Shin, .Lamed, .KafFinal],
    [.Alef, .Mem, .Tav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Ayin, .Shin, .Tav, .He],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het, .He]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 43 ∧ verseTotal .Hebrew v0_235 = 4438 := ⟨rfl, rfl⟩

/-- Daniel 8:13 (Pym 78, 5817). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Mem, .Ayin, .He],
    [.Alef, .Het, .Dalet],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Dalet],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Lamed, .Pe, .Lamed, .Mem, .Vav, .Nun, .Yod],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.He, .Het, .Zayin, .Vav, .NunFinal],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .He, .Pe, .Shin, .Ayin],
    [.Shin, .Mem, .MemFinal],
    [.Tav, .Tav],
    [.Vav, .Qof, .Dalet, .Shin],
    [.Vav, .Tsadi, .Bet, .Alef],
    [.Mem, .Resh, .Mem, .Samekh]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 78 ∧ verseTotal .Hebrew v0_236 = 5817 := ⟨rfl, rfl⟩

/-- Daniel 8:14 (Pym 37, 2844). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Dalet],
    [.Ayin, .Resh, .Bet],
    [.Bet, .Qof, .Resh],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Nun, .Tsadi, .Dalet, .Qof],
    [.Qof, .Dalet, .Shin]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 37 ∧ verseTotal .Hebrew v0_237 = 2844 := ⟨rfl, rfl⟩

/-- Daniel 8:15 (Pym 54, 2506). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Resh, .Alef, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Het, .Zayin, .Vav, .NunFinal],
    [.Vav, .Alef, .Bet, .Qof, .Shin, .He],
    [.Bet, .Yod, .Nun, .He],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Gimel, .Bet, .Resh]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 54 ∧ verseTotal .Hebrew v0_238 = 2506 := ⟨rfl, rfl⟩

/-- Daniel 8:16 (Pym 48, 2308). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Bet, .Resh, .Yod, .Alef, .Lamed],
    [.He, .Bet, .NunFinal],
    [.Lamed, .He, .Lamed, .Zayin],
    [.Alef, .Tav],
    [.He, .Mem, .Resh, .Alef, .He]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 48 ∧ verseTotal .Hebrew v0_239 = 2308 := ⟨rfl, rfl⟩

/-- Daniel 8:17 (Pym 59, 2423). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tsadi, .Lamed],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Bet, .Bet, .Alef, .Vav],
    [.Nun, .Bet, .Ayin, .Tav, .Yod],
    [.Vav, .Alef, .Pe, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Bet, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Tav],
    [.Qof, .TsadiFinal],
    [.He, .Het, .Zayin, .Vav, .NunFinal]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 59 ∧ verseTotal .Hebrew v0_240 = 2423 := ⟨rfl, rfl⟩

/-- Daniel 8:18 (Pym 44, 2105). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Nun, .Resh, .Dalet, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Bet, .Yod],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 44 ∧ verseTotal .Hebrew v0_241 = 2105 := ⟨rfl, rfl⟩

/-- Daniel 8:19 (Pym 43, 2567). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Vav, .Dalet, .Yod, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Qof, .TsadiFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 43 ∧ verseTotal .Hebrew v0_242 = 2567 := ⟨rfl, rfl⟩

/-- Daniel 8:20 (Pym 31, 2165). -/
def v0_243 : VerseOf .Hebrew := [
    [.He, .Alef, .Yod, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.He, .Qof, .Resh, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Vav, .Pe, .Resh, .Samekh]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 31 ∧ verseTotal .Hebrew v0_243 = 2165 := ⟨rfl, rfl⟩

/-- Daniel 8:21 (Pym 52, 2924). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Pe, .Yod, .Resh],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .NunFinal],
    [.Vav, .He, .Qof, .Resh, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.He, .Vav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 52 ∧ verseTotal .Hebrew v0_244 = 2924 := ⟨rfl, rfl⟩

/-- Daniel 8:22 (Pym 50, 3724). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Shin, .Bet, .Resh, .Tav],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet, .Nun, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Lamed, .Kaf, .Yod, .Vav, .Tav],
    [.Mem, .Gimel, .Vav, .Yod],
    [.Yod, .Ayin, .Mem, .Dalet, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Kaf, .Het, .Vav]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 50 ∧ verseTotal .Hebrew v0_245 = 3724 := ⟨rfl, rfl⟩

/-- Daniel 8:23 (Pym 46, 3140). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .MemFinal],
    [.Kaf, .He, .Tav, .MemFinal],
    [.He, .Pe, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Zayin],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Bet, .Yod, .NunFinal],
    [.Het, .Yod, .Dalet, .Vav, .Tav]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 46 ∧ verseTotal .Hebrew v0_246 = 3140 := ⟨rfl, rfl⟩

/-- Daniel 8:24 (Pym 56, 3699). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tsadi, .MemFinal],
    [.Kaf, .Het, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Kaf, .Het, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Yod, .Shin, .Het, .Yod, .Tav],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het],
    [.Vav, .Ayin, .Shin, .He],
    [.Vav, .He, .Shin, .Het, .Yod, .Tav],
    [.Ayin, .Tsadi, .Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 56 ∧ verseTotal .Hebrew v0_247 = 3699 := ⟨rfl, rfl⟩

/-- Daniel 8:25 (Pym 71, 4307). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Kaf, .Lamed, .Vav],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het],
    [.Mem, .Resh, .Mem, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Bet, .Lamed, .Bet, .Bet, .Vav],
    [.Yod, .Gimel, .Dalet, .Yod, .Lamed],
    [.Vav, .Bet, .Shin, .Lamed, .Vav, .He],
    [.Yod, .Shin, .Het, .Yod, .Tav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Resh],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Vav, .Bet, .Alef, .Pe, .Samekh],
    [.Yod, .Dalet],
    [.Yod, .Shin, .Bet, .Resh]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 71 ∧ verseTotal .Hebrew v0_248 = 4307 := ⟨rfl, rfl⟩

/-- Daniel 8:26 (Pym 50, 3487). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Resh, .Alef, .He],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .He, .Bet, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Tav],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Tav, .He],
    [.Samekh, .Tav, .MemFinal],
    [.He, .Het, .Zayin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 50 ∧ verseTotal .Hebrew v0_249 = 3487 := ⟨rfl, rfl⟩

/-- Daniel 8:27 (Pym 69, 4096). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Nun, .He, .Yod, .Yod, .Tav, .Yod],
    [.Vav, .Nun, .Het, .Lamed, .Yod, .Tav, .Yod],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Qof, .Vav, .MemFinal],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Shin, .Tav, .Vav, .Mem, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Resh, .Alef, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Bet, .Yod, .NunFinal]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 69 ∧ verseTotal .Hebrew v0_250 = 4096 := ⟨rfl, rfl⟩

/-- Daniel 9:1 (Pym 48, 4521). -/
def v0_251 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Alef, .Het, .Tav],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.Mem, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 48 ∧ verseTotal .Hebrew v0_251 = 4521 := ⟨rfl, rfl⟩

/-- Daniel 9:2 (Pym 91, 6725). -/
def v0_252 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Alef, .Het, .Tav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .Yod, .Nun, .Tav, .Yod],
    [.Bet, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Mem, .Lamed, .Alef, .Vav, .Tav],
    [.Lamed, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 91 ∧ verseTotal .Hebrew v0_252 = 6725 := ⟨rfl, rfl⟩

/-- Daniel 9:3 (Pym 49, 3538). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Tav, .Pe, .Lamed, .He],
    [.Vav, .Tav, .Het, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Shin, .Qof],
    [.Vav, .Alef, .Pe, .Resh]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 49 ∧ verseTotal .Hebrew v0_253 = 3538 := ⟨rfl, rfl⟩

/-- Daniel 9:4 (Pym 79, 4229). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Pe, .Lamed, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Vav, .Alef, .Tav, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Alef, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef],
    [.Shin, .Mem, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .He, .Het, .Samekh, .Dalet],
    [.Lamed, .Alef, .He, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 79 ∧ verseTotal .Hebrew v0_254 = 4229 := ⟨rfl, rfl⟩

/-- Daniel 9:5 (Pym 42, 2538). -/
def v0_255 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Vav, .Ayin, .Vav, .Yod, .Nun, .Vav],
    [.Vav, .He, .Resh, .Shin, .Ayin, .Nun, .Vav],
    [.Vav, .Mem, .Resh, .Dalet, .Nun, .Vav],
    [.Vav, .Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Tsadi, .Vav, .Tav, .KafFinal],
    [.Vav, .Mem, .Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 42 ∧ verseTotal .Hebrew v0_255 = 2538 := ⟨rfl, rfl⟩

/-- Daniel 9:6 (Pym 64, 3554). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .Nun, .Vav],
    [.Shin, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 64 ∧ verseTotal .Hebrew v0_256 = 3554 := ⟨rfl, rfl⟩

/-- Daniel 9:7 (Pym 107, 6968). -/
def v0_257 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Lamed, .Nun, .Vav],
    [.Bet, .Shin, .Tav],
    [.He, .Pe, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Het, .Qof, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Het, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Bet, .Mem, .Ayin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Bet, .KafFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 107 ∧ verseTotal .Hebrew v0_257 = 6968 := ⟨rfl, rfl⟩

/-- Daniel 9:8 (Pym 46, 2911). -/
def v0_258 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Shin, .Tav],
    [.He, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .Shin, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 46 ∧ verseTotal .Hebrew v0_258 = 2911 := ⟨rfl, rfl⟩

/-- Daniel 9:9 (Pym 33, 1353). -/
def v0_259 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .Lamed, .Het, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Dalet, .Nun, .Vav],
    [.Bet, .Vav]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 33 ∧ verseTotal .Hebrew v0_259 = 1353 := ⟨rfl, rfl⟩

/-- Daniel 9:10 (Pym 60, 3726). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Tav, .Vav, .Resh, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 60 ∧ verseTotal .Hebrew v0_260 = 3726 := ⟨rfl, rfl⟩

/-- Daniel 9:11 (Pym 89, 7629). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Vav, .Samekh, .Vav, .Resh],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Bet, .Qof, .Lamed, .KafFinal],
    [.Vav, .Tav, .Tav, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .He, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Vav, .Bet, .He],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .Vav]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 89 ∧ verseTotal .Hebrew v0_261 = 7629 := ⟨rfl, rfl⟩

/-- Daniel 9:12 (Pym 93, 8240). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Pe, .Tet, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .Tet, .Vav, .Nun, .Vav],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Resh, .Ayin, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Shin, .Tav, .He],
    [.Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .Tav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 93 ∧ verseTotal .Hebrew v0_262 = 8240 := ⟨rfl, rfl⟩

/-- Daniel 9:13 (Pym 81, 5854). -/
def v0_263 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Alef, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Het, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Mem, .Ayin, .Vav, .Nun, .Nun, .Vav],
    [.Vav, .Lamed, .He, .Shin, .Kaf, .Yod, .Lamed],
    [.Bet, .Alef, .Mem, .Tav, .KafFinal]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 81 ∧ verseTotal .Hebrew v0_263 = 5854 := ⟨rfl, rfl⟩

/-- Daniel 9:14 (Pym 69, 3481). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Qof, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Bet, .Qof, .Lamed, .Vav]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 69 ∧ verseTotal .Hebrew v0_264 = 3481 := ⟨rfl, rfl⟩

/-- Daniel 9:15 (Pym 68, 4988). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Tav, .Ayin, .Shin],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Resh, .Shin, .Ayin, .Nun, .Vav]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 68 ∧ verseTotal .Hebrew v0_265 = 4988 := ⟨rfl, rfl⟩

/-- Daniel 9:16 (Pym 90, 6032). -/
def v0_266 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Kaf, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Tav, .KafFinal],
    [.Yod, .Shin, .Bet],
    [.Nun, .Alef],
    [.Alef, .Pe, .KafFinal],
    [.Vav, .Het, .Mem, .Tav, .KafFinal],
    [.Mem, .Ayin, .Yod, .Resh, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Het, .Tet, .Alef, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Ayin, .Vav, .Nun, .Vav, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Lamed, .Het, .Resh, .Pe, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 90 ∧ verseTotal .Hebrew v0_266 = 6032 := ⟨rfl, rfl⟩

/-- Daniel 9:17 (Pym 60, 4173). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Lamed, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod, .Vav],
    [.Vav, .He, .Alef, .Resh],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .KafFinal],
    [.He, .Shin, .Mem, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 60 ∧ verseTotal .Hebrew v0_267 = 4173 := ⟨rfl, rfl⟩

/-- Daniel 9:18 (Pym 105, 6169). -/
def v0_268 : VerseOf .Hebrew := [
    [.He, .Tet, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Pe, .Qof, .Het, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Shin, .Mem, .Mem, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Pe, .Yod, .Lamed, .Yod, .MemFinal],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Resh, .Het, .Mem, .Yod, .KafFinal],
    [.He, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 105 ∧ verseTotal .Hebrew v0_268 = 6169 := ⟨rfl, rfl⟩

/-- Daniel 9:19 (Pym 66, 3789). -/
def v0_269 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Samekh, .Lamed, .Het, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Het, .Resh],
    [.Lamed, .Mem, .Ayin, .Nun, .KafFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Yod],
    [.Shin, .Mem, .KafFinal],
    [.Nun, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .Resh, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 66 ∧ verseTotal .Hebrew v0_269 = 3789 := ⟨rfl, rfl⟩

/-- Daniel 9:20 (Pym 74, 4984). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Mem, .Tav, .Pe, .Lamed, .Lamed],
    [.Vav, .Mem, .Tav, .Vav, .Dalet, .He],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Vav, .Het, .Tet, .Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Pe, .Yod, .Lamed],
    [.Tav, .Het, .Nun, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 74 ∧ verseTotal .Hebrew v0_270 = 4984 := ⟨rfl, rfl⟩

/-- Daniel 9:21 (Pym 68, 4894). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Tav, .Pe, .Lamed, .He],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Gimel, .Bet, .Resh, .Yod, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Het, .Zayin, .Vav, .NunFinal],
    [.Bet, .Tav, .Het, .Lamed, .He],
    [.Mem, .Ayin, .PeFinal],
    [.Bet, .Yod, .Ayin, .PeFinal],
    [.Nun, .Gimel, .Ayin],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Ayin, .Tav],
    [.Mem, .Nun, .Het, .Tav],
    [.Ayin, .Resh, .Bet]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 68 ∧ verseTotal .Hebrew v0_271 = 4894 := ⟨rfl, rfl⟩

/-- Daniel 9:22 (Pym 41, 2230). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Ayin, .Tav, .He],
    [.Yod, .Tsadi, .Alef, .Tav, .Yod],
    [.Lamed, .He, .Shin, .Kaf, .Yod, .Lamed, .KafFinal],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 41 ∧ verseTotal .Hebrew v0_272 = 2230 := ⟨rfl, rfl⟩

/-- Daniel 9:23 (Pym 59, 3710). -/
def v0_273 : VerseOf .Hebrew := [
    [.Bet, .Tav, .Het, .Lamed, .Tav],
    [.Tav, .Het, .Nun, .Vav, .Nun, .Yod, .KafFinal],
    [.Yod, .Tsadi, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Alef, .Tav, .Yod],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Het, .Mem, .Vav, .Dalet, .Vav, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Bet, .NunFinal],
    [.Bet, .Mem, .Resh, .Alef, .He]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 59 ∧ verseTotal .Hebrew v0_273 = 3710 := ⟨rfl, rfl⟩

/-- Daniel 9:24 (Pym 96, 6572). -/
def v0_274 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Nun, .Het, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Lamed, .Kaf, .Lamed, .Alef],
    [.He, .Pe, .Shin, .Ayin],
    [.Vav, .Lamed, .Het, .Tav, .MemFinal],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Lamed, .He, .Bet, .Yod, .Alef],
    [.Tsadi, .Dalet, .Qof],
    [.Ayin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Tav, .MemFinal],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Vav, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Lamed, .Mem, .Shin, .Het],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 96 ∧ verseTotal .Hebrew v0_274 = 6572 := ⟨rfl, rfl⟩

/-- Daniel 9:25 (Pym 97, 8348). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Dalet, .Ayin],
    [.Vav, .Tav, .Shin, .Kaf, .Lamed],
    [.Mem, .NunFinal],
    [.Mem, .Tsadi, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Vav, .Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Shin, .Yod, .Het],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Shin, .Vav, .Bet],
    [.Vav, .Nun, .Bet, .Nun, .Tav, .He],
    [.Resh, .Het, .Vav, .Bet],
    [.Vav, .Het, .Resh, .Vav, .TsadiFinal],
    [.Vav, .Bet, .Tsadi, .Vav, .Qof],
    [.He, .Ayin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 97 ∧ verseTotal .Hebrew v0_275 = 8348 := ⟨rfl, rfl⟩

/-- Daniel 9:26 (Pym 86, 6938). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.He, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Mem, .Shin, .Yod, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Qof, .Dalet, .Shin],
    [.Yod, .Shin, .Het, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.He, .Bet, .Alef],
    [.Vav, .Qof, .Tsadi, .Vav],
    [.Bet, .Shin, .Tet, .PeFinal],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .TsadiFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Nun, .Het, .Resh, .Tsadi, .Tav],
    [.Shin, .Mem, .Mem, .Vav, .Tav]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 86 ∧ verseTotal .Hebrew v0_276 = 6938 := ⟨rfl, rfl⟩

/-- Daniel 9:27 (Pym 80, 5872). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Bet, .Yod, .Resh],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Resh, .Bet, .Yod, .MemFinal],
    [.Shin, .Bet, .Vav, .Ayin],
    [.Alef, .Het, .Dalet],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Shin, .Bet, .Vav, .Ayin],
    [.Yod, .Shin, .Bet, .Yod, .Tav],
    [.Zayin, .Bet, .Het],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Nun, .PeFinal],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .Lamed, .He],
    [.Vav, .Nun, .Het, .Resh, .Tsadi, .He],
    [.Tav, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .MemFinal]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 80 ∧ verseTotal .Hebrew v0_277 = 5872 := ⟨rfl, rfl⟩

/-- Daniel 10:1 (Pym 87, 6460). -/
def v0_278 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Lamed, .Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Gimel, .Lamed, .He],
    [.Lamed, .Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Bet, .Lamed, .Tet, .Shin, .Alef, .Tsadi, .Resh],
    [.Vav, .Alef, .Mem, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Vav, .Tsadi, .Bet, .Alef],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Vav, .Bet, .Yod, .Nun, .He],
    [.Lamed, .Vav],
    [.Bet, .Mem, .Resh, .Alef, .He]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 87 ∧ verseTotal .Hebrew v0_278 = 6460 := ⟨rfl, rfl⟩

/-- Daniel 10:2 (Pym 39, 2373). -/
def v0_279 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Mem, .Tav, .Alef, .Bet, .Lamed],
    [.Shin, .Lamed, .Shin, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 39 ∧ verseTotal .Hebrew v0_279 = 2373 := ⟨rfl, rfl⟩

/-- Daniel 10:3 (Pym 60, 4477). -/
def v0_280 : VerseOf .Hebrew := [
    [.Lamed, .Het, .MemFinal],
    [.Het, .Mem, .Dalet, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Vav, .Bet, .Shin, .Resh],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Yod],
    [.Vav, .Samekh, .Vav, .KafFinal],
    [.Lamed, .Alef],
    [.Samekh, .Kaf, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 60 ∧ verseTotal .Hebrew v0_280 = 4477 := ⟨rfl, rfl⟩

/-- Daniel 10:4 (Pym 55, 2950). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.He, .Nun, .He, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Qof, .Lamed]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 55 ∧ verseTotal .Hebrew v0_281 = 2950 := ⟨rfl, rfl⟩

/-- Daniel 10:5 (Pym 51, 3170). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Bet, .Vav, .Shin],
    [.Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav, .Nun, .Yod, .Vav],
    [.Het, .Gimel, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Tav, .MemFinal],
    [.Alef, .Vav, .Pe, .Zayin]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 51 ∧ verseTotal .Hebrew v0_282 = 3170 := ⟨rfl, rfl⟩

/-- Daniel 10:6 (Pym 82, 6071). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Vav, .Yod, .Tav, .Vav],
    [.Kaf, .Tav, .Resh, .Shin, .Yod, .Shin],
    [.Vav, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Bet, .Resh, .Qof],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Kaf, .Lamed, .Pe, .Yod, .Dalet, .Yod],
    [.Alef, .Shin],
    [.Vav, .Zayin, .Resh, .Ayin, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Resh, .Gimel, .Lamed, .Tav, .Yod, .Vav],
    [.Kaf, .Ayin, .Yod, .NunFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Qof, .Lamed, .Lamed],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Kaf, .Qof, .Vav, .Lamed],
    [.He, .Mem, .Vav, .NunFinal]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 82 ∧ verseTotal .Hebrew v0_283 = 6071 := ⟨rfl, rfl⟩

/-- Daniel 10:7 (Pym 84, 4287). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Resh, .Alef, .He],
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Resh, .Alef, .He],
    [.Alef, .Bet, .Lamed],
    [.Het, .Resh, .Dalet, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Nun, .Pe, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Het, .Vav],
    [.Bet, .He, .Het, .Bet, .Alef]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 84 ∧ verseTotal .Hebrew v0_284 = 4287 := ⟨rfl, rfl⟩

/-- Daniel 10:8 (Pym 74, 4946). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Nun, .Shin, .Alef, .Resh, .Tav, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Resh, .Alef, .He],
    [.He, .Gimel, .Dalet, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Bet, .Yod],
    [.Kaf, .Het],
    [.Vav, .He, .Vav, .Dalet, .Yod],
    [.Nun, .He, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Tsadi, .Resh, .Tav, .Yod],
    [.Kaf, .Het]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 74 ∧ verseTotal .Hebrew v0_285 = 4946 := ⟨rfl, rfl⟩

/-- Daniel 10:9 (Pym 57, 3859). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Vav, .Kaf, .Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Nun, .Resh, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Vav, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 57 ∧ verseTotal .Hebrew v0_286 = 3859 := ⟨rfl, rfl⟩

/-- Daniel 10:10 (Pym 33, 1684). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Yod, .Dalet],
    [.Nun, .Gimel, .Ayin, .He],
    [.Bet, .Yod],
    [.Vav, .Tav, .Nun, .Yod, .Ayin, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod],
    [.Vav, .Kaf, .Pe, .Vav, .Tav],
    [.Yod, .Dalet, .Yod]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 33 ∧ verseTotal .Hebrew v0_287 = 1684 := ⟨rfl, rfl⟩

/-- Daniel 10:11 (Pym 96, 5811). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Het, .Mem, .Dalet, .Vav, .Tav],
    [.He, .Bet, .NunFinal],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Bet, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Mem, .Resh, .Ayin, .Yod, .Dalet]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 96 ∧ verseTotal .Hebrew v0_288 = 5811 := ⟨rfl, rfl⟩

/-- Daniel 10:12 (Pym 90, 6302). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .He, .Bet, .Yod, .NunFinal],
    [.Vav, .Lamed, .He, .Tav, .Ayin, .Nun, .Vav, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Alef, .Tav, .Yod],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .KafFinal]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 90 ∧ verseTotal .Hebrew v0_289 = 6302 := ⟨rfl, rfl⟩

/-- Daniel 10:13 (Pym 85, 5993). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Pe, .Resh, .Samekh],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Alef, .Het, .Dalet],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef],
    [.Lamed, .Ayin, .Zayin, .Resh, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Nun, .Vav, .Tav, .Resh, .Tav, .Yod],
    [.Shin, .MemFinal],
    [.Alef, .Tsadi, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Pe, .Resh, .Samekh]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 85 ∧ verseTotal .Hebrew v0_290 = 5993 := ⟨rfl, rfl⟩

/-- Daniel 10:14 (Pym 49, 2950). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Tav, .Yod],
    [.Lamed, .He, .Bet, .Yod, .Nun, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .He],
    [.Lamed, .Ayin, .Mem, .KafFinal],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 49 ∧ verseTotal .Hebrew v0_291 = 2950 := ⟨rfl, rfl⟩

/-- Daniel 10:15 (Pym 37, 2490). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Nun, .Alef, .Lamed, .Mem, .Tav, .Yod]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 37 ∧ verseTotal .Hebrew v0_292 = 2490 := ⟨rfl, rfl⟩

/-- Daniel 10:16 (Pym 84, 4687). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Dalet, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Nun, .Gimel, .Ayin],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Yod],
    [.Vav, .Alef, .Pe, .Tav, .Het],
    [.Pe, .Yod],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .Mem, .Dalet],
    [.Lamed, .Nun, .Gimel, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Mem, .Resh, .Alef, .He],
    [.Nun, .He, .Pe, .Kaf, .Vav],
    [.Tsadi, .Yod, .Resh, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Tsadi, .Resh, .Tav, .Yod],
    [.Kaf, .Het]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 84 ∧ verseTotal .Hebrew v0_293 = 4687 := ⟨rfl, rfl⟩

/-- Daniel 10:17 (Pym 61, 2460). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .KafFinal],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Zayin, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Zayin, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Mem, .Ayin, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Bet, .Yod],
    [.Kaf, .Het],
    [.Vav, .Nun, .Shin, .Mem, .He],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh, .He],
    [.Bet, .Yod]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 61 ∧ verseTotal .Hebrew v0_294 = 2460 := ⟨rfl, rfl⟩

/-- Daniel 10:18 (Pym 25, 759). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Bet, .Yod],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .Nun, .Yod]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 25 ∧ verseTotal .Hebrew v0_295 = 759 := ⟨rfl, rfl⟩

/-- Daniel 10:19 (Pym 69, 4738). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Alef, .Yod, .Shin],
    [.Het, .Mem, .Dalet, .Vav, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Het, .Zayin, .Qof],
    [.Vav, .Het, .Zayin, .Qof],
    [.Vav, .Bet, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Mem, .Yod],
    [.He, .Tav, .Het, .Zayin, .Qof, .Tav, .Yod],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof, .Tav, .Nun, .Yod]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 69 ∧ verseTotal .Hebrew v0_296 = 4738 := ⟨rfl, rfl⟩

/-- Daniel 10:20 (Pym 60, 3957). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Yod, .Dalet, .Ayin, .Tav],
    [.Lamed, .Mem, .He],
    [.Bet, .Alef, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Shin, .Vav, .Bet],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Resh],
    [.Pe, .Resh, .Samekh],
    [.Vav, .Alef, .Nun, .Yod],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Resh],
    [.Yod, .Vav, .NunFinal],
    [.Bet, .Alef]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 60 ∧ verseTotal .Hebrew v0_297 = 3957 := ⟨rfl, rfl⟩

/-- Daniel 10:21 (Pym 56, 3541). -/
def v0_298 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Lamed],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Shin, .Vav, .MemFinal],
    [.Bet, .Kaf, .Tav, .Bet],
    [.Alef, .Mem, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Tav, .Het, .Zayin, .Qof],
    [.Ayin, .Mem, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Shin, .Resh, .Kaf, .MemFinal]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 56 ∧ verseTotal .Hebrew v0_298 = 3541 := ⟨rfl, rfl⟩

/-- Daniel 11:1 (Pym 39, 2351). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.Alef, .Het, .Tav],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.He, .Mem, .Dalet, .Yod],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Lamed, .Mem, .Het, .Zayin, .Yod, .Qof],
    [.Vav, .Lamed, .Mem, .Ayin, .Vav, .Zayin],
    [.Lamed, .Vav]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 39 ∧ verseTotal .Hebrew v0_299 = 2351 := ⟨rfl, rfl⟩

/-- Daniel 11:2 (Pym 88, 6468). -/
def v0_300 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Mem, .Tav],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal],
    [.He, .Nun, .He],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Lamed, .Shin, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Samekh],
    [.Vav, .He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Yod, .Ayin, .Shin, .Yod, .Resh],
    [.Ayin, .Shin, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Vav, .Kaf, .Het, .Zayin, .Qof, .Tav, .Vav],
    [.Bet, .Ayin, .Shin, .Resh, .Vav],
    [.Yod, .Ayin, .Yod, .Resh],
    [.He, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Yod, .Vav, .NunFinal]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 88 ∧ verseTotal .Hebrew v0_300 = 6468 := ⟨rfl, rfl⟩

/-- Daniel 11:3 (Pym 31, 2162). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Mem, .Mem, .Shin, .Lamed],
    [.Resh, .Bet],
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .Resh, .Tsadi, .Vav, .Nun, .Vav]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 31 ∧ verseTotal .Hebrew v0_301 = 2162 := ⟨rfl, rfl⟩

/-- Daniel 11:4 (Pym 85, 7457). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Ayin, .Mem, .Dalet, .Vav],
    [.Tav, .Shin, .Bet, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Vav, .Tav, .Het, .TsadiFinal],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Vav, .Het, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Mem, .Shin, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Mem, .Shin, .Lamed],
    [.Kaf, .Yod],
    [.Tav, .Nun, .Tav, .Shin],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Vav, .Lamed, .Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Alef, .Lamed, .He]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 85 ∧ verseTotal .Hebrew v0_302 = 7457 := ⟨rfl, rfl⟩

/-- Daniel 11:5 (Pym 44, 2944). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Mem, .NunFinal],
    [.Shin, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Mem, .Mem, .Shin, .Lamed],
    [.Resh, .Bet],
    [.Mem, .Mem, .Shin, .Lamed, .Tav, .Vav]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 44 ∧ verseTotal .Hebrew v0_303 = 2944 := ⟨rfl, rfl⟩

/-- Daniel 11:6 (Pym 108, 7290). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .TsadiFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Tav, .Het, .Bet, .Resh, .Vav],
    [.Vav, .Bet, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Tsadi, .Resh],
    [.Kaf, .Vav, .Het],
    [.He, .Zayin, .Resh, .Vav, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Tav, .Nun, .Tav, .NunFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Mem, .Bet, .Yod, .Alef, .Yod, .He],
    [.Vav, .He, .Yod, .Lamed, .Dalet, .He],
    [.Vav, .Mem, .Het, .Zayin, .Qof, .He],
    [.Bet, .Ayin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 108 ∧ verseTotal .Hebrew v0_304 = 7290 := ⟨rfl, rfl⟩

/-- Daniel 11:7 (Pym 56, 2523). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Mem, .Nun, .Tsadi, .Resh],
    [.Shin, .Resh, .Shin, .Yod, .He],
    [.Kaf, .Nun, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Het, .Yod, .Lamed],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Mem, .Ayin, .Vav, .Zayin],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Bet, .He, .MemFinal],
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 56 ∧ verseTotal .Hebrew v0_305 = 2523 := ⟨rfl, rfl⟩

/-- Daniel 11:8 (Pym 67, 2887). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Ayin, .MemFinal],
    [.Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.Het, .Mem, .Dalet, .Tav, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Bet, .Shin, .Bet, .Yod],
    [.Yod, .Bet, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Mem, .Lamed, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 67 ∧ verseTotal .Hebrew v0_306 = 2887 := ⟨rfl, rfl⟩

/-- Daniel 11:9 (Pym 26, 1447). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Vav]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 26 ∧ verseTotal .Hebrew v0_307 = 1447 := ⟨rfl, rfl⟩

/-- Daniel 11:10 (Pym 57, 3117). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav],
    [.Yod, .Tav, .Gimel, .Resh, .Vav],
    [.Vav, .Alef, .Samekh, .Pe, .Vav],
    [.He, .Mem, .Vav, .NunFinal],
    [.Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef],
    [.Bet, .Vav, .Alef],
    [.Vav, .Shin, .Tet, .PeFinal],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Tav, .Gimel, .Resh, .Vav],
    [.Ayin, .Dalet],
    [.Mem, .Ayin, .Zayin, .He]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 57 ∧ verseTotal .Hebrew v0_308 = 3117 := ⟨rfl, rfl⟩

/-- Daniel 11:11 (Pym 61, 2906). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Mem, .Resh, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Nun, .Lamed, .Het, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.He, .Mem, .Vav, .NunFinal],
    [.Resh, .Bet],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 61 ∧ verseTotal .Hebrew v0_309 = 2906 := ⟨rfl, rfl⟩

/-- Daniel 11:12 (Pym 34, 1629). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.Yod, .Resh, .Vav, .MemFinal],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Vav, .He, .Pe, .Yod, .Lamed],
    [.Resh, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Vav, .Zayin]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 34 ∧ verseTotal .Hebrew v0_310 = 1629 := ⟨rfl, rfl⟩

/-- Daniel 11:13 (Pym 67, 3727). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.He, .Mem, .Vav, .NunFinal],
    [.Resh, .Bet],
    [.Mem, .NunFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Qof, .TsadiFinal],
    [.He, .Ayin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Bet, .Vav, .Alef],
    [.Bet, .Het, .Yod, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Resh, .Kaf, .Vav, .Shin],
    [.Resh, .Bet]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 67 ∧ verseTotal .Hebrew v0_311 = 3727 := ⟨rfl, rfl⟩

/-- Daniel 11:14 (Pym 60, 2807). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Pe, .Resh, .Yod, .Tsadi, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Nun, .Shin, .Alef, .Vav],
    [.Lamed, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Vav, .Nun, .Kaf, .Shin, .Lamed, .Vav]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 60 ∧ verseTotal .Hebrew v0_312 = 2807 := ⟨rfl, rfl⟩

/-- Daniel 11:15 (Pym 71, 3496). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Pe, .KafFinal],
    [.Samekh, .Vav, .Lamed, .Lamed, .He],
    [.Vav, .Lamed, .Kaf, .Dalet],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav, .Tav],
    [.He, .Nun, .Gimel, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Ayin, .MemFinal],
    [.Mem, .Bet, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Het],
    [.Lamed, .Ayin, .Mem, .Dalet]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 71 ∧ verseTotal .Hebrew v0_313 = 3496 := ⟨rfl, rfl⟩

/-- Daniel 11:16 (Pym 51, 1789). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Resh, .Tsadi, .Vav, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Tsadi, .Bet, .Yod],
    [.Vav, .Kaf, .Lamed, .He],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 51 ∧ verseTotal .Hebrew v0_314 = 1789 := ⟨rfl, rfl⟩

/-- Daniel 11:17 (Pym 73, 5849). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .Tav, .Qof, .PeFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Vav, .Bet, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Vav],
    [.Tav, .He, .Yod, .He]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 73 ∧ verseTotal .Hebrew v0_315 = 5849 := ⟨rfl, rfl⟩

/-- Daniel 11:18 (Pym 53, 4064). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Yod, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Dalet],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Yod, .Tav],
    [.Qof, .Tsadi, .Yod, .NunFinal],
    [.Het, .Resh, .Pe, .Tav, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Het, .Resh, .Pe, .Tav, .Vav],
    [.Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Vav]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 53 ∧ verseTotal .Hebrew v0_316 = 4064 := ⟨rfl, rfl⟩

/-- Daniel 11:19 (Pym 34, 1674). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Mem, .Ayin, .Vav, .Zayin, .Yod],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Vav, .Nun, .Kaf, .Shin, .Lamed],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 34 ∧ verseTotal .Hebrew v0_317 = 1674 := ⟨rfl, rfl⟩

/-- Daniel 11:20 (Pym 58, 2697). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Vav],
    [.Mem, .Ayin, .Bet, .Yod, .Resh],
    [.Nun, .Vav, .Gimel, .Shin],
    [.He, .Dalet, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 58 ∧ verseTotal .Hebrew v0_318 = 2697 := ⟨rfl, rfl⟩

/-- Daniel 11:21 (Pym 59, 3190). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Vav],
    [.Nun, .Bet, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Vav, .Dalet],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .Bet, .Alef],
    [.Bet, .Shin, .Lamed, .Vav, .He],
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Bet, .Het, .Lamed, .Qof, .Lamed, .Qof, .Vav, .Tav]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 59 ∧ verseTotal .Hebrew v0_319 = 3190 := ⟨rfl, rfl⟩

/-- Daniel 11:22 (Pym 38, 2956). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Ayin, .Vav, .Tav],
    [.He, .Shin, .Tet, .PeFinal],
    [.Yod, .Shin, .Tet, .Pe, .Vav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Resh, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Bet, .Resh, .Yod, .Tav]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 38 ∧ verseTotal .Hebrew v0_320 = 2956 := ⟨rfl, rfl⟩

/-- Daniel 11:23 (Pym 37, 2291). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Tav, .Het, .Bet, .Resh, .Vav, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Resh, .Mem, .He],
    [.Vav, .Ayin, .Lamed, .He],
    [.Vav, .Ayin, .Tsadi, .MemFinal],
    [.Bet, .Mem, .Ayin, .Tet],
    [.Gimel, .Vav, .Yod]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 37 ∧ verseTotal .Hebrew v0_321 = 2291 := ⟨rfl, rfl⟩

/-- Daniel 11:24 (Pym 93, 6797). -/
def v0_322 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Lamed, .Vav, .He],
    [.Vav, .Bet, .Mem, .Shin, .Mem, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Bet, .Vav, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Zayin, .He],
    [.Vav, .Shin, .Lamed, .Lamed],
    [.Vav, .Resh, .Kaf, .Vav, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Bet, .Zayin, .Vav, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Het, .Shin, .Bet],
    [.Mem, .Het, .Shin, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Tav]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 93 ∧ verseTotal .Hebrew v0_322 = 6797 := ⟨rfl, rfl⟩

/-- Daniel 11:25 (Pym 90, 3449). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Resh],
    [.Kaf, .Het, .Vav],
    [.Vav, .Lamed, .Bet, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Bet, .Het, .Yod, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Yod, .Tav, .Gimel, .Resh, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Het, .Yod, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Ayin, .Tsadi, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .Het, .Shin, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 90 ∧ verseTotal .Hebrew v0_323 = 3449 := ⟨rfl, rfl⟩

/-- Daniel 11:26 (Pym 41, 2094). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Yod],
    [.Pe, .Tav],
    [.Bet, .Gimel, .Vav],
    [.Yod, .Shin, .Bet, .Resh, .Vav, .He, .Vav],
    [.Vav, .Het, .Yod, .Lamed, .Vav],
    [.Yod, .Shin, .Tet, .Vav, .PeFinal],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 41 ∧ verseTotal .Hebrew v0_324 = 2094 := ⟨rfl, rfl⟩

/-- Daniel 11:27 (Pym 57, 2743). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Yod, .He, .MemFinal],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Lamed, .Mem, .Resh, .Ayin],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Zayin, .Bet],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Lamed, .Het],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Qof, .TsadiFinal],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 57 ∧ verseTotal .Hebrew v0_325 = 2743 := ⟨rfl, rfl⟩

/-- Daniel 11:28 (Pym 43, 3364). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Bet, .Resh, .Kaf, .Vav, .Shin],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Lamed, .Bet, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Yod, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Ayin, .Shin, .He],
    [.Vav, .Shin, .Bet],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 43 ∧ verseTotal .Hebrew v0_326 = 3364 := ⟨rfl, rfl⟩

/-- Daniel 11:29 (Pym 36, 1857). -/
def v0_327 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Bet, .Alef],
    [.Bet, .Nun, .Gimel, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Kaf, .Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .Kaf, .Alef, .Het, .Resh, .Nun, .He]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 36 ∧ verseTotal .Hebrew v0_327 = 1857 := ⟨rfl, rfl⟩

/-- Daniel 11:30 (Pym 60, 4240). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Bet, .Vav],
    [.Tsadi, .Yod, .Yod, .MemFinal],
    [.Kaf, .Tav, .Yod, .MemFinal],
    [.Vav, .Nun, .Kaf, .Alef, .He],
    [.Vav, .Shin, .Bet],
    [.Vav, .Zayin, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Yod, .Tav],
    [.Qof, .Vav, .Dalet, .Shin],
    [.Vav, .Ayin, .Shin, .He],
    [.Vav, .Shin, .Bet],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Zayin, .Bet, .Yod],
    [.Bet, .Resh, .Yod, .Tav],
    [.Qof, .Dalet, .Shin]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 60 ∧ verseTotal .Hebrew v0_328 = 4240 := ⟨rfl, rfl⟩

/-- Daniel 11:31 (Pym 56, 3441). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Ayin, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Vav, .Het, .Lamed, .Lamed, .Vav],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.He, .Mem, .Ayin, .Vav, .Zayin],
    [.Vav, .He, .Samekh, .Yod, .Resh, .Vav],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.He, .Shin, .Qof, .Vav, .TsadiFinal],
    [.Mem, .Shin, .Vav, .Mem, .MemFinal]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 56 ∧ verseTotal .Hebrew v0_329 = 3441 := ⟨rfl, rfl⟩

/-- Daniel 11:32 (Pym 43, 2727). -/
def v0_330 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Resh, .Shin, .Yod, .Ayin, .Yod],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .Het, .Nun, .Yod, .PeFinal],
    [.Bet, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.Vav, .Ayin, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Yod, .Het, .Zayin, .Qof, .Vav],
    [.Vav, .Ayin, .Shin, .Vav]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 43 ∧ verseTotal .Hebrew v0_330 = 2727 := ⟨rfl, rfl⟩

/-- Daniel 11:33 (Pym 48, 1996). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Kaf, .Yod, .Lamed, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Lamed, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Nun, .Kaf, .Shin, .Lamed, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Lamed, .He, .Bet, .He],
    [.Bet, .Shin, .Bet, .Yod],
    [.Vav, .Bet, .Bet, .Zayin, .He],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 48 ∧ verseTotal .Hebrew v0_331 = 1996 := ⟨rfl, rfl⟩

/-- Daniel 11:34 (Pym 40, 2273). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Kaf, .Shin, .Lamed, .MemFinal],
    [.Yod, .Ayin, .Zayin, .Resh, .Vav],
    [.Ayin, .Zayin, .Resh],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Nun, .Lamed, .Vav, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Het, .Lamed, .Qof, .Lamed, .Qof, .Vav, .Tav]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 40 ∧ verseTotal .Hebrew v0_332 = 2273 := ⟨rfl, rfl⟩

/-- Daniel 11:35 (Pym 50, 2920). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Kaf, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Lamed, .Tsadi, .Resh, .Vav, .PeFinal],
    [.Bet, .He, .MemFinal],
    [.Vav, .Lamed, .Bet, .Resh, .Resh],
    [.Vav, .Lamed, .Lamed, .Bet, .NunFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Tav],
    [.Qof, .TsadiFinal],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 50 ∧ verseTotal .Hebrew v0_333 = 2920 := ⟨rfl, rfl⟩

/-- Daniel 11:36 (Pym 78, 4788). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .Resh, .Tsadi, .Vav, .Nun, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tav, .Resh, .Vav, .Mem, .MemFinal],
    [.Vav, .Yod, .Tav, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .MemFinal],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .He],
    [.Zayin, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Het, .Resh, .Tsadi, .He],
    [.Nun, .Ayin, .Shin, .Tav, .He]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 78 ∧ verseTotal .Hebrew v0_334 = 4788 := ⟨rfl, rfl⟩

/-- Daniel 11:37 (Pym 55, 2560). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Het, .Mem, .Dalet, .Tav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Tav, .Gimel, .Dalet, .Lamed]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 55 ∧ verseTotal .Hebrew v0_335 = 2560 := ⟨rfl, rfl⟩

/-- Daniel 11:38 (Pym 69, 2637). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Lamed, .He],
    [.Mem, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Vav],
    [.Yod, .Kaf, .Bet, .Dalet],
    [.Vav, .Lamed, .Alef, .Lamed, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .He, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Yod, .Kaf, .Bet, .Dalet],
    [.Bet, .Zayin, .He, .Bet],
    [.Vav, .Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Bet, .Het, .Mem, .Dalet, .Vav, .Tav]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 69 ∧ verseTotal .Hebrew v0_336 = 2637 := ⟨rfl, rfl⟩

/-- Daniel 11:39 (Pym 65, 3476). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Lamed, .Mem, .Bet, .Tsadi, .Resh, .Yod],
    [.Mem, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .Vav, .He],
    [.Nun, .Kaf, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Resh],
    [.Yod, .Resh, .Bet, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .He, .Mem, .Shin, .Yod, .Lamed, .MemFinal],
    [.Bet, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Mem, .He],
    [.Yod, .Het, .Lamed, .Qof],
    [.Bet, .Mem, .Het, .Yod, .Resh]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 65 ∧ verseTotal .Hebrew v0_337 = 3476 := ⟨rfl, rfl⟩

/-- Daniel 11:40 (Pym 78, 6154). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Tav],
    [.Qof, .TsadiFinal],
    [.Yod, .Tav, .Nun, .Gimel, .Het],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Yod, .Shin, .Tav, .Ayin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Bet, .Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Nun, .Yod, .Vav, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Bet, .Alef],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Shin, .Tet, .PeFinal],
    [.Vav, .Ayin, .Bet, .Resh]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 78 ∧ verseTotal .Hebrew v0_338 = 6154 := ⟨rfl, rfl⟩

/-- Daniel 11:41 (Pym 56, 2837). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Tsadi, .Bet, .Yod],
    [.Vav, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Vav, .Alef, .Lamed, .He],
    [.Yod, .Mem, .Lamed, .Tet, .Vav],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Mem, .Vav, .Alef, .Bet],
    [.Vav, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 56 ∧ verseTotal .Hebrew v0_339 = 2837 := ⟨rfl, rfl⟩

/-- Daniel 11:42 (Pym 35, 2365). -/
def v0_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Pe, .Lamed, .Yod, .Tet, .He]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 35 ∧ verseTotal .Hebrew v0_340 = 2365 := ⟨rfl, rfl⟩

/-- Daniel 11:43 (Pym 50, 2310). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Lamed],
    [.Bet, .Mem, .Kaf, .Mem, .Nun, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Het, .Mem, .Dalet, .Vav, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .Yod, .MemFinal],
    [.Vav, .Kaf, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Ayin, .Dalet, .Yod, .Vav]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 50 ∧ verseTotal .Hebrew v0_341 = 2310 := ⟨rfl, rfl⟩

/-- Daniel 11:44 (Pym 52, 2587). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Vav, .Tav],
    [.Yod, .Bet, .He, .Lamed, .He, .Vav],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Vav, .Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Het, .Mem, .Alef],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Vav, .Lamed, .He, .Het, .Resh, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 52 ∧ verseTotal .Hebrew v0_342 = 2587 := ⟨rfl, rfl⟩

/-- Daniel 11:45 (Pym 47, 1850). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .Ayin],
    [.Alef, .He, .Lamed, .Yod],
    [.Alef, .Pe, .Dalet, .Nun, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .He, .Resh],
    [.Tsadi, .Bet, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Zayin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 47 ∧ verseTotal .Hebrew v0_343 = 1850 := ⟨rfl, rfl⟩

/-- Daniel 12:1 (Pym 104, 6655). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.He, .Shin, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Ayin, .Tav],
    [.Tsadi, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .He, .Yod, .Tav, .He],
    [.Mem, .He, .Yod, .Vav, .Tav],
    [.Gimel, .Vav, .Yod],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Ayin, .Mem, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 104 ∧ verseTotal .Hebrew v0_344 = 6655 := ⟨rfl, rfl⟩

/-- Daniel 12:2 (Pym 53, 3122). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Yod, .Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Ayin, .Pe, .Resh],
    [.Yod, .Qof, .Yod, .Tsadi, .Vav],
    [.Alef, .Lamed, .He],
    [.Lamed, .Het, .Yod, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Alef, .Lamed, .He],
    [.Lamed, .Het, .Resh, .Pe, .Vav, .Tav],
    [.Lamed, .Dalet, .Resh, .Alef, .Vav, .NunFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 53 ∧ verseTotal .Hebrew v0_345 = 3122 := ⟨rfl, rfl⟩

/-- Daniel 12:3 (Pym 49, 2187). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Shin, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Yod, .Zayin, .He, .Resh, .Vav],
    [.Kaf, .Zayin, .He, .Resh],
    [.He, .Resh, .Qof, .Yod, .Ayin],
    [.Vav, .Mem, .Tsadi, .Dalet, .Yod, .Qof, .Yod],
    [.He, .Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 49 ∧ verseTotal .Hebrew v0_346 = 2187 := ⟨rfl, rfl⟩

/-- Daniel 12:4 (Pym 50, 4479). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Samekh, .Tav, .MemFinal],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Tav, .MemFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Ayin, .Dalet],
    [.Ayin, .Tav],
    [.Qof, .TsadiFinal],
    [.Yod, .Shin, .Tet, .Tet, .Vav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Resh, .Bet, .He],
    [.He, .Dalet, .Ayin, .Tav]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 50 ∧ verseTotal .Hebrew v0_347 = 4479 := ⟨rfl, rfl⟩

/-- Daniel 12:5 (Pym 61, 3876). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.He, .Nun, .He],
    [.Lamed, .Shin, .Pe, .Tav],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .Alef, .Het, .Dalet],
    [.He, .Nun, .He],
    [.Lamed, .Shin, .Pe, .Tav],
    [.He, .Yod, .Alef, .Resh]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 61 ∧ verseTotal .Hebrew v0_348 = 3876 := ⟨rfl, rfl⟩

/-- Daniel 12:6 (Pym 47, 3260). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Vav, .Shin],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Mem, .Yod, .Mem, .Yod],
    [.He, .Yod, .Alef, .Resh],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Qof, .TsadiFinal],
    [.He, .Pe, .Lamed, .Alef, .Vav, .Tav]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 47 ∧ verseTotal .Hebrew v0_349 = 3260 := ⟨rfl, rfl⟩

/-- Daniel 12:7 (Pym 115, 6595). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Vav, .Shin],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Mem, .Yod, .Mem, .Yod],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Shin, .Mem, .Alef, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Bet, .Het, .Yod],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Vav, .Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Nun, .Pe, .TsadiFinal],
    [.Yod, .Dalet],
    [.Ayin, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Tav, .Kaf, .Lamed, .Yod, .Nun, .He],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 115 ∧ verseTotal .Hebrew v0_350 = 6595 := ⟨rfl, rfl⟩

/-- Daniel 12:8 (Pym 35, 2004). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Yod, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .He],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Alef, .Lamed, .He]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 35 ∧ verseTotal .Hebrew v0_351 = 2004 := ⟨rfl, rfl⟩

/-- Daniel 12:9 (Pym 37, 2481). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Samekh, .Tav, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Tav, .Mem, .Yod, .MemFinal],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Tav],
    [.Qof, .TsadiFinal]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 37 ∧ verseTotal .Hebrew v0_352 = 2481 := ⟨rfl, rfl⟩

/-- Daniel 12:10 (Pym 63, 4497). -/
def v0_353 : VerseOf .Hebrew := [
    [.Yod, .Tav, .Bet, .Resh, .Resh, .Vav],
    [.Vav, .Yod, .Tav, .Lamed, .Bet, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Resh, .Pe, .Vav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Shin, .Yod, .Ayin, .Vav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Yod, .Bet, .Yod, .Nun, .Vav]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 63 ∧ verseTotal .Hebrew v0_353 = 4497 := ⟨rfl, rfl⟩

/-- Daniel 12:11 (Pym 42, 4486). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Tav],
    [.He, .Vav, .Samekh, .Resh],
    [.He, .Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Lamed, .Tav, .Tav],
    [.Shin, .Qof, .Vav, .TsadiFinal],
    [.Shin, .Mem, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 42 ∧ verseTotal .Hebrew v0_354 = 4486 := ⟨rfl, rfl⟩

/-- Daniel 12:12 (Pym 39, 3045). -/
def v0_355 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.He, .Mem, .Het, .Kaf, .He],
    [.Vav, .Yod, .Gimel, .Yod, .Ayin],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 39 ∧ verseTotal .Hebrew v0_355 = 3045 := ⟨rfl, rfl⟩

/-- Daniel 12:13 (Pym 32, 2290). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Qof, .TsadiFinal],
    [.Vav, .Tav, .Nun, .Vav, .Het],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Lamed, .Gimel, .Resh, .Lamed, .KafFinal],
    [.Lamed, .Qof, .TsadiFinal],
    [.He, .Yod, .Mem, .Yod, .NunFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 32 ∧ verseTotal .Hebrew v0_356 = 2290 := ⟨rfl, rfl⟩
