/-!
# The Tapestry — Tanakh 03-Lev, part 2 of 3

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


/-- Leviticus 14:35 (Pym 39, 2220). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Nun, .Gimel, .Ayin],
    [.Nun, .Resh, .Alef, .He],
    [.Lamed, .Yod],
    [.Bet, .Bet, .Yod, .Tav]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 39 ∧ verseTotal .Hebrew v1_0 = 2220 := ⟨rfl, rfl⟩

/-- Leviticus 14:36 (Pym 80, 5552). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Pe, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Bet, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tet, .Mem, .Alef],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Het, .Resh],
    [.Kaf, .NunFinal],
    [.Yod, .Bet, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 80 ∧ verseTotal .Hebrew v1_1 = 5552 := ⟨rfl, rfl⟩

/-- Leviticus 14:37 (Pym 64, 5973). -/
def v1_2 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .He, .Nun, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Qof, .Yod, .Resh, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Shin, .Qof, .Ayin, .Resh, .Vav, .Resh, .Tav],
    [.Yod, .Resh, .Qof, .Resh, .Qof, .Tav],
    [.Alef, .Vav],
    [.Alef, .Dalet, .Mem, .Dalet, .Mem, .Tav],
    [.Vav, .Mem, .Resh, .Alef, .Yod, .He, .NunFinal],
    [.Shin, .Pe, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Qof, .Yod, .Resh]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 64 ∧ verseTotal .Hebrew v1_2 = 5973 := ⟨rfl, rfl⟩

/-- Leviticus 14:38 (Pym 43, 3604). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Samekh, .Gimel, .Yod, .Resh],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 43 ∧ verseTotal .Hebrew v1_3 = 3604 := ⟨rfl, rfl⟩

/-- Leviticus 14:39 (Pym 41, 2763). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Qof, .Yod, .Resh, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 41 ∧ verseTotal .Hebrew v1_4 = 2763 := ⟨rfl, rfl⟩

/-- Leviticus 14:40 (Pym 61, 3107). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Het, .Lamed, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .He, .NunFinal],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Tet, .Mem, .Alef]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 61 ∧ verseTotal .Hebrew v1_5 = 3107 := ⟨rfl, rfl⟩

/-- Leviticus 14:41 (Pym 56, 4242). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Yod, .Qof, .Tsadi, .Ayin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Shin, .Pe, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Tsadi, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Tet, .Mem, .Alef]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 56 ∧ verseTotal .Hebrew v1_6 = 4242 := ⟨rfl, rfl⟩

/-- Leviticus 14:42 (Pym 51, 3369). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Vav, .Tav],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Pe, .Resh],
    [.Alef, .Het, .Resh],
    [.Yod, .Qof, .Het],
    [.Vav, .Tet, .Het],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 51 ∧ verseTotal .Hebrew v1_7 = 3369 := ⟨rfl, rfl⟩

/-- Leviticus 14:43 (Pym 58, 3944). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet],
    [.He, .Nun, .Gimel, .Ayin],
    [.Vav, .Pe, .Resh, .Het],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Resh],
    [.Het, .Lamed, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.He, .Qof, .Tsadi, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.He, .Tet, .Vav, .Het]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 58 ∧ verseTotal .Hebrew v1_8 = 3944 := ⟨rfl, rfl⟩

/-- Leviticus 14:44 (Pym 48, 3223). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Bet, .Yod, .Tav],
    [.Tsadi, .Resh, .Ayin, .Tav],
    [.Mem, .Mem, .Alef, .Resh, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Bet, .Yod, .Tav],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 48 ∧ verseTotal .Hebrew v1_9 = 3223 := ⟨rfl, rfl⟩

/-- Leviticus 14:45 (Pym 61, 4511). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Tet, .Mem, .Alef]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 61 ∧ verseTotal .Hebrew v1_10 = 4511 := ⟨rfl, rfl⟩

/-- Leviticus 14:46 (Pym 33, 1668). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Samekh, .Gimel, .Yod, .Resh],
    [.Alef, .Tav, .Vav],
    [.Yod, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 33 ∧ verseTotal .Hebrew v1_11 = 1668 := ⟨rfl, rfl⟩

/-- Leviticus 14:47 (Pym 40, 2259). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Kaf, .Bet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .He, .Alef, .Kaf, .Lamed],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 40 ∧ verseTotal .Hebrew v1_12 = 2259 := ⟨rfl, rfl⟩

/-- Leviticus 14:48 (Pym 70, 4045). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Alef],
    [.Yod, .Bet, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Pe, .Shin, .He],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Tet, .Het],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Tet, .He, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Nun, .Resh, .Pe, .Alef],
    [.He, .Nun, .Gimel, .Ayin]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 70 ∧ verseTotal .Hebrew v1_13 = 4045 := ⟨rfl, rfl⟩

/-- Leviticus 14:49 (Pym 41, 3802). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Lamed, .Het, .Tet, .Alef],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Shin, .Tav, .Yod],
    [.Tsadi, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .TsadiFinal],
    [.Alef, .Resh, .Zayin],
    [.Vav, .Shin, .Nun, .Yod],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Vav, .Alef, .Zayin, .Bet]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 41 ∧ verseTotal .Hebrew v1_14 = 3802 := ⟨rfl, rfl⟩

/-- Leviticus 14:50 (Pym 31, 2370). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.He, .Tsadi, .Pe, .Resh],
    [.He, .Alef, .Het, .Tav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Het, .Resh, .Shin],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 31 ∧ verseTotal .Hebrew v1_15 = 2370 := ⟨rfl, rfl⟩

/-- Leviticus 14:51 (Pym 90, 6324). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Ayin, .TsadiFinal],
    [.He, .Alef, .Resh, .Zayin],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Zayin, .Bet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Pe, .Resh],
    [.He, .Het, .Yod, .He],
    [.Vav, .Tet, .Bet, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Dalet, .MemFinal],
    [.He, .Tsadi, .Pe, .Resh],
    [.He, .Shin, .Het, .Vav, .Tet, .He],
    [.Vav, .Bet, .Mem, .Yod, .MemFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .He, .Zayin, .He],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 90 ∧ verseTotal .Hebrew v1_16 = 6324 := ⟨rfl, rfl⟩

/-- Leviticus 14:52 (Pym 61, 3524). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tet, .Alef],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Bet, .Dalet, .MemFinal],
    [.He, .Tsadi, .Pe, .Vav, .Resh],
    [.Vav, .Bet, .Mem, .Yod, .MemFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Bet, .Tsadi, .Pe, .Resh],
    [.He, .Het, .Yod, .He],
    [.Vav, .Bet, .Ayin, .TsadiFinal],
    [.He, .Alef, .Resh, .Zayin],
    [.Vav, .Bet, .Alef, .Zayin, .Bet],
    [.Vav, .Bet, .Shin, .Nun, .Yod],
    [.He, .Tav, .Vav, .Lamed, .Ayin, .Tav]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 61 ∧ verseTotal .Hebrew v1_17 = 3524 := ⟨rfl, rfl⟩

/-- Leviticus 14:53 (Pym 47, 3161). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Tsadi, .Pe, .Resh],
    [.He, .Het, .Yod, .He],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 47 ∧ verseTotal .Hebrew v1_18 = 3161 := ⟨rfl, rfl⟩

/-- Leviticus 14:54 (Pym 24, 2578). -/
def v1_19 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Nun, .Gimel, .Ayin],
    [.He, .Tsadi, .Resh, .Ayin, .Tav],
    [.Vav, .Lamed, .Nun, .Tav, .Qof]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 24 ∧ verseTotal .Hebrew v1_19 = 2578 := ⟨rfl, rfl⟩

/-- Leviticus 14:55 (Pym 15, 1258). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Tsadi, .Resh, .Ayin, .Tav],
    [.He, .Bet, .Gimel, .Dalet],
    [.Vav, .Lamed, .Bet, .Yod, .Tav]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 15 ∧ verseTotal .Hebrew v1_20 = 1258 := ⟨rfl, rfl⟩

/-- Leviticus 14:56 (Pym 17, 1964). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Alef, .Tav],
    [.Vav, .Lamed, .Samekh, .Pe, .Het, .Tav],
    [.Vav, .Lamed, .Bet, .He, .Resh, .Tav]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 17 ∧ verseTotal .Hebrew v1_21 = 1964 := ⟨rfl, rfl⟩

/-- Leviticus 14:57 (Pym 34, 3216). -/
def v1_22 : VerseOf .Hebrew := [
    [.Lamed, .He, .Vav, .Resh, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Tet, .Mem, .Alef],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Tet, .He, .Resh],
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Tsadi, .Resh, .Ayin, .Tav]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 34 ∧ verseTotal .Hebrew v1_22 = 3216 := ⟨rfl, rfl⟩

/-- Leviticus 15:1 (Pym 25, 1188). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 25 ∧ verseTotal .Hebrew v1_23 = 1188 := ⟨rfl, rfl⟩

/-- Leviticus 15:2 (Pym 53, 2931). -/
def v1_24 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Zayin, .Bet],
    [.Mem, .Bet, .Shin, .Resh, .Vav],
    [.Zayin, .Vav, .Bet, .Vav],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 53 ∧ verseTotal .Hebrew v1_24 = 2931 := ⟨rfl, rfl⟩

/-- Leviticus 15:3 (Pym 54, 4150). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Tet, .Mem, .Alef, .Tav, .Vav],
    [.Bet, .Zayin, .Vav, .Bet, .Vav],
    [.Resh, .Resh],
    [.Bet, .Shin, .Resh, .Vav],
    [.Alef, .Tav],
    [.Zayin, .Vav, .Bet, .Vav],
    [.Alef, .Vav],
    [.He, .Het, .Tav, .Yod, .MemFinal],
    [.Bet, .Shin, .Resh, .Vav],
    [.Mem, .Zayin, .Vav, .Bet, .Vav],
    [.Tet, .Mem, .Alef, .Tav, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 54 ∧ verseTotal .Hebrew v1_25 = 4150 := ⟨rfl, rfl⟩

/-- Leviticus 15:4 (Pym 46, 2550). -/
def v1_26 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Zayin, .Bet],
    [.Yod, .Tet, .Mem, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 46 ∧ verseTotal .Hebrew v1_26 = 2550 := ⟨rfl, rfl⟩

/-- Leviticus 15:5 (Pym 43, 2191). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .Mem, .Shin, .Kaf, .Bet, .Vav],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 43 ∧ verseTotal .Hebrew v1_27 = 2191 := ⟨rfl, rfl⟩

/-- Leviticus 15:6 (Pym 51, 2351). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Zayin, .Bet],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 51 ∧ verseTotal .Hebrew v1_28 = 2351 := ⟨rfl, rfl⟩

/-- Leviticus 15:7 (Pym 39, 1572). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Gimel, .Ayin],
    [.Bet, .Bet, .Shin, .Resh],
    [.He, .Zayin, .Bet],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 39 ∧ verseTotal .Hebrew v1_29 = 1572 := ⟨rfl, rfl⟩

/-- Leviticus 15:8 (Pym 41, 1498). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Resh, .Qof],
    [.He, .Zayin, .Bet],
    [.Bet, .Tet, .He, .Vav, .Resh],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 41 ∧ verseTotal .Hebrew v1_30 = 1498 := ⟨rfl, rfl⟩

/-- Leviticus 15:9 (Pym 26, 1246). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Resh, .Kaf, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Zayin, .Bet],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 26 ∧ verseTotal .Hebrew v1_31 = 1246 := ⟨rfl, rfl⟩

/-- Leviticus 15:10 (Pym 69, 3737). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Yod, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .He, .Nun, .Vav, .Shin, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 69 ∧ verseTotal .Hebrew v1_32 = 3737 := ⟨rfl, rfl⟩

/-- Leviticus 15:11 (Pym 55, 2126). -/
def v1_33 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.He, .Zayin, .Bet],
    [.Vav, .Yod, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Shin, .Tet, .PeFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 55 ∧ verseTotal .Hebrew v1_33 = 2126 := ⟨rfl, rfl⟩

/-- Leviticus 15:12 (Pym 38, 2459). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Het, .Resh, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.He, .Zayin, .Bet],
    [.Yod, .Shin, .Bet, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .TsadiFinal],
    [.Yod, .Shin, .Tet, .PeFinal],
    [.Bet, .Mem, .Yod, .MemFinal]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 38 ∧ verseTotal .Hebrew v1_34 = 2459 := ⟨rfl, rfl⟩

/-- Leviticus 15:13 (Pym 64, 3544). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Tet, .He, .Resh],
    [.He, .Zayin, .Bet],
    [.Mem, .Zayin, .Vav, .Bet, .Vav],
    [.Vav, .Samekh, .Pe, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Tet, .He, .Resh, .Tav, .Vav],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Shin, .Resh, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 64 ∧ verseTotal .Hebrew v1_35 = 3544 := ⟨rfl, rfl⟩

/-- Leviticus 15:14 (Pym 69, 4030). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Yod, .Qof, .Het],
    [.Lamed, .Vav],
    [.Shin, .Tav, .Yod],
    [.Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .He],
    [.Vav, .Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Nun, .Tav, .Nun, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 69 ∧ verseTotal .Hebrew v1_36 = 4030 := ⟨rfl, rfl⟩

/-- Leviticus 15:15 (Pym 51, 2221). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Vav, .He, .Alef, .Het, .Dalet],
    [.Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Zayin, .Vav, .Bet, .Vav]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 51 ∧ verseTotal .Hebrew v1_37 = 2221 := ⟨rfl, rfl⟩

/-- Leviticus 15:16 (Pym 46, 3735). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Tsadi, .Alef],
    [.Mem, .Mem, .Nun, .Vav],
    [.Shin, .Kaf, .Bet, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 46 ∧ verseTotal .Hebrew v1_38 = 3735 := ⟨rfl, rfl⟩

/-- Leviticus 15:17 (Pym 48, 2630). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Gimel, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Kaf, .Bet, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 48 ∧ verseTotal .Hebrew v1_39 = 2630 := ⟨rfl, rfl⟩

/-- Leviticus 15:18 (Pym 44, 3676). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav, .He],
    [.Shin, .Kaf, .Bet, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Resh, .Het, .Tsadi, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 44 ∧ verseTotal .Hebrew v1_40 = 3676 := ⟨rfl, rfl⟩

/-- Leviticus 15:19 (Pym 63, 3728). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Tav, .He, .Yod, .He],
    [.Zayin, .Bet, .He],
    [.Dalet, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Zayin, .Bet, .He],
    [.Bet, .Bet, .Shin, .Resh, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Nun, .Dalet, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .He],
    [.Yod, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 63 ∧ verseTotal .Hebrew v1_41 = 3728 := ⟨rfl, rfl⟩

/-- Leviticus 15:20 (Pym 40, 3351). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Nun, .Dalet, .Tav, .He],
    [.Yod, .Tet, .Mem, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 40 ∧ verseTotal .Hebrew v1_42 = 3351 := ⟨rfl, rfl⟩

/-- Leviticus 15:21 (Pym 40, 1473). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Mem, .Shin, .Kaf, .Bet, .He],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 40 ∧ verseTotal .Hebrew v1_43 = 1473 := ⟨rfl, rfl⟩

/-- Leviticus 15:22 (Pym 50, 2535). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 50 ∧ verseTotal .Hebrew v1_44 = 2535 := ⟨rfl, rfl⟩

/-- Leviticus 15:23 (Pym 52, 2589). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .Bet],
    [.He, .Vav, .Alef],
    [.Alef, .Vav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Bet, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Nun, .Gimel, .Ayin, .Vav],
    [.Bet, .Vav],
    [.Yod, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 52 ∧ verseTotal .Hebrew v1_45 = 2589 := ⟨rfl, rfl⟩

/-- Leviticus 15:24 (Pym 63, 4774). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Shin, .Kaf, .Bet],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Nun, .Dalet, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Tet, .Mem, .Alef],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 63 ∧ verseTotal .Hebrew v1_46 = 4774 := ⟨rfl, rfl⟩

/-- Leviticus 15:25 (Pym 79, 4362). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .Zayin, .Vav, .Bet],
    [.Zayin, .Vav, .Bet],
    [.Dalet, .Mem, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Lamed, .Alef],
    [.Ayin, .Tav],
    [.Nun, .Dalet, .Tav, .He],
    [.Alef, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Zayin, .Vav, .Bet],
    [.Ayin, .Lamed],
    [.Nun, .Dalet, .Tav, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Zayin, .Vav, .Bet],
    [.Tet, .Mem, .Alef, .Tav, .He],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Nun, .Dalet, .Tav, .He],
    [.Tav, .He, .Yod, .He],
    [.Tet, .Mem, .Alef, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 79 ∧ verseTotal .Hebrew v1_47 = 4362 := ⟨rfl, rfl⟩

/-- Leviticus 15:26 (Pym 75, 5241). -/
def v1_48 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .Bet],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Zayin, .Vav, .Bet, .He],
    [.Kaf, .Mem, .Shin, .Kaf, .Bet],
    [.Nun, .Dalet, .Tav, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tet, .Mem, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Tet, .Mem, .Alef, .Tav],
    [.Nun, .Dalet, .Tav, .He]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 75 ∧ verseTotal .Hebrew v1_48 = 5241 := ⟨rfl, rfl⟩

/-- Leviticus 15:27 (Pym 41, 1208). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Vav, .Gimel, .Ayin],
    [.Bet, .MemFinal],
    [.Yod, .Tet, .Mem, .Alef],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 41 ∧ verseTotal .Hebrew v1_49 = 1208 := ⟨rfl, rfl⟩

/-- Leviticus 15:28 (Pym 35, 2413). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tet, .He, .Resh, .He],
    [.Mem, .Zayin, .Vav, .Bet, .He],
    [.Vav, .Samekh, .Pe, .Resh, .He],
    [.Lamed, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh],
    [.Tav, .Tet, .He, .Resh]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 35 ∧ verseTotal .Hebrew v1_50 = 2413 := ⟨rfl, rfl⟩

/-- Leviticus 15:29 (Pym 63, 4144). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Tav, .Qof, .Het],
    [.Lamed, .He],
    [.Shin, .Tav, .Yod],
    [.Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .He],
    [.Vav, .He, .Bet, .Yod, .Alef, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 63 ∧ verseTotal .Hebrew v1_51 = 4144 := ⟨rfl, rfl⟩

/-- Leviticus 15:30 (Pym 57, 3035). -/
def v1_52 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Zayin, .Vav, .Bet],
    [.Tet, .Mem, .Alef, .Tav, .He]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 57 ∧ verseTotal .Hebrew v1_52 = 3035 := ⟨rfl, rfl⟩

/-- Leviticus 15:31 (Pym 55, 5059). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .He, .Zayin, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Tet, .Mem, .Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tav, .Vav],
    [.Bet, .Tet, .Mem, .Alef, .Tav, .MemFinal],
    [.Bet, .Tet, .Mem, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Kaf, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 55 ∧ verseTotal .Hebrew v1_53 = 5059 := ⟨rfl, rfl⟩

/-- Leviticus 15:32 (Pym 35, 3653). -/
def v1_54 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Zayin, .Bet],
    [.Vav, .Alef, .Shin, .Resh],
    [.Tav, .Tsadi, .Alef],
    [.Mem, .Mem, .Nun, .Vav],
    [.Shin, .Kaf, .Bet, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Lamed, .Tet, .Mem, .Alef, .He],
    [.Bet, .He]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 35 ∧ verseTotal .Hebrew v1_54 = 3653 := ⟨rfl, rfl⟩

/-- Leviticus 15:33 (Pym 48, 2724). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .He, .Dalet, .Vav, .He],
    [.Bet, .Nun, .Dalet, .Tav, .He],
    [.Vav, .He, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Zayin, .Vav, .Bet, .Vav],
    [.Lamed, .Zayin, .Kaf, .Resh],
    [.Vav, .Lamed, .Nun, .Qof, .Bet, .He],
    [.Vav, .Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Tet, .Mem, .Alef, .He]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 48 ∧ verseTotal .Hebrew v1_55 = 2724 := ⟨rfl, rfl⟩

/-- Leviticus 16:1 (Pym 50, 3369). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Tav, .Vav]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 50 ∧ verseTotal .Hebrew v1_56 = 3369 := ⟨rfl, rfl⟩

/-- Leviticus 16:2 (Pym 96, 6825). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Bet, .Alef],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Pe, .Resh, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Nun, .NunFinal],
    [.Alef, .Resh, .Alef, .He],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Tav]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 96 ∧ verseTotal .Hebrew v1_57 = 6825 := ⟨rfl, rfl⟩

/-- Leviticus 16:3 (Pym 38, 2385). -/
def v1_58 : VerseOf .Hebrew := [
    [.Bet, .Zayin, .Alef, .Tav],
    [.Yod, .Bet, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Bet, .Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 38 ∧ verseTotal .Hebrew v1_58 = 2385 := ⟨rfl, rfl⟩

/-- Leviticus 16:4 (Pym 84, 5805). -/
def v1_59 : VerseOf .Hebrew := [
    [.Kaf, .Tav, .Nun, .Tav],
    [.Bet, .Dalet],
    [.Qof, .Dalet, .Shin],
    [.Yod, .Lamed, .Bet, .Shin],
    [.Vav, .Mem, .Kaf, .Nun, .Samekh, .Yod],
    [.Bet, .Dalet],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .Bet, .Alef, .Bet, .Nun, .Tet],
    [.Bet, .Dalet],
    [.Yod, .Het, .Gimel, .Resh],
    [.Vav, .Bet, .Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Bet, .Dalet],
    [.Yod, .Tsadi, .Nun, .PeFinal],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Qof, .Dalet, .Shin],
    [.He, .MemFinal],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .Lamed, .Bet, .Shin, .MemFinal]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 84 ∧ verseTotal .Hebrew v1_59 = 5805 := ⟨rfl, rfl⟩

/-- Leviticus 16:5 (Pym 46, 3362). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Tav],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Qof, .Het],
    [.Shin, .Nun, .Yod],
    [.Shin, .Ayin, .Yod, .Resh, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 46 ∧ verseTotal .Hebrew v1_60 = 3362 := ⟨rfl, rfl⟩

/-- Leviticus 16:6 (Pym 40, 3108). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Bet, .Ayin, .Dalet, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 40 ∧ verseTotal .Hebrew v1_61 = 3108 := ⟨rfl, rfl⟩

/-- Leviticus 16:7 (Pym 42, 2946). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Shin, .Ayin, .Yod, .Resh, .MemFinal],
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 42 ∧ verseTotal .Hebrew v1_62 = 2946 := ⟨rfl, rfl⟩

/-- Leviticus 16:8 (Pym 51, 3203). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.He, .Shin, .Ayin, .Yod, .Resh, .MemFinal],
    [.Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Gimel, .Vav, .Resh, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Ayin, .Zayin, .Alef, .Zayin, .Lamed]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 51 ∧ verseTotal .Hebrew v1_63 = 3203 := ⟨rfl, rfl⟩

/-- Leviticus 16:9 (Pym 46, 3392). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .He, .Vav],
    [.Het, .Tet, .Alef, .Tav]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 46 ∧ verseTotal .Hebrew v1_64 = 3392 := ⟨rfl, rfl⟩

/-- Leviticus 16:10 (Pym 68, 3662). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Ayin, .Zayin, .Alef, .Zayin, .Lamed],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Het, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Ayin, .Zayin, .Alef, .Zayin, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 68 ∧ verseTotal .Hebrew v1_65 = 3662 := ⟨rfl, rfl⟩

/-- Leviticus 16:11 (Pym 58, 5072). -/
def v1_66 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Bet, .Ayin, .Dalet, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 58 ∧ verseTotal .Hebrew v1_66 = 5072 := ⟨rfl, rfl⟩

/-- Leviticus 16:12 (Pym 69, 3868). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Mem, .Lamed, .Alef],
    [.He, .Mem, .Het, .Tav, .He],
    [.Gimel, .Het, .Lamed, .Yod],
    [.Alef, .Shin],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Lamed, .Alef],
    [.Het, .Pe, .Nun, .Yod, .Vav],
    [.Qof, .Tet, .Resh, .Tav],
    [.Samekh, .Mem, .Yod, .MemFinal],
    [.Dalet, .Qof, .He],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Pe, .Resh, .Kaf, .Tav]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 69 ∧ verseTotal .Hebrew v1_67 = 3868 := ⟨rfl, rfl⟩

/-- Leviticus 16:13 (Pym 60, 5883). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Tet, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Samekh, .He],
    [.Ayin, .Nun, .NunFinal],
    [.He, .Qof, .Tet, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 60 ∧ verseTotal .Hebrew v1_68 = 5883 := ⟨rfl, rfl⟩

/-- Leviticus 16:14 (Pym 66, 3626). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Pe, .Resh],
    [.Vav, .He, .Zayin, .He],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Yod, .Zayin, .He],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 66 ∧ verseTotal .Hebrew v1_69 = 3626 := ⟨rfl, rfl⟩

/-- Leviticus 16:15 (Pym 88, 8259). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Yod, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Pe, .Resh, .Kaf, .Tav],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Dalet, .MemFinal],
    [.He, .Pe, .Resh],
    [.Vav, .He, .Zayin, .He],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .Pe, .Resh, .Tav]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 88 ∧ verseTotal .Hebrew v1_70 = 8259 := ⟨rfl, rfl⟩

/-- Leviticus 16:16 (Pym 70, 5378). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Mem, .Tet, .Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Pe, .Shin, .Ayin, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Vav, .Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.He, .Shin, .Kaf, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Tet, .Mem, .Alef, .Tav, .MemFinal]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 70 ∧ verseTotal .Hebrew v1_71 = 5378 := ⟨rfl, rfl⟩

/-- Leviticus 16:17 (Pym 68, 3334). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Bet, .Bet, .Alef, .Vav],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Ayin, .Dalet],
    [.Tsadi, .Alef, .Tav, .Vav],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Bet, .Ayin, .Dalet, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 68 ∧ verseTotal .Hebrew v1_72 = 3334 := ⟨rfl, rfl⟩

/-- Leviticus 16:18 (Pym 69, 4005). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Qof, .Het],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Pe, .Resh],
    [.Vav, .Mem, .Dalet, .MemFinal],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Nun, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 69 ∧ verseTotal .Hebrew v1_73 = 4005 := ⟨rfl, rfl⟩

/-- Leviticus 16:19 (Pym 50, 2796). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .He, .Zayin, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Bet, .Alef, .Tsadi, .Bet, .Ayin, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .He, .Resh, .Vav],
    [.Vav, .Qof, .Dalet, .Shin, .Vav],
    [.Mem, .Tet, .Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 50 ∧ verseTotal .Hebrew v1_74 = 2796 := ⟨rfl, rfl⟩

/-- Leviticus 16:20 (Pym 48, 3575). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .He],
    [.Mem, .Kaf, .Pe, .Resh],
    [.Alef, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.He, .Het, .Yod]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 48 ∧ verseTotal .Hebrew v1_75 = 3575 := ⟨rfl, rfl⟩

/-- Leviticus 16:21 (Pym 110, 9884). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Mem, .KafFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.He, .Het, .Yod],
    [.Vav, .He, .Tav, .Vav, .Dalet, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Nun, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.Vav, .Shin, .Lamed, .Het],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Tav, .Yod],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 110 ∧ verseTotal .Hebrew v1_76 = 9884 := ⟨rfl, rfl⟩

/-- Leviticus 16:22 (Pym 47, 4190). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Nun, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Gimel, .Zayin, .Resh, .He],
    [.Vav, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 47 ∧ verseTotal .Hebrew v1_77 = 4190 := ⟨rfl, rfl⟩

/-- Leviticus 16:23 (Pym 53, 3021). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Pe, .Shin, .Tet],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Bet, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Shin],
    [.Bet, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .He, .Nun, .Yod, .Het, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 53 ∧ verseTotal .Hebrew v1_78 = 3021 := ⟨rfl, rfl⟩

/-- Leviticus 16:24 (Pym 72, 5669). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Vav, .Lamed, .Bet, .Shin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Bet, .Ayin, .Dalet, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 72 ∧ verseTotal .Hebrew v1_79 = 5669 := ⟨rfl, rfl⟩

/-- Leviticus 16:25 (Pym 22, 1266). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Lamed, .Bet],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Yod, .Qof, .Tet, .Yod, .Resh],
    [.He, .Mem, .Zayin, .Bet, .Het, .He]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 22 ∧ verseTotal .Hebrew v1_80 = 1266 := ⟨rfl, rfl⟩

/-- Leviticus 16:26 (Pym 60, 3395). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Shin, .Ayin, .Yod, .Resh],
    [.Lamed, .Ayin, .Zayin, .Alef, .Zayin, .Lamed],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 60 ∧ verseTotal .Hebrew v1_81 = 3395 := ⟨rfl, rfl⟩

/-- Leviticus 16:27 (Pym 86, 8663). -/
def v1_82 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Ayin, .Yod, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Bet, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Mem, .MemFinal],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Shin, .Resh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh, .Shin, .MemFinal]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 86 ∧ verseTotal .Hebrew v1_82 = 8663 := ⟨rfl, rfl⟩

/-- Leviticus 16:28 (Pym 49, 2907). -/
def v1_83 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 49 ∧ verseTotal .Hebrew v1_83 = 2907 := ⟨rfl, rfl⟩

/-- Leviticus 16:29 (Pym 80, 6748). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Tav, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.He, .Alef, .Zayin, .Resh, .Het],
    [.Vav, .He, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 80 ∧ verseTotal .Hebrew v1_84 = 6748 := ⟨rfl, rfl⟩

/-- Leviticus 16:30 (Pym 49, 2684). -/
def v1_85 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Tet, .He, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Tet, .He, .Resh, .Vav]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 49 ∧ verseTotal .Hebrew v1_85 = 2684 := ⟨rfl, rfl⟩

/-- Leviticus 16:31 (Pym 36, 4097). -/
def v1_86 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.He, .Yod, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Nun, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 36 ∧ verseTotal .Hebrew v1_86 = 4097 := ⟨rfl, rfl⟩

/-- Leviticus 16:32 (Pym 63, 4790). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Bet, .Shin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Bet, .Dalet],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 63 ∧ verseTotal .Hebrew v1_87 = 4790 := ⟨rfl, rfl⟩

/-- Leviticus 16:33 (Pym 60, 3854). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Yod, .Kaf, .Pe, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Qof, .He, .Lamed],
    [.Yod, .Kaf, .Pe, .Resh]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 60 ∧ verseTotal .Hebrew v1_88 = 3854 := ⟨rfl, rfl⟩

/-- Leviticus 16:34 (Pym 68, 5735). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Bet, .Shin, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 68 ∧ verseTotal .Hebrew v1_89 = 5735 := ⟨rfl, rfl⟩

/-- Leviticus 17:1 (Pym 18, 895). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 18 ∧ verseTotal .Hebrew v1_90 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 17:2 (Pym 59, 3143). -/
def v1_91 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 59 ∧ verseTotal .Hebrew v1_91 = 3143 := ⟨rfl, rfl⟩

/-- Leviticus 17:3 (Pym 57, 4579). -/
def v1_92 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Het, .Tet],
    [.Shin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Kaf, .Shin, .Bet],
    [.Alef, .Vav],
    [.Ayin, .Zayin],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Alef, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Het, .Tet],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 57 ∧ verseTotal .Hebrew v1_92 = 4579 := ⟨rfl, rfl⟩

/-- Leviticus 17:4 (Pym 86, 4730). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Alef],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .MemFinal],
    [.Yod, .Het, .Shin, .Bet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Dalet, .MemFinal],
    [.Shin, .Pe, .KafFinal],
    [.Vav, .Nun, .Kaf, .Resh, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 86 ∧ verseTotal .Hebrew v1_93 = 4730 := ⟨rfl, rfl⟩

/-- Leviticus 17:5 (Pym 99, 4848). -/
def v1_94 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Yod, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .He, .Bet, .Yod, .Alef, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Zayin, .Bet, .Het, .Vav],
    [.Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 99 ∧ verseTotal .Hebrew v1_94 = 4848 := ⟨rfl, rfl⟩

/-- Leviticus 17:6 (Pym 56, 2425). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.He, .Het, .Lamed, .Bet],
    [.Lamed, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 56 ∧ verseTotal .Hebrew v1_95 = 2425 := ⟨rfl, rfl⟩

/-- Leviticus 17:7 (Pym 62, 4421). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Bet, .Het, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Ayin, .Yod, .Resh, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Zayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 62 ∧ verseTotal .Hebrew v1_96 = 4421 := ⟨rfl, rfl⟩

/-- Leviticus 17:8 (Pym 57, 4575). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He, .MemFinal],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .NunFinal],
    [.He, .Gimel, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .He],
    [.Alef, .Vav],
    [.Zayin, .Bet, .Het]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 57 ∧ verseTotal .Hebrew v1_97 = 4575 := ⟨rfl, rfl⟩

/-- Leviticus 17:9 (Pym 52, 3235). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .Alef, .Nun, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Mem, .Yod, .Vav]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 52 ∧ verseTotal .Hebrew v1_98 = 3235 := ⟨rfl, rfl⟩

/-- Leviticus 17:10 (Pym 79, 7105). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .NunFinal],
    [.He, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Dalet, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Bet, .Nun, .Pe, .Shin],
    [.He, .Alef, .Kaf, .Lamed, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .He]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 79 ∧ verseTotal .Hebrew v1_99 = 7105 := ⟨rfl, rfl⟩

/-- Leviticus 17:11 (Pym 63, 4373). -/
def v1_100 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Pe, .Shin],
    [.He, .Bet, .Shin, .Resh],
    [.Bet, .Dalet, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Nun, .Yod],
    [.Nun, .Tav, .Tav, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Dalet, .MemFinal],
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .Pe, .Shin],
    [.Yod, .Kaf, .Pe, .Resh]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 63 ∧ verseTotal .Hebrew v1_100 = 4373 := ⟨rfl, rfl⟩

/-- Leviticus 17:12 (Pym 55, 3606). -/
def v1_101 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Mem, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Dalet, .MemFinal],
    [.Vav, .He, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Dalet, .MemFinal]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 55 ∧ verseTotal .Hebrew v1_101 = 3606 := ⟨rfl, rfl⟩

/-- Leviticus 17:13 (Pym 73, 5020). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .NunFinal],
    [.He, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Vav, .Dalet],
    [.Tsadi, .Yod, .Dalet],
    [.Het, .Yod, .He],
    [.Alef, .Vav],
    [.Ayin, .Vav, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Pe, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Vav, .Kaf, .Samekh, .He, .Vav],
    [.Bet, .Ayin, .Pe, .Resh]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 73 ∧ verseTotal .Hebrew v1_102 = 5020 := ⟨rfl, rfl⟩

/-- Leviticus 17:14 (Pym 75, 5297). -/
def v1_103 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Pe, .Shin],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Dalet, .Mem, .Vav],
    [.Bet, .Nun, .Pe, .Shin, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Shin],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Dalet, .Mem, .Vav],
    [.He, .Vav, .Alef],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed, .Yod, .Vav],
    [.Yod, .Kaf, .Resh, .Tav]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 75 ∧ verseTotal .Hebrew v1_103 = 5297 := ⟨rfl, rfl⟩

/-- Leviticus 17:15 (Pym 62, 3390). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Nun, .Bet, .Lamed, .He],
    [.Vav, .Tet, .Resh, .Pe, .He],
    [.Bet, .Alef, .Zayin, .Resh, .Het],
    [.Vav, .Bet, .Gimel, .Resh],
    [.Vav, .Kaf, .Bet, .Samekh],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Tet, .He, .Resh]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 62 ∧ verseTotal .Hebrew v1_104 = 3390 := ⟨rfl, rfl⟩

/-- Leviticus 17:16 (Pym 28, 1512). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Bet, .Samekh],
    [.Vav, .Bet, .Shin, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Het, .TsadiFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Ayin, .Vav, .Nun, .Vav]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 28 ∧ verseTotal .Hebrew v1_105 = 1512 := ⟨rfl, rfl⟩

/-- Leviticus 18:1 (Pym 18, 895). -/
def v1_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 18 ∧ verseTotal .Hebrew v1_106 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 18:2 (Pym 35, 1756). -/
def v1_107 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 35 ∧ verseTotal .Hebrew v1_107 = 1756 := ⟨rfl, rfl⟩

/-- Leviticus 18:3 (Pym 79, 7381). -/
def v1_108 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet, .Tav, .MemFinal],
    [.Bet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Vav, .Kaf, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Vav, .Bet, .Het, .Qof, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Kaf, .Vav]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 79 ∧ verseTotal .Hebrew v1_108 = 7381 := ⟨rfl, rfl⟩

/-- Leviticus 18:4 (Pym 43, 4207). -/
def v1_109 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .He, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 43 ∧ verseTotal .Hebrew v1_109 = 4207 := ⟨rfl, rfl⟩

/-- Leviticus 18:5 (Pym 47, 4286). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Het, .Yod],
    [.Bet, .He, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 47 ∧ verseTotal .Hebrew v1_110 = 4286 := ⟨rfl, rfl⟩

/-- Leviticus 18:6 (Pym 40, 3288). -/
def v1_111 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Shin, .Alef, .Resh],
    [.Bet, .Shin, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Bet, .Vav],
    [.Lamed, .Gimel, .Lamed, .Vav, .Tav],
    [.Ayin, .Resh, .Vav, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 40 ∧ verseTotal .Hebrew v1_111 = 3288 := ⟨rfl, rfl⟩

/-- Leviticus 18:7 (Pym 39, 3144). -/
def v1_112 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Alef, .Mem, .KafFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav, .He]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 39 ∧ verseTotal .Hebrew v1_112 = 3144 := ⟨rfl, rfl⟩

/-- Leviticus 18:8 (Pym 28, 2600). -/
def v1_113 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 28 ∧ verseTotal .Hebrew v1_113 = 2600 := ⟨rfl, rfl⟩

/-- Leviticus 18:9 (Pym 51, 4694). -/
def v1_114 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.Bet, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Vav],
    [.Bet, .Tav],
    [.Alef, .Mem, .KafFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Vav],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav],
    [.Het, .Vav, .TsadiFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav, .NunFinal]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 51 ∧ verseTotal .Hebrew v1_114 = 4694 := ⟨rfl, rfl⟩

/-- Leviticus 18:10 (Pym 37, 3962). -/
def v1_115 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Bet, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Vav],
    [.Bet, .Tav],
    [.Bet, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav, .NunFinal],
    [.Kaf, .Yod],
    [.Ayin, .Resh, .Vav, .Tav, .KafFinal],
    [.He, .Nun, .He]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 37 ∧ verseTotal .Hebrew v1_115 = 3962 := ⟨rfl, rfl⟩

/-- Leviticus 18:11 (Pym 41, 3922). -/
def v1_116 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Bet, .Tav],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav, .He]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 41 ∧ verseTotal .Hebrew v1_116 = 3922 := ⟨rfl, rfl⟩

/-- Leviticus 18:12 (Pym 28, 2139). -/
def v1_117 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Shin, .Alef, .Resh],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 28 ∧ verseTotal .Hebrew v1_117 = 2139 := ⟨rfl, rfl⟩

/-- Leviticus 18:13 (Pym 28, 2225). -/
def v1_118 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Vav, .Tav],
    [.Alef, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Kaf, .Yod],
    [.Shin, .Alef, .Resh],
    [.Alef, .Mem, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 28 ∧ verseTotal .Hebrew v1_118 = 2225 := ⟨rfl, rfl⟩

/-- Leviticus 18:14 (Pym 36, 3108). -/
def v1_119 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Bet],
    [.Dalet, .Dalet, .Tav, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 36 ∧ verseTotal .Hebrew v1_119 = 3108 := ⟨rfl, rfl⟩

/-- Leviticus 18:15 (Pym 34, 3550). -/
def v1_120 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Kaf, .Lamed, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Alef, .Shin, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav, .He]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 34 ∧ verseTotal .Hebrew v1_120 = 3550 := ⟨rfl, rfl⟩

/-- Leviticus 18:16 (Pym 28, 2612). -/
def v1_121 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 28 ∧ verseTotal .Hebrew v1_121 = 2612 := ⟨rfl, rfl⟩

/-- Leviticus 18:17 (Pym 60, 6259). -/
def v1_122 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .He],
    [.Vav, .Bet, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Alef, .Tav],
    [.Bet, .Tav],
    [.Bet, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav],
    [.Bet, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Lamed, .Gimel, .Lamed, .Vav, .Tav],
    [.Ayin, .Resh, .Vav, .Tav, .He],
    [.Shin, .Alef, .Resh, .He],
    [.He, .Nun, .He],
    [.Zayin, .Mem, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 60 ∧ verseTotal .Hebrew v1_122 = 6259 := ⟨rfl, rfl⟩

/-- Leviticus 18:18 (Pym 38, 3116). -/
def v1_123 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Lamed, .Tsadi, .Resh, .Resh],
    [.Lamed, .Gimel, .Lamed, .Vav, .Tav],
    [.Ayin, .Resh, .Vav, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Bet, .Het, .Yod, .Yod, .He]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 38 ∧ verseTotal .Hebrew v1_123 = 3116 := ⟨rfl, rfl⟩

/-- Leviticus 18:19 (Pym 31, 3137). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Alef, .Shin, .He],
    [.Bet, .Nun, .Dalet, .Tav],
    [.Tet, .Mem, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Bet],
    [.Lamed, .Gimel, .Lamed, .Vav, .Tav],
    [.Ayin, .Resh, .Vav, .Tav, .He]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 31 ∧ verseTotal .Hebrew v1_124 = 3137 := ⟨rfl, rfl⟩

/-- Leviticus 18:20 (Pym 32, 3300). -/
def v1_125 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Ayin, .Mem, .Yod, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Shin, .Kaf, .Bet, .Tav, .KafFinal],
    [.Lamed, .Zayin, .Resh, .Ayin],
    [.Lamed, .Tet, .Mem, .Alef, .He],
    [.Bet, .He]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 32 ∧ verseTotal .Hebrew v1_125 = 3300 := ⟨rfl, rfl⟩

/-- Leviticus 18:21 (Pym 44, 3060). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 44 ∧ verseTotal .Hebrew v1_126 = 3060 := ⟨rfl, rfl⟩

/-- Leviticus 18:22 (Pym 28, 2560). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Bet],
    [.Mem, .Shin, .Kaf, .Bet, .Yod],
    [.Alef, .Shin, .He],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 28 ∧ verseTotal .Hebrew v1_127 = 2560 := ⟨rfl, rfl⟩

/-- Leviticus 18:23 (Pym 54, 3655). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Shin, .Kaf, .Bet, .Tav, .KafFinal],
    [.Lamed, .Tet, .Mem, .Alef, .He],
    [.Bet, .He],
    [.Vav, .Alef, .Shin, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .He, .Mem, .He],
    [.Lamed, .Resh, .Bet, .Ayin, .He],
    [.Tav, .Bet, .Lamed],
    [.He, .Vav, .Alef]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 54 ∧ verseTotal .Hebrew v1_128 = 3655 := ⟨rfl, rfl⟩

/-- Leviticus 18:24 (Pym 47, 2043). -/
def v1_129 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Tet, .Mem, .Alef, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Nun, .Tet, .Mem, .Alef, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Shin, .Lamed, .Het],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 47 ∧ verseTotal .Hebrew v1_129 = 2043 := ⟨rfl, rfl⟩

/-- Leviticus 18:25 (Pym 37, 2720). -/
def v1_130 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tet, .Mem, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Pe, .Qof, .Dalet],
    [.Ayin, .Vav, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Tav, .Qof, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod, .He]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 37 ∧ verseTotal .Hebrew v1_130 = 2720 := ⟨rfl, rfl⟩

/-- Leviticus 18:26 (Pym 61, 6150). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.He, .Alef, .Zayin, .Resh, .Het],
    [.Vav, .He, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 61 ∧ verseTotal .Hebrew v1_131 = 6150 := ⟨rfl, rfl⟩

/-- Leviticus 18:27 (Pym 44, 3916). -/
def v1_132 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.He, .Alef, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Tet, .Mem, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 44 ∧ verseTotal .Hebrew v1_132 = 3916 := ⟨rfl, rfl⟩

/-- Leviticus 18:28 (Pym 46, 3606). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Yod, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Tet, .Mem, .Alef, .Kaf, .MemFinal],
    [.Alef, .Tav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Qof, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 46 ∧ verseTotal .Hebrew v1_133 = 3606 := ⟨rfl, rfl⟩

/-- Leviticus 18:29 (Pym 48, 4776). -/
def v1_134 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .Vav],
    [.He, .Nun, .Pe, .Shin, .Vav, .Tav],
    [.He, .Ayin, .Shin, .Tav],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .MemFinal]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 48 ∧ verseTotal .Hebrew v1_134 = 4776 := ⟨rfl, rfl⟩

/-- Leviticus 18:30 (Pym 71, 6952). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Het, .Qof, .Vav, .Tav],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tet, .Mem, .Alef, .Vav],
    [.Bet, .He, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 71 ∧ verseTotal .Hebrew v1_135 = 6952 := ⟨rfl, rfl⟩

/-- Leviticus 19:1 (Pym 18, 895). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 18 ∧ verseTotal .Hebrew v1_136 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 19:2 (Pym 55, 3595). -/
def v1_137 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 55 ∧ verseTotal .Hebrew v1_137 = 3595 := ⟨rfl, rfl⟩

/-- Leviticus 19:3 (Pym 42, 3658). -/
def v1_138 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Mem, .Vav],
    [.Vav, .Alef, .Bet, .Yod, .Vav],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tav, .Tav, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 42 ∧ verseTotal .Hebrew v1_138 = 3658 := ⟨rfl, rfl⟩

/-- Leviticus 19:4 (Pym 46, 1991). -/
def v1_139 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Pe, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Mem, .Samekh, .Kaf, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 46 ∧ verseTotal .Hebrew v1_139 = 1991 := ⟨rfl, rfl⟩

/-- Leviticus 19:5 (Pym 33, 1810). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Zayin, .Bet, .Het, .Vav],
    [.Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Tsadi, .Nun, .Kaf, .MemFinal],
    [.Tav, .Zayin, .Bet, .Het, .He, .Vav]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 33 ∧ verseTotal .Hebrew v1_140 = 1810 := ⟨rfl, rfl⟩

/-- Leviticus 19:6 (Pym 43, 3235). -/
def v1_141 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Zayin, .Bet, .Het, .Kaf, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Bet, .Alef, .Shin],
    [.Yod, .Shin, .Resh, .PeFinal]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 43 ∧ verseTotal .Hebrew v1_141 = 3235 := ⟨rfl, rfl⟩

/-- Leviticus 19:7 (Pym 34, 1344). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Alef, .Kaf, .Lamed],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Pe, .Gimel, .Vav, .Lamed],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Tsadi, .He]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 34 ∧ verseTotal .Hebrew v1_142 = 1344 := ⟨rfl, rfl⟩

/-- Leviticus 19:8 (Pym 46, 2743). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Yod, .Vav],
    [.Ayin, .Vav, .Nun, .Vav],
    [.Yod, .Shin, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Het, .Lamed, .Lamed],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Mem, .Yod, .He]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 46 ∧ verseTotal .Hebrew v1_143 = 2743 := ⟨rfl, rfl⟩

/-- Leviticus 19:9 (Pym 49, 4456). -/
def v1_144 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Tsadi, .Resh, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Lamed, .He],
    [.Pe, .Alef, .Tav],
    [.Shin, .Dalet, .KafFinal],
    [.Lamed, .Qof, .Tsadi, .Resh],
    [.Vav, .Lamed, .Qof, .Tet],
    [.Qof, .Tsadi, .Yod, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Qof, .Tet]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 49 ∧ verseTotal .Hebrew v1_144 = 4456 := ⟨rfl, rfl⟩

/-- Leviticus 19:10 (Pym 54, 3510). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Resh, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Vav, .Lamed, .Lamed],
    [.Vav, .Pe, .Resh, .Tet],
    [.Kaf, .Resh, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Qof, .Tet],
    [.Lamed, .Ayin, .Nun, .Yod],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 54 ∧ verseTotal .Hebrew v1_145 = 3510 := ⟨rfl, rfl⟩

/-- Leviticus 19:11 (Pym 32, 3145). -/
def v1_146 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Nun, .Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Het, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Qof, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Mem, .Yod, .Tav, .Vav]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 32 ∧ verseTotal .Hebrew v1_146 = 3145 := ⟨rfl, rfl⟩

/-- Leviticus 19:12 (Pym 37, 3165). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Ayin, .Vav],
    [.Bet, .Shin, .Mem, .Yod],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Vav, .Het, .Lamed, .Lamed, .Tav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 37 ∧ verseTotal .Hebrew v1_147 = 3165 := ⟨rfl, rfl⟩

/-- Leviticus 19:13 (Pym 40, 4497). -/
def v1_148 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Qof],
    [.Alef, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Gimel, .Zayin, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Yod, .NunFinal],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Shin, .Kaf, .Yod, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 40 ∧ verseTotal .Hebrew v1_148 = 4497 := ⟨rfl, rfl⟩

/-- Leviticus 19:14 (Pym 44, 3632). -/
def v1_149 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Qof, .Lamed, .Lamed],
    [.Het, .Resh, .Shin],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Mem, .Kaf, .Shin, .Lamed],
    [.Vav, .Yod, .Resh, .Alef, .Tav],
    [.Mem, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 44 ∧ verseTotal .Hebrew v1_149 = 3632 := ⟨rfl, rfl⟩

/-- Leviticus 19:15 (Pym 51, 4604). -/
def v1_150 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Ayin, .Vav, .Lamed],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Alef],
    [.Pe, .Nun, .Yod],
    [.Dalet, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Dalet, .Resh],
    [.Pe, .Nun, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Tsadi, .Dalet, .Qof],
    [.Tav, .Shin, .Pe, .Tet],
    [.Ayin, .Mem, .Yod, .Tav, .KafFinal]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 51 ∧ verseTotal .Hebrew v1_150 = 4604 := ⟨rfl, rfl⟩

/-- Leviticus 19:16 (Pym 34, 1949). -/
def v1_151 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Lamed, .KafFinal],
    [.Resh, .Kaf, .Yod, .Lamed],
    [.Bet, .Ayin, .Mem, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Dalet, .MemFinal],
    [.Resh, .Ayin, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 34 ∧ verseTotal .Hebrew v1_151 = 1949 := ⟨rfl, rfl⟩

/-- Leviticus 19:17 (Pym 46, 3574). -/
def v1_152 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.He, .Vav, .Kaf, .Het],
    [.Tav, .Vav, .Kaf, .Yod, .Het],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod, .Tav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Tet, .Alef]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 46 ∧ verseTotal .Hebrew v1_152 = 3574 := ⟨rfl, rfl⟩

/-- Leviticus 19:18 (Pym 39, 2717). -/
def v1_153 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Qof, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tet, .Resh],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Alef, .He, .Bet, .Tav],
    [.Lamed, .Resh, .Ayin, .KafFinal],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 39 ∧ verseTotal .Hebrew v1_153 = 2717 := ⟨rfl, rfl⟩

/-- Leviticus 19:19 (Pym 66, 5107). -/
def v1_154 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Bet, .He, .Mem, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Bet, .Yod, .Ayin],
    [.Kaf, .Lamed, .Alef, .Yod, .MemFinal],
    [.Shin, .Dalet, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Kaf, .Lamed, .Alef, .Yod, .MemFinal],
    [.Vav, .Bet, .Gimel, .Dalet],
    [.Kaf, .Lamed, .Alef, .Yod, .MemFinal],
    [.Shin, .Ayin, .Tet, .Nun, .Zayin],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 66 ∧ verseTotal .Hebrew v1_154 = 5107 := ⟨rfl, rfl⟩

/-- Leviticus 19:20 (Pym 87, 7580). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Alef, .Shin, .He],
    [.Shin, .Kaf, .Bet, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Pe, .Het, .He],
    [.Nun, .Het, .Resh, .Pe, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Vav, .He, .Pe, .Dalet, .He],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Dalet, .Tav, .He],
    [.Alef, .Vav],
    [.Het, .Pe, .Shin, .He],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He],
    [.Bet, .Qof, .Resh, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Het, .Pe, .Shin, .He]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 87 ∧ verseTotal .Hebrew v1_155 = 7580 := ⟨rfl, rfl⟩

/-- Leviticus 19:21 (Pym 34, 1885). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Shin, .MemFinal]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 34 ∧ verseTotal .Hebrew v1_156 = 1885 := ⟨rfl, rfl⟩

/-- Leviticus 19:22 (Pym 60, 3303). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Alef, .Yod, .Lamed],
    [.He, .Alef, .Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Vav, .Nun, .Samekh, .Lamed, .Het],
    [.Lamed, .Vav],
    [.Mem, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 60 ∧ verseTotal .Hebrew v1_157 = 3303 := ⟨rfl, rfl⟩

/-- Leviticus 19:23 (Pym 69, 5389). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Tet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Vav, .Ayin, .Resh, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Resh, .Lamed, .Tav, .Vav],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod, .Vav],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 69 ∧ verseTotal .Hebrew v1_158 = 5389 := ⟨rfl, rfl⟩

/-- Leviticus 19:24 (Pym 35, 2007). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Pe, .Resh, .Yod, .Vav],
    [.Qof, .Dalet, .Shin],
    [.He, .Lamed, .Vav, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 35 ∧ verseTotal .Hebrew v1_159 = 2007 := ⟨rfl, rfl⟩

/-- Leviticus 19:25 (Pym 50, 3569). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Het, .Mem, .Yod, .Shin, .Tav],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod, .Vav],
    [.Lamed, .He, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 50 ∧ verseTotal .Hebrew v1_160 = 3569 := ⟨rfl, rfl⟩

/-- Leviticus 19:26 (Pym 28, 2051). -/
def v1_161 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Het, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Vav, .Nun, .Nun, .Vav]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 28 ∧ verseTotal .Hebrew v1_161 = 2051 := ⟨rfl, rfl⟩

/-- Leviticus 19:27 (Pym 31, 3873). -/
def v1_162 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Qof, .Pe, .Vav],
    [.Pe, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Zayin, .Qof, .Nun, .KafFinal]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 31 ∧ verseTotal .Hebrew v1_162 = 3873 := ⟨rfl, rfl⟩

/-- Leviticus 19:28 (Pym 45, 4630). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .Tet],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Vav],
    [.Bet, .Bet, .Shin, .Resh, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Tav, .Bet, .Tav],
    [.Qof, .Ayin, .Qof, .Ayin],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Vav],
    [.Bet, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 45 ∧ verseTotal .Hebrew v1_163 = 4630 := ⟨rfl, rfl⟩

/-- Leviticus 19:29 (Pym 41, 3050). -/
def v1_164 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Het, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Tav, .KafFinal],
    [.Lamed, .He, .Zayin, .Nun, .Vav, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Zayin, .Nun, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Alef, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Zayin, .Mem, .He]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 41 ∧ verseTotal .Hebrew v1_164 = 3050 := ⟨rfl, rfl⟩

/-- Leviticus 19:30 (Pym 30, 3623). -/
def v1_165 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Tav, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 30 ∧ verseTotal .Hebrew v1_165 = 3623 := ⟨rfl, rfl⟩

/-- Leviticus 19:31 (Pym 50, 2396). -/
def v1_166 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Pe, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Bet, .Tav],
    [.Vav, .Alef, .Lamed],
    [.He, .Yod, .Dalet, .Ayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Qof, .Shin, .Vav],
    [.Lamed, .Tet, .Mem, .Alef, .He],
    [.Bet, .He, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 50 ∧ verseTotal .Hebrew v1_166 = 2396 := ⟨rfl, rfl⟩

/-- Leviticus 19:32 (Pym 41, 2765). -/
def v1_167 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Yod, .Bet, .He],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Vav, .He, .Dalet, .Resh, .Tav],
    [.Pe, .Nun, .Yod],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Yod, .Resh, .Alef, .Tav],
    [.Mem, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 41 ∧ verseTotal .Hebrew v1_167 = 2765 := ⟨rfl, rfl⟩

/-- Leviticus 19:33 (Pym 27, 2132). -/
def v1_168 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Gimel, .Resh],
    [.Bet, .Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Nun, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 27 ∧ verseTotal .Hebrew v1_168 = 2132 := ⟨rfl, rfl⟩

/-- Leviticus 19:34 (Pym 69, 3483). -/
def v1_169 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Zayin, .Resh, .Het],
    [.Mem, .Kaf, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .He, .Bet, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Kaf, .Yod],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 69 ∧ verseTotal .Hebrew v1_169 = 3483 := ⟨rfl, rfl⟩

/-- Leviticus 19:35 (Pym 30, 2426). -/
def v1_170 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Ayin, .Vav, .Lamed],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Bet, .Mem, .Dalet, .He],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Vav, .Bet, .Mem, .Shin, .Vav, .Resh, .He]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 30 ∧ verseTotal .Hebrew v1_170 = 2426 := ⟨rfl, rfl⟩

/-- Leviticus 19:36 (Pym 71, 4007). -/
def v1_171 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Alef, .Bet, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Alef, .Yod, .Pe, .Tav],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .He, .Yod, .NunFinal],
    [.Tsadi, .Dalet, .Qof],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 71 ∧ verseTotal .Hebrew v1_171 = 4007 := ⟨rfl, rfl⟩

/-- Leviticus 19:37 (Pym 40, 4205). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Qof, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 40 ∧ verseTotal .Hebrew v1_172 = 4205 := ⟨rfl, rfl⟩

/-- Leviticus 20:1 (Pym 18, 895). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 18 ∧ verseTotal .Hebrew v1_173 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 20:2 (Pym 83, 6632). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .NunFinal],
    [.He, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Zayin, .Resh, .Ayin, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Resh, .Gimel, .Mem, .He, .Vav],
    [.Bet, .Alef, .Bet, .NunFinal]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 83 ∧ verseTotal .Hebrew v1_174 = 6632 := ⟨rfl, rfl⟩

/-- Leviticus 20:3 (Pym 77, 6222). -/
def v1_175 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Bet, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Zayin, .Resh, .Ayin, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tet, .Mem, .Alef],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Vav, .Lamed, .Het, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 77 ∧ verseTotal .Hebrew v1_175 = 6222 := ⟨rfl, rfl⟩

/-- Leviticus 20:4 (Pym 62, 4358). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.He, .Ayin, .Lamed, .MemFinal],
    [.Yod, .Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Tav, .Tav, .Vav],
    [.Mem, .Zayin, .Resh, .Ayin, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Mem, .Yod, .Tav],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 62 ∧ verseTotal .Hebrew v1_176 = 4358 := ⟨rfl, rfl⟩

/-- Leviticus 20:5 (Pym 73, 5671). -/
def v1_177 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Bet, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Bet, .Mem, .Shin, .Pe, .Het, .Tav, .Vav],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Zayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Lamed, .Zayin, .Nun, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .MemFinal]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 73 ∧ verseTotal .Hebrew v1_177 = 5671 := ⟨rfl, rfl⟩

/-- Leviticus 20:6 (Pym 73, 6261). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Pe, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Bet, .Tav],
    [.Vav, .Alef, .Lamed],
    [.He, .Yod, .Dalet, .Ayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Zayin, .Nun, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Bet, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 73 ∧ verseTotal .Hebrew v1_178 = 6261 := ⟨rfl, rfl⟩

/-- Leviticus 20:7 (Pym 34, 2403). -/
def v1_179 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Qof, .Dalet, .Shin, .Tav, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 34 ∧ verseTotal .Hebrew v1_179 = 2403 := ⟨rfl, rfl⟩

/-- Leviticus 20:8 (Pym 34, 3763). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin, .Kaf, .MemFinal]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 34 ∧ verseTotal .Hebrew v1_180 = 3763 := ⟨rfl, rfl⟩

/-- Leviticus 20:9 (Pym 51, 3399). -/
def v1_181 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .Vav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Qof, .Lamed, .Lamed],
    [.Dalet, .Mem, .Yod, .Vav],
    [.Bet, .Vav]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 51 ∧ verseTotal .Hebrew v1_181 = 3399 := ⟨rfl, rfl⟩

/-- Leviticus 20:10 (Pym 52, 5977). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Alef, .PeFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Alef, .PeFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.He, .Nun, .Alef, .PeFinal],
    [.Vav, .He, .Nun, .Alef, .Pe, .Tav]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 52 ∧ verseTotal .Hebrew v1_182 = 5977 := ⟨rfl, rfl⟩

/-- Leviticus 20:11 (Pym 51, 4458). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Gimel, .Lamed, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Dalet, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .MemFinal]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 51 ∧ verseTotal .Hebrew v1_183 = 4458 := ⟨rfl, rfl⟩

/-- Leviticus 20:12 (Pym 43, 4269). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Tav, .Bet, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Dalet, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .MemFinal]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 43 ∧ verseTotal .Hebrew v1_184 = 4269 := ⟨rfl, rfl⟩

/-- Leviticus 20:13 (Pym 52, 4769). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Shin, .Kaf, .Bet, .Yod],
    [.Alef, .Shin, .He],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Ayin, .Shin, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Dalet, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .MemFinal]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 52 ∧ verseTotal .Hebrew v1_185 = 4769 := ⟨rfl, rfl⟩

/-- Leviticus 20:14 (Pym 59, 4925). -/
def v1_186 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .He],
    [.Zayin, .Mem, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Alef, .Shin],
    [.Yod, .Shin, .Resh, .Pe, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav, .He, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Zayin, .Mem, .He],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 59 ∧ verseTotal .Hebrew v1_186 = 4925 := ⟨rfl, rfl⟩

/-- Leviticus 20:15 (Pym 40, 4040). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Shin, .Kaf, .Bet, .Tav, .Vav],
    [.Bet, .Bet, .He, .Mem, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .He, .Mem, .He],
    [.Tav, .He, .Resh, .Gimel, .Vav]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 40 ∧ verseTotal .Hebrew v1_187 = 4040 := ⟨rfl, rfl⟩

/-- Leviticus 20:16 (Pym 61, 5200). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Lamed, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Resh, .Gimel, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .He, .Mem, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Dalet, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .MemFinal]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 61 ∧ verseTotal .Hebrew v1_188 = 5200 := ⟨rfl, rfl⟩

/-- Leviticus 20:17 (Pym 96, 8354). -/
def v1_189 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Het, .Tav, .Vav],
    [.Bet, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Vav],
    [.Bet, .Tav],
    [.Alef, .Mem, .Vav],
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Vav, .Tav, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Tav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Vav, .Tav, .Vav],
    [.Het, .Samekh, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .MemFinal],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Tav, .Vav],
    [.Gimel, .Lamed, .He],
    [.Ayin, .Vav, .Nun, .Vav],
    [.Yod, .Shin, .Alef]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 96 ∧ verseTotal .Hebrew v1_189 = 8354 := ⟨rfl, rfl⟩

/-- Leviticus 20:18 (Pym 76, 6869). -/
def v1_190 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Alef, .Shin, .He],
    [.Dalet, .Vav, .He],
    [.Vav, .Gimel, .Lamed, .He],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Vav, .Tav, .He],
    [.Alef, .Tav],
    [.Mem, .Qof, .Resh, .He],
    [.He, .Ayin, .Resh, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Gimel, .Lamed, .Tav, .He],
    [.Alef, .Tav],
    [.Mem, .Qof, .Vav, .Resh],
    [.Dalet, .Mem, .Yod, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .MemFinal]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 76 ∧ verseTotal .Hebrew v1_190 = 6869 := ⟨rfl, rfl⟩

/-- Leviticus 20:19 (Pym 47, 3782). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Vav, .Tav],
    [.Alef, .Mem, .KafFinal],
    [.Vav, .Alef, .Het, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Vav],
    [.He, .Ayin, .Resh, .He],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 47 ∧ verseTotal .Hebrew v1_191 = 3782 := ⟨rfl, rfl⟩

/-- Leviticus 20:20 (Pym 45, 4054). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Dalet, .Dalet, .Tav, .Vav],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Dalet, .Dalet, .Vav],
    [.Gimel, .Lamed, .He],
    [.Het, .Tet, .Alef, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Ayin, .Resh, .Yod, .Resh, .Yod, .MemFinal],
    [.Yod, .Mem, .Tav, .Vav]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 45 ∧ verseTotal .Hebrew v1_192 = 4054 := ⟨rfl, rfl⟩

/-- Leviticus 20:21 (Pym 46, 3434). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Nun, .Dalet, .He],
    [.He, .Vav, .Alef],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Yod, .Resh, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 46 ∧ verseTotal .Hebrew v1_193 = 3434 := ⟨rfl, rfl⟩

/-- Leviticus 20:22 (Pym 71, 7583). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Qof, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .He]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 71 ∧ verseTotal .Hebrew v1_194 = 7583 := ⟨rfl, rfl⟩

/-- Leviticus 20:23 (Pym 49, 3339). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Bet, .Het, .Qof, .Tav],
    [.He, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Shin, .Lamed, .Het],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Alef, .Qof, .TsadiFinal],
    [.Bet, .MemFinal]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 49 ∧ verseTotal .Hebrew v1_195 = 3339 := ⟨rfl, rfl⟩

/-- Leviticus 20:24 (Pym 87, 7492). -/
def v1_196 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Tav, .Nun, .Nun, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Dalet, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 87 ∧ verseTotal .Hebrew v1_196 = 7492 := ⟨rfl, rfl⟩

/-- Leviticus 20:25 (Pym 100, 6571). -/
def v1_197 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Dalet, .Lamed, .Tav, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.He, .Tet, .He, .Resh, .He],
    [.Lamed, .Tet, .Mem, .Alef, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Vav, .PeFinal],
    [.He, .Tet, .Mem, .Alef],
    [.Lamed, .Tet, .He, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Qof, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Bet, .He, .Mem, .He],
    [.Vav, .Bet, .Ayin, .Vav, .PeFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Mem, .Shin],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Dalet, .Lamed, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Tet, .Mem, .Alef]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 100 ∧ verseTotal .Hebrew v1_197 = 6571 := ⟨rfl, rfl⟩

/-- Leviticus 20:26 (Pym 49, 2742). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Bet, .Dalet, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Yod]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 49 ∧ verseTotal .Hebrew v1_198 = 2742 := ⟨rfl, rfl⟩

/-- Leviticus 20:27 (Pym 55, 2701). -/
def v1_199 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .He, .MemFinal],
    [.Alef, .Vav, .Bet],
    [.Alef, .Vav],
    [.Yod, .Dalet, .Ayin, .Nun, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Bet, .Alef, .Bet, .NunFinal],
    [.Yod, .Resh, .Gimel, .Mem, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Dalet, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .MemFinal]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 55 ∧ verseTotal .Hebrew v1_199 = 2701 := ⟨rfl, rfl⟩

/-- Leviticus 21:1 (Pym 56, 2781). -/
def v1_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Tet, .Mem, .Alef],
    [.Bet, .Ayin, .Mem, .Yod, .Vav]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 56 ∧ verseTotal .Hebrew v1_200 = 2781 := ⟨rfl, rfl⟩

/-- Leviticus 21:2 (Pym 43, 1693). -/
def v1_201 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Shin, .Alef, .Resh, .Vav],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Vav],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Bet, .Nun, .Vav],
    [.Vav, .Lamed, .Bet, .Tav, .Vav],
    [.Vav, .Lamed, .Alef, .Het, .Yod, .Vav]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 43 ∧ verseTotal .Hebrew v1_201 = 1693 := ⟨rfl, rfl⟩

/-- Leviticus 21:3 (Pym 41, 2652). -/
def v1_202 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Het, .Tav, .Vav],
    [.He, .Bet, .Tav, .Vav, .Lamed, .He],
    [.He, .Qof, .Resh, .Vav, .Bet, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Lamed, .He],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 41 ∧ verseTotal .Hebrew v1_202 = 2652 := ⟨rfl, rfl⟩

/-- Leviticus 21:4 (Pym 19, 400). -/
def v1_203 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Tet, .Mem, .Alef],
    [.Bet, .Ayin, .Lamed],
    [.Bet, .Ayin, .Mem, .Yod, .Vav],
    [.Lamed, .He, .Het, .Lamed, .Vav]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 19 ∧ verseTotal .Hebrew v1_203 = 400 := ⟨rfl, rfl⟩

/-- Leviticus 21:5 (Pym 48, 3997). -/
def v1_204 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Het, .He],
    [.Qof, .Resh, .Het, .He],
    [.Bet, .Resh, .Alef, .Shin, .MemFinal],
    [.Vav, .Pe, .Alef, .Tav],
    [.Zayin, .Qof, .Nun, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Lamed, .Het, .Vav],
    [.Vav, .Bet, .Bet, .Shin, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Resh, .Tet, .Vav],
    [.Shin, .Resh, .Tet, .Tav]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 48 ∧ verseTotal .Hebrew v1_204 = 3997 := ⟨rfl, rfl⟩

/-- Leviticus 21:6 (Pym 67, 2963). -/
def v1_205 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Lamed, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.He, .MemFinal],
    [.Mem, .Qof, .Resh, .Yod, .Bet, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Qof, .Dalet, .Shin]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 67 ∧ verseTotal .Hebrew v1_205 = 2963 := ⟨rfl, rfl⟩

/-- Leviticus 21:7 (Pym 51, 2467). -/
def v1_206 : VerseOf .Hebrew := [
    [.Alef, .Shin, .He],
    [.Zayin, .Nun, .He],
    [.Vav, .Het, .Lamed, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Het, .Vav],
    [.Vav, .Alef, .Shin, .He],
    [.Gimel, .Resh, .Vav, .Shin, .He],
    [.Mem, .Alef, .Yod, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Het, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 51 ∧ verseTotal .Hebrew v1_206 = 2467 := ⟨rfl, rfl⟩

/-- Leviticus 21:8 (Pym 54, 3270). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .Shin, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Qof, .Resh, .Yod, .Bet],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin, .Kaf, .MemFinal]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 54 ∧ verseTotal .Hebrew v1_207 = 3270 := ⟨rfl, rfl⟩

/-- Leviticus 21:9 (Pym 40, 3981). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav],
    [.Alef, .Yod, .Shin],
    [.Kaf, .He, .NunFinal],
    [.Kaf, .Yod],
    [.Tav, .Het, .Lamed],
    [.Lamed, .Zayin, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.He, .Yod, .Alef],
    [.Mem, .Het, .Lamed, .Lamed, .Tav],
    [.Bet, .Alef, .Shin],
    [.Tav, .Shin, .Resh, .PeFinal]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 40 ∧ verseTotal .Hebrew v1_208 = 3981 := ⟨rfl, rfl⟩

/-- Leviticus 21:10 (Pym 81, 5277). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Het, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Tsadi, .Qof],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Lamed, .Lamed, .Bet, .Shin],
    [.Alef, .Tav],
    [.He, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Resh, .Ayin],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Resh, .MemFinal]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 81 ∧ verseTotal .Hebrew v1_209 = 5277 := ⟨rfl, rfl⟩

/-- Leviticus 21:11 (Pym 32, 1693). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .Tav],
    [.Mem, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tet, .Mem, .Alef]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 32 ∧ verseTotal .Hebrew v1_210 = 1693 := ⟨rfl, rfl⟩

/-- Leviticus 21:12 (Pym 59, 3369). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Zayin, .Resh],
    [.Shin, .Mem, .NunFinal],
    [.Mem, .Shin, .Het, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 59 ∧ verseTotal .Hebrew v1_211 = 3369 := ⟨rfl, rfl⟩

/-- Leviticus 21:13 (Pym 17, 897). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Shin, .He],
    [.Bet, .Bet, .Tav, .Vav, .Lamed, .Yod, .He],
    [.Yod, .Qof, .Het]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 17 ∧ verseTotal .Hebrew v1_212 = 897 := ⟨rfl, rfl⟩

/-- Leviticus 21:14 (Pym 49, 2477). -/
def v1_213 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Gimel, .Resh, .Vav, .Shin, .He],
    [.Vav, .Het, .Lamed, .Lamed, .He],
    [.Zayin, .Nun, .He],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Het],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Mem, .Ayin, .Mem, .Yod, .Vav],
    [.Yod, .Qof, .Het],
    [.Alef, .Shin, .He]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 49 ∧ verseTotal .Hebrew v1_213 = 2477 := ⟨rfl, rfl⟩

/-- Leviticus 21:15 (Pym 30, 1093). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Lamed, .Lamed],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Bet, .Ayin, .Mem, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin, .Vav]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 30 ∧ verseTotal .Hebrew v1_214 = 1093 := ⟨rfl, rfl⟩

/-- Leviticus 21:16 (Pym 18, 895). -/
def v1_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 18 ∧ verseTotal .Hebrew v1_215 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 21:17 (Pym 58, 3531). -/
def v1_216 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Mem, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav],
    [.Mem, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Bet],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 58 ∧ verseTotal .Hebrew v1_216 = 3531 := ⟨rfl, rfl⟩

/-- Leviticus 21:18 (Pym 43, 2909). -/
def v1_217 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Mem, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Bet],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Pe, .Samekh, .Het],
    [.Alef, .Vav],
    [.Het, .Resh, .MemFinal],
    [.Alef, .Vav],
    [.Shin, .Resh, .Vav, .Ayin]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 43 ∧ verseTotal .Hebrew v1_217 = 2909 := ⟨rfl, rfl⟩

/-- Leviticus 21:19 (Pym 27, 2115). -/
def v1_218 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav],
    [.Shin, .Bet, .Resh],
    [.Resh, .Gimel, .Lamed],
    [.Alef, .Vav],
    [.Shin, .Bet, .Resh],
    [.Yod, .Dalet]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 27 ∧ verseTotal .Hebrew v1_218 = 2115 := ⟨rfl, rfl⟩

/-- Leviticus 21:20 (Pym 40, 2101). -/
def v1_219 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Gimel, .Bet, .NunFinal],
    [.Alef, .Vav],
    [.Dalet, .Qof],
    [.Alef, .Vav],
    [.Tav, .Bet, .Lamed, .Lamed],
    [.Bet, .Ayin, .Yod, .Nun, .Vav],
    [.Alef, .Vav],
    [.Gimel, .Resh, .Bet],
    [.Alef, .Vav],
    [.Yod, .Lamed, .Pe, .Tav],
    [.Alef, .Vav],
    [.Mem, .Resh, .Vav, .Het],
    [.Alef, .Shin, .KafFinal]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 40 ∧ verseTotal .Hebrew v1_219 = 2101 := ⟨rfl, rfl⟩

/-- Leviticus 21:21 (Pym 71, 4354). -/
def v1_220 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Mem, .Vav, .MemFinal],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Shin],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .MemFinal],
    [.Bet, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Shin],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 71 ∧ verseTotal .Hebrew v1_220 = 4354 := ⟨rfl, rfl⟩

/-- Leviticus 21:22 (Pym 32, 1659). -/
def v1_221 : VerseOf .Hebrew := [
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 32 ∧ verseTotal .Hebrew v1_221 = 1659 := ⟨rfl, rfl⟩

/-- Leviticus 21:23 (Pym 62, 2939). -/
def v1_222 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Pe, .Resh, .Kaf, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Vav, .Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Shin],
    [.Kaf, .Yod],
    [.Mem, .Vav, .MemFinal],
    [.Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin, .MemFinal]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 62 ∧ verseTotal .Hebrew v1_222 = 2939 := ⟨rfl, rfl⟩

/-- Leviticus 21:24 (Pym 34, 1649). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 34 ∧ verseTotal .Hebrew v1_223 = 1649 := ⟨rfl, rfl⟩

/-- Leviticus 22:1 (Pym 18, 895). -/
def v1_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 18 ∧ verseTotal .Hebrew v1_224 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 22:2 (Pym 71, 4377). -/
def v1_225 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Nun, .Zayin, .Resh, .Vav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Mem, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 71 ∧ verseTotal .Hebrew v1_225 = 4377 := ⟨rfl, rfl⟩

/-- Leviticus 22:3 (Pym 100, 6710). -/
def v1_226 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Bet],
    [.Mem, .Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Dalet, .Yod, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Tet, .Mem, .Alef, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 100 ∧ verseTotal .Hebrew v1_226 = 6710 := ⟨rfl, rfl⟩

/-- Leviticus 22:4 (Pym 83, 6053). -/
def v1_227 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Tsadi, .Resh, .Vav, .Ayin],
    [.Alef, .Vav],
    [.Zayin, .Bet],
    [.Bet, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tet, .He, .Resh],
    [.Vav, .He, .Nun, .Gimel, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Tet, .Mem, .Alef],
    [.Nun, .Pe, .Shin],
    [.Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tsadi, .Alef],
    [.Mem, .Mem, .Nun, .Vav],
    [.Shin, .Kaf, .Bet, .Tav],
    [.Zayin, .Resh, .Ayin]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 83 ∧ verseTotal .Hebrew v1_227 = 6053 := ⟨rfl, rfl⟩

/-- Leviticus 22:5 (Pym 49, 3328). -/
def v1_228 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tet, .Mem, .Alef],
    [.Lamed, .Vav],
    [.Alef, .Vav],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tet, .Mem, .Alef],
    [.Lamed, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Tet, .Mem, .Alef, .Tav, .Vav]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 49 ∧ verseTotal .Hebrew v1_228 = 3328 := ⟨rfl, rfl⟩

/-- Leviticus 22:6 (Pym 52, 3440). -/
def v1_229 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Vav, .Tet, .Mem, .Alef, .He],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Resh, .Het, .TsadiFinal],
    [.Bet, .Shin, .Resh, .Vav],
    [.Bet, .Mem, .Yod, .MemFinal]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 52 ∧ verseTotal .Hebrew v1_229 = 3440 := ⟨rfl, rfl⟩

/-- Leviticus 22:7 (Pym 36, 1825). -/
def v1_230 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Tet, .He, .Resh],
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Het, .Mem, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 36 ∧ verseTotal .Hebrew v1_230 = 1825 := ⟨rfl, rfl⟩

/-- Leviticus 22:8 (Pym 29, 658). -/
def v1_231 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Lamed, .He],
    [.Vav, .Tet, .Resh, .Pe, .He],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Tet, .Mem, .Alef, .He],
    [.Bet, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 29 ∧ verseTotal .Hebrew v1_231 = 658 := ⟨rfl, rfl⟩

/-- Leviticus 22:9 (Pym 53, 3581). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Tet, .Alef],
    [.Vav, .Mem, .Tav, .Vav],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Het, .Lamed, .Lamed, .He, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin, .MemFinal]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 53 ∧ verseTotal .Hebrew v1_232 = 3581 := ⟨rfl, rfl⟩

/-- Leviticus 22:10 (Pym 35, 2574). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin],
    [.Tav, .Vav, .Shin, .Bet],
    [.Kaf, .He, .NunFinal],
    [.Vav, .Shin, .Kaf, .Yod, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 35 ∧ verseTotal .Hebrew v1_233 = 2574 := ⟨rfl, rfl⟩

/-- Leviticus 22:11 (Pym 51, 1839). -/
def v1_234 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .He, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Qof, .Nun, .He],
    [.Nun, .Pe, .Shin],
    [.Qof, .Nun, .Yod, .NunFinal],
    [.Kaf, .Samekh, .Pe, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Vav],
    [.Vav, .Yod, .Lamed, .Yod, .Dalet],
    [.Bet, .Yod, .Tav, .Vav],
    [.He, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Lamed, .Het, .Mem, .Vav]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 51 ∧ verseTotal .Hebrew v1_234 = 1839 := ⟨rfl, rfl⟩

/-- Leviticus 22:12 (Pym 39, 3482). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav],
    [.Kaf, .He, .NunFinal],
    [.Kaf, .Yod],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Zayin, .Resh],
    [.He, .Vav, .Alef],
    [.Bet, .Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 39 ∧ verseTotal .Hebrew v1_235 = 3482 := ⟨rfl, rfl⟩

/-- Leviticus 22:13 (Pym 77, 4043). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav],
    [.Kaf, .He, .NunFinal],
    [.Kaf, .Yod],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Gimel, .Resh, .Vav, .Shin, .He],
    [.Vav, .Zayin, .Resh, .Ayin],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Vav, .Shin, .Bet, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Kaf, .Nun, .Ayin, .Vav, .Resh, .Yod, .He],
    [.Mem, .Lamed, .Het, .MemFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Vav]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 77 ∧ verseTotal .Hebrew v1_236 = 4043 := ⟨rfl, rfl⟩

/-- Leviticus 22:14 (Pym 46, 3582). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Shin, .Gimel, .Gimel, .He],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Het, .Mem, .Shin, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 46 ∧ verseTotal .Hebrew v1_237 = 3582 := ⟨rfl, rfl⟩

/-- Leviticus 22:15 (Pym 37, 2763). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Yod, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 37 ∧ verseTotal .Hebrew v1_238 = 2763 := ⟨rfl, rfl⟩

/-- Leviticus 22:16 (Pym 44, 2801). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Yod, .Alef, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Shin, .Mem, .He],
    [.Bet, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin, .MemFinal]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 44 ∧ verseTotal .Hebrew v1_239 = 2801 := ⟨rfl, rfl⟩

/-- Leviticus 22:17 (Pym 18, 895). -/
def v1_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 18 ∧ verseTotal .Hebrew v1_240 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 22:18 (Pym 115, 7651). -/
def v1_241 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .NunFinal],
    [.He, .Gimel, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Qof, .Resh, .Bet, .Nun, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Nun, .Dalet, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Nun, .Dalet, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 115 ∧ verseTotal .Hebrew v1_241 = 7651 := ⟨rfl, rfl⟩

/-- Leviticus 22:19 (Pym 29, 1960). -/
def v1_242 : VerseOf .Hebrew := [
    [.Lamed, .Resh, .Tsadi, .Nun, .Kaf, .MemFinal],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Kaf, .Shin, .Bet, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Zayin, .Yod, .MemFinal]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 29 ∧ verseTotal .Hebrew v1_242 = 1960 := ⟨rfl, rfl⟩

/-- Leviticus 22:20 (Pym 34, 1951). -/
def v1_243 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Mem, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 34 ∧ verseTotal .Hebrew v1_243 = 1951 := ⟨rfl, rfl⟩

/-- Leviticus 22:21 (Pym 74, 3210). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Lamed, .Alef],
    [.Nun, .Dalet, .Resh],
    [.Alef, .Vav],
    [.Lamed, .Nun, .Dalet, .Bet, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Alef, .Vav],
    [.Bet, .Tsadi, .Alef, .NunFinal],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.Mem, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 74 ∧ verseTotal .Hebrew v1_244 = 3210 := ⟨rfl, rfl⟩

/-- Leviticus 22:22 (Pym 74, 5033). -/
def v1_245 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .Tav],
    [.Alef, .Vav],
    [.Shin, .Bet, .Vav, .Resh],
    [.Alef, .Vav],
    [.Het, .Resh, .Vav, .TsadiFinal],
    [.Alef, .Vav],
    [.Yod, .Bet, .Lamed, .Tav],
    [.Alef, .Vav],
    [.Gimel, .Resh, .Bet],
    [.Alef, .Vav],
    [.Yod, .Lamed, .Pe, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Shin, .He],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Vav],
    [.Mem, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 74 ∧ verseTotal .Hebrew v1_245 = 5033 := ⟨rfl, rfl⟩

/-- Leviticus 22:23 (Pym 38, 3419). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Vav, .Resh],
    [.Vav, .Shin, .He],
    [.Shin, .Resh, .Vav, .Ayin],
    [.Vav, .Qof, .Lamed, .Vav, .Tet],
    [.Nun, .Dalet, .Bet, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Lamed, .Nun, .Dalet, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Tsadi, .He]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 38 ∧ verseTotal .Hebrew v1_246 = 3419 := ⟨rfl, rfl⟩

/-- Leviticus 22:24 (Pym 46, 4139). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Vav, .KafFinal],
    [.Vav, .Kaf, .Tav, .Vav, .Tav],
    [.Vav, .Nun, .Tav, .Vav, .Qof],
    [.Vav, .Kaf, .Resh, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 46 ∧ verseTotal .Hebrew v1_247 = 4139 := ⟨rfl, rfl⟩

/-- Leviticus 22:25 (Pym 58, 3262). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod, .Dalet],
    [.Bet, .NunFinal],
    [.Nun, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Het, .Tav, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Mem, .Vav, .MemFinal],
    [.Bet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Tsadi, .Vav],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 58 ∧ verseTotal .Hebrew v1_248 = 3262 := ⟨rfl, rfl⟩

/-- Leviticus 22:26 (Pym 18, 895). -/
def v1_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 18 ∧ verseTotal .Hebrew v1_249 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 22:27 (Pym 69, 4365). -/
def v1_250 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Kaf, .Shin, .Bet],
    [.Alef, .Vav],
    [.Ayin, .Zayin],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Lamed, .Dalet],
    [.Vav, .He, .Yod, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Mem, .Vav],
    [.Vav, .Mem, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Vav, .He, .Lamed, .Alef, .He],
    [.Yod, .Resh, .Tsadi, .He],
    [.Lamed, .Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 69 ∧ verseTotal .Hebrew v1_250 = 4365 := ⟨rfl, rfl⟩

/-- Leviticus 22:28 (Pym 31, 2521). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Shin, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Het, .Tet, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 31 ∧ verseTotal .Hebrew v1_251 = 2521 := ⟨rfl, rfl⟩

/-- Leviticus 22:29 (Pym 31, 1800). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Zayin, .Bet, .Het, .Vav],
    [.Zayin, .Bet, .Het],
    [.Tav, .Vav, .Dalet, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Tsadi, .Nun, .Kaf, .MemFinal],
    [.Tav, .Zayin, .Bet, .Het, .Vav]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 31 ∧ verseTotal .Hebrew v1_252 = 1800 := ⟨rfl, rfl⟩

/-- Leviticus 22:30 (Pym 36, 1788). -/
def v1_253 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Tav, .Yod, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 36 ∧ verseTotal .Hebrew v1_253 = 1788 := ⟨rfl, rfl⟩

/-- Leviticus 22:31 (Pym 27, 2886). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 27 ∧ verseTotal .Hebrew v1_254 = 2886 := ⟨rfl, rfl⟩

/-- Leviticus 22:32 (Pym 48, 4158). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Vav, .Nun, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin, .Kaf, .MemFinal]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 48 ∧ verseTotal .Hebrew v1_255 = 4158 := ⟨rfl, rfl⟩

/-- Leviticus 22:33 (Pym 40, 2068). -/
def v1_256 : VerseOf .Hebrew := [
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 40 ∧ verseTotal .Hebrew v1_256 = 2068 := ⟨rfl, rfl⟩

/-- Leviticus 23:1 (Pym 18, 895). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 18 ∧ verseTotal .Hebrew v1_257 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 23:2 (Pym 60, 4334). -/
def v1_258 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Qof, .Resh, .Alef, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 60 ∧ verseTotal .Hebrew v1_258 = 4334 := ⟨rfl, rfl⟩

/-- Leviticus 23:3 (Pym 77, 7230). -/
def v1_259 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Shin, .Bet, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Shin, .Bet, .Tav],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 77 ∧ verseTotal .Hebrew v1_259 = 7230 := ⟨rfl, rfl⟩

/-- Leviticus 23:4 (Pym 37, 2758). -/
def v1_260 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Resh, .Alef, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Mem, .Vav, .Ayin, .Dalet, .MemFinal]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 37 ∧ verseTotal .Hebrew v1_260 = 2758 := ⟨rfl, rfl⟩

/-- Leviticus 23:5 (Pym 40, 2661). -/
def v1_261 : VerseOf .Hebrew := [
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 40 ∧ verseTotal .Hebrew v1_261 = 2661 := ⟨rfl, rfl⟩

/-- Leviticus 23:6 (Pym 48, 3819). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Zayin, .He],
    [.Het, .Gimel],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 48 ∧ verseTotal .Hebrew v1_262 = 3819 := ⟨rfl, rfl⟩

/-- Leviticus 23:7 (Pym 41, 2914). -/
def v1_263 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 41 ∧ verseTotal .Hebrew v1_263 = 2914 := ⟨rfl, rfl⟩

/-- Leviticus 23:8 (Pym 57, 4616). -/
def v1_264 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 57 ∧ verseTotal .Hebrew v1_264 = 4616 := ⟨rfl, rfl⟩

/-- Leviticus 23:9 (Pym 18, 895). -/
def v1_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 18 ∧ verseTotal .Hebrew v1_265 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 23:10 (Pym 87, 7770). -/
def v1_266 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Qof, .Tsadi, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh, .He],
    [.Vav, .He, .Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Resh],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 87 ∧ verseTotal .Hebrew v1_266 = 7770 := ⟨rfl, rfl⟩

/-- Leviticus 23:11 (Pym 44, 3174). -/
def v1_267 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Yod, .PeFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Tsadi, .Nun, .Kaf, .MemFinal],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.He, .Shin, .Bet, .Tav],
    [.Yod, .Nun, .Yod, .Pe, .Nun, .Vav],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 44 ∧ verseTotal .Hebrew v1_267 = 3174 := ⟨rfl, rfl⟩

/-- Leviticus 23:12 (Pym 44, 3616). -/
def v1_268 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Nun, .Yod, .Pe, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Resh],
    [.Kaf, .Bet, .Shin],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 44 ∧ verseTotal .Hebrew v1_268 = 3616 := ⟨rfl, rfl⟩

/-- Leviticus 23:13 (Pym 59, 4114). -/
def v1_269 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .Tav, .Vav],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Bet, .Lamed, .Vav, .Lamed, .He],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Vav, .Nun, .Samekh, .Kaf, .He],
    [.Yod, .Yod, .NunFinal],
    [.Resh, .Bet, .Yod, .Ayin, .Tav],
    [.He, .He, .Yod, .NunFinal]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 59 ∧ verseTotal .Hebrew v1_269 = 4114 := ⟨rfl, rfl⟩

/-- Leviticus 23:14 (Pym 76, 4599). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Vav, .Qof, .Lamed, .Yod],
    [.Vav, .Kaf, .Resh, .Mem, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Dalet],
    [.He, .Bet, .Yod, .Alef, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Resh, .Bet, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 76 ∧ verseTotal .Hebrew v1_270 = 4599 := ⟨rfl, rfl⟩

/-- Leviticus 23:15 (Pym 58, 6552). -/
def v1_271 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Pe, .Resh, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.He, .Shin, .Bet, .Tav],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Resh],
    [.He, .Tav, .Nun, .Vav, .Pe, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Bet, .Tav, .Vav, .Tav],
    [.Tav, .Mem, .Yod, .Mem, .Tav],
    [.Tav, .He, .Yod, .Yod, .Nun, .He]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 58 ∧ verseTotal .Hebrew v1_271 = 6552 := ⟨rfl, rfl⟩

/-- Leviticus 23:16 (Pym 50, 4685). -/
def v1_272 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.He, .Shin, .Bet, .Tav],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Tav],
    [.Tav, .Samekh, .Pe, .Resh, .Vav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 50 ∧ verseTotal .Hebrew v1_272 = 4685 := ⟨rfl, rfl⟩

/-- Leviticus 23:17 (Pym 64, 5664). -/
def v1_273 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Vav, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Samekh, .Lamed, .Tav],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Het, .Mem, .TsadiFinal],
    [.Tav, .Alef, .Pe, .Yod, .Nun, .He],
    [.Bet, .Kaf, .Vav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 64 ∧ verseTotal .Hebrew v1_273 = 5664 := ⟨rfl, rfl⟩

/-- Leviticus 23:18 (Pym 93, 5750). -/
def v1_274 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Vav, .Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Yod, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .He],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 93 ∧ verseTotal .Hebrew v1_274 = 5750 := ⟨rfl, rfl⟩

/-- Leviticus 23:19 (Pym 46, 3616). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Shin, .Nun, .Yod],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Nun, .He],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 46 ∧ verseTotal .Hebrew v1_275 = 3616 := ⟨rfl, rfl⟩

/-- Leviticus 23:20 (Pym 63, 3298). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Yod, .PeFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.He, .Bet, .Kaf, .Vav, .Resh, .Yod, .MemFinal],
    [.Tav, .Nun, .Vav, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .He, .NunFinal]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 63 ∧ verseTotal .Hebrew v1_276 = 3298 := ⟨rfl, rfl⟩

/-- Leviticus 23:21 (Pym 73, 5549). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 73 ∧ verseTotal .Hebrew v1_277 = 5549 := ⟨rfl, rfl⟩

/-- Leviticus 23:22 (Pym 78, 5960). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Tsadi, .Resh, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Lamed, .He],
    [.Pe, .Alef, .Tav],
    [.Shin, .Dalet, .KafFinal],
    [.Bet, .Qof, .Tsadi, .Resh, .KafFinal],
    [.Vav, .Lamed, .Qof, .Tet],
    [.Qof, .Tsadi, .Yod, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Qof, .Tet],
    [.Lamed, .Ayin, .Nun, .Yod],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 78 ∧ verseTotal .Hebrew v1_278 = 5960 := ⟨rfl, rfl⟩

/-- Leviticus 23:23 (Pym 18, 895). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 18 ∧ verseTotal .Hebrew v1_279 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 23:24 (Pym 64, 4766). -/
def v1_280 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 64 ∧ verseTotal .Hebrew v1_280 = 4766 := ⟨rfl, rfl⟩

/-- Leviticus 23:25 (Pym 32, 2544). -/
def v1_281 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 32 ∧ verseTotal .Hebrew v1_281 = 2544 := ⟨rfl, rfl⟩

/-- Leviticus 23:26 (Pym 18, 895). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 18 ∧ verseTotal .Hebrew v1_282 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 23:27 (Pym 76, 5635). -/
def v1_283 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.He, .Zayin, .He],
    [.Yod, .Vav, .MemFinal],
    [.He, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Nun, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 76 ∧ verseTotal .Hebrew v1_283 = 5635 := ⟨rfl, rfl⟩

/-- Leviticus 23:28 (Pym 61, 2489). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 61 ∧ verseTotal .Hebrew v1_284 = 2489 := ⟨rfl, rfl⟩

/-- Leviticus 23:29 (Pym 39, 2698). -/
def v1_285 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Nun, .He],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.Mem, .Ayin, .Mem, .Yod, .He]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 39 ∧ verseTotal .Hebrew v1_285 = 2698 := ⟨rfl, rfl⟩

/-- Leviticus 23:30 (Pym 56, 3931). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .He]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 56 ∧ verseTotal .Hebrew v1_286 = 3931 := ⟨rfl, rfl⟩

/-- Leviticus 23:31 (Pym 37, 3175). -/
def v1_287 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 37 ∧ verseTotal .Hebrew v1_287 = 3175 := ⟨rfl, rfl⟩

/-- Leviticus 23:32 (Pym 61, 7360). -/
def v1_288 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Nun, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Tav, .Shin, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Mem, .Ayin, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.Ayin, .Resh, .Bet],
    [.Tav, .Shin, .Bet, .Tav, .Vav],
    [.Shin, .Bet, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 61 ∧ verseTotal .Hebrew v1_288 = 7360 := ⟨rfl, rfl⟩

/-- Leviticus 23:33 (Pym 18, 895). -/
def v1_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 18 ∧ verseTotal .Hebrew v1_289 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 23:34 (Pym 61, 4278). -/
def v1_290 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.He, .Zayin, .He],
    [.Het, .Gimel],
    [.He, .Samekh, .Kaf, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 61 ∧ verseTotal .Hebrew v1_290 = 4278 := ⟨rfl, rfl⟩

/-- Leviticus 23:35 (Pym 34, 2794). -/
def v1_291 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 34 ∧ verseTotal .Hebrew v1_291 = 2794 := ⟨rfl, rfl⟩

/-- Leviticus 23:36 (Pym 85, 6606). -/
def v1_292 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Tsadi, .Resh, .Tav],
    [.He, .Vav, .Alef],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 85 ∧ verseTotal .Hebrew v1_292 = 6606 := ⟨rfl, rfl⟩

/-- Leviticus 23:37 (Pym 73, 4048). -/
def v1_293 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Qof, .Resh, .Alef, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .He],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Zayin, .Bet, .Het],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 73 ∧ verseTotal .Hebrew v1_293 = 4048 := ⟨rfl, rfl⟩

/-- Leviticus 23:38 (Pym 65, 4785). -/
def v1_294 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Shin, .Bet, .Tav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Lamed, .Bet, .Dalet],
    [.Mem, .Tav, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Lamed, .Bet, .Dalet],
    [.Kaf, .Lamed],
    [.Nun, .Dalet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Lamed, .Bet, .Dalet],
    [.Kaf, .Lamed],
    [.Nun, .Dalet, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 65 ∧ verseTotal .Hebrew v1_294 = 4785 := ⟨rfl, rfl⟩

/-- Leviticus 23:39 (Pym 91, 7792). -/
def v1_295 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Alef, .Samekh, .Pe, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Het, .Gimel, .Vav],
    [.Alef, .Tav],
    [.Het, .Gimel],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 91 ∧ verseTotal .Hebrew v1_295 = 7792 := ⟨rfl, rfl⟩

/-- Leviticus 23:40 (Pym 80, 6325). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Pe, .Resh, .Yod],
    [.Ayin, .TsadiFinal],
    [.He, .Dalet, .Resh],
    [.Kaf, .Pe, .Tav],
    [.Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Nun, .PeFinal],
    [.Ayin, .TsadiFinal],
    [.Ayin, .Bet, .Tav],
    [.Vav, .Ayin, .Resh, .Bet, .Yod],
    [.Nun, .Het, .Lamed],
    [.Vav, .Shin, .Mem, .Het, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 80 ∧ verseTotal .Hebrew v1_296 = 6325 := ⟨rfl, rfl⟩

/-- Leviticus 23:41 (Pym 58, 5053). -/
def v1_297 : VerseOf .Hebrew := [
    [.Vav, .Het, .Gimel, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Het, .Gimel],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .He],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Tav, .Het, .Gimel, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 58 ∧ verseTotal .Hebrew v1_297 = 5053 := ⟨rfl, rfl⟩

/-- Leviticus 23:42 (Pym 37, 3676). -/
def v1_298 : VerseOf .Hebrew := [
    [.Bet, .Samekh, .Kaf, .Tav],
    [.Tav, .Shin, .Bet, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Zayin, .Resh, .Het],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Samekh, .Kaf, .Tav]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 37 ∧ verseTotal .Hebrew v1_298 = 3676 := ⟨rfl, rfl⟩

/-- Leviticus 23:43 (Pym 70, 4674). -/
def v1_299 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Samekh, .Kaf, .Vav, .Tav],
    [.He, .Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He, .Vav, .Tsadi, .Yod, .Alef, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 70 ∧ verseTotal .Hebrew v1_299 = 4674 := ⟨rfl, rfl⟩

/-- Leviticus 23:44 (Pym 28, 1752). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 28 ∧ verseTotal .Hebrew v1_300 = 1752 := ⟨rfl, rfl⟩

/-- Leviticus 24:1 (Pym 18, 895). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 18 ∧ verseTotal .Hebrew v1_301 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 24:2 (Pym 49, 4471). -/
def v1_302 : VerseOf .Hebrew := [
    [.Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Shin, .Mem, .NunFinal],
    [.Zayin, .Yod, .Tav],
    [.Zayin, .KafFinal],
    [.Kaf, .Tav, .Yod, .Tav],
    [.Lamed, .Mem, .Alef, .Vav, .Resh],
    [.Lamed, .He, .Ayin, .Lamed, .Tav],
    [.Nun, .Resh],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 49 ∧ verseTotal .Hebrew v1_302 = 4471 := ⟨rfl, rfl⟩

/-- Leviticus 24:3 (Pym 67, 5170). -/
def v1_303 : VerseOf .Hebrew := [
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Pe, .Resh, .Kaf, .Tav],
    [.He, .Ayin, .Dalet, .Tav],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Yod, .Ayin, .Resh, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Mem, .Ayin, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 67 ∧ verseTotal .Hebrew v1_303 = 5170 := ⟨rfl, rfl⟩

/-- Leviticus 24:4 (Pym 35, 2636). -/
def v1_304 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Mem, .Nun, .Resh, .He],
    [.He, .Tet, .He, .Resh, .He],
    [.Yod, .Ayin, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Resh, .Vav, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 35 ∧ verseTotal .Hebrew v1_304 = 2636 := ⟨rfl, rfl⟩

/-- Leviticus 24:5 (Pym 49, 5228). -/
def v1_305 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Samekh, .Lamed, .Tav],
    [.Vav, .Alef, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .He],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Het, .Lamed, .Vav, .Tav],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.He, .Het, .Lamed, .He],
    [.He, .Alef, .Het, .Tav]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 49 ∧ verseTotal .Hebrew v1_305 = 5228 := ⟨rfl, rfl⟩

/-- Leviticus 24:6 (Pym 45, 4922). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .Kaf, .Vav, .Tav],
    [.Shin, .Shin],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.He, .Tet, .He, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 45 ∧ verseTotal .Hebrew v1_306 = 4922 := ⟨rfl, rfl⟩

/-- Leviticus 24:7 (Pym 42, 2969). -/
def v1_307 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Lamed, .Bet, .Nun, .He],
    [.Zayin, .Kaf, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Lamed, .Het, .MemFinal],
    [.Lamed, .Alef, .Zayin, .Kaf, .Resh, .He],
    [.Alef, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 42 ∧ verseTotal .Hebrew v1_307 = 2969 := ⟨rfl, rfl⟩

/-- Leviticus 24:8 (Pym 53, 4338). -/
def v1_308 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Yod, .Ayin, .Resh, .Kaf, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 53 ∧ verseTotal .Hebrew v1_308 = 4338 := ⟨rfl, rfl⟩

/-- Leviticus 24:9 (Pym 59, 3043). -/
def v1_309 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed, .He, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Qof],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 59 ∧ verseTotal .Hebrew v1_309 = 3043 := ⟨rfl, rfl⟩

/-- Leviticus 24:10 (Pym 72, 5316). -/
def v1_310 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Shin, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed, .Yod, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Tsadi, .Vav],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Bet, .NunFinal],
    [.He, .Yod, .Shin, .Resh, .Alef, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Yod, .Shin],
    [.He, .Yod, .Shin, .Resh, .Alef, .Lamed, .Yod]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 72 ∧ verseTotal .Hebrew v1_310 = 5316 := ⟨rfl, rfl⟩

/-- Leviticus 24:11 (Pym 65, 5106). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet],
    [.Bet, .NunFinal],
    [.He, .Alef, .Shin, .He],
    [.He, .Yod, .Shin, .Resh, .Alef, .Lamed, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .MemFinal],
    [.Vav, .Yod, .Qof, .Lamed, .Lamed],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Shin, .Lamed, .Mem, .Yod, .Tav],
    [.Bet, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Lamed, .Mem, .Tet, .He],
    [.Dalet, .NunFinal]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 65 ∧ verseTotal .Hebrew v1_311 = 5106 := ⟨rfl, rfl⟩

/-- Leviticus 24:12 (Pym 27, 1578). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Yod, .Het, .He, .Vav],
    [.Bet, .Mem, .Shin, .Mem, .Resh],
    [.Lamed, .Pe, .Resh, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 27 ∧ verseTotal .Hebrew v1_312 = 1578 := ⟨rfl, rfl⟩

/-- Leviticus 24:13 (Pym 18, 895). -/
def v1_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 18 ∧ verseTotal .Hebrew v1_313 = 895 := ⟨rfl, rfl⟩

/-- Leviticus 24:14 (Pym 62, 3536). -/
def v1_314 : VerseOf .Hebrew := [
    [.He, .Vav, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Samekh, .Mem, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Resh, .Gimel, .Mem, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 62 ∧ verseTotal .Hebrew v1_314 = 3536 := ⟨rfl, rfl⟩

/-- Leviticus 24:15 (Pym 44, 2772). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Qof, .Lamed, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Nun, .Shin, .Alef],
    [.Het, .Tet, .Alef, .Vav]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 44 ∧ verseTotal .Hebrew v1_315 = 2772 := ⟨rfl, rfl⟩

/-- Leviticus 24:16 (Pym 53, 3491). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Bet],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Resh, .Gimel, .Vav, .MemFinal],
    [.Yod, .Resh, .Gimel, .Mem, .Vav],
    [.Bet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Kaf, .Gimel, .Resh],
    [.Kaf, .Alef, .Zayin, .Resh, .Het],
    [.Bet, .Nun, .Qof, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 53 ∧ verseTotal .Hebrew v1_316 = 3491 := ⟨rfl, rfl⟩

/-- Leviticus 24:17 (Pym 24, 1809). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Kaf, .He],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 24 ∧ verseTotal .Hebrew v1_317 = 1809 := ⟨rfl, rfl⟩

/-- Leviticus 24:18 (Pym 26, 2656). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Kaf, .He],
    [.Nun, .Pe, .Shin],
    [.Bet, .He, .Mem, .He],
    [.Yod, .Shin, .Lamed, .Mem, .Nun, .He],
    [.Nun, .Pe, .Shin],
    [.Tav, .Het, .Tav],
    [.Nun, .Pe, .Shin]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 26 ∧ verseTotal .Hebrew v1_318 = 2656 := ⟨rfl, rfl⟩

/-- Leviticus 24:19 (Pym 33, 2808). -/
def v1_319 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Vav, .MemFinal],
    [.Bet, .Ayin, .Mem, .Yod, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Vav]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 33 ∧ verseTotal .Hebrew v1_319 = 2808 := ⟨rfl, rfl⟩

/-- Leviticus 24:20 (Pym 47, 6090). -/
def v1_320 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Resh],
    [.Tav, .Het, .Tav],
    [.Shin, .Bet, .Resh],
    [.Ayin, .Yod, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.Shin, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Shin, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Vav, .MemFinal],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Nun, .Tav, .NunFinal],
    [.Bet, .Vav]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 47 ∧ verseTotal .Hebrew v1_320 = 6090 := ⟨rfl, rfl⟩

/-- Leviticus 24:21 (Pym 25, 1130). -/
def v1_321 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Kaf, .He],
    [.Bet, .He, .Mem, .He],
    [.Yod, .Shin, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Mem, .Kaf, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 25 ∧ verseTotal .Hebrew v1_321 = 1130 := ⟨rfl, rfl⟩

/-- Leviticus 24:22 (Pym 41, 1274). -/
def v1_322 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Het, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Gimel, .Resh],
    [.Kaf, .Alef, .Zayin, .Resh, .Het],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 41 ∧ verseTotal .Hebrew v1_322 = 1274 := ⟨rfl, rfl⟩

/-- Leviticus 24:23 (Pym 83, 5348). -/
def v1_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Resh, .Gimel, .Mem, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 83 ∧ verseTotal .Hebrew v1_323 = 5348 := ⟨rfl, rfl⟩

/-- Leviticus 25:1 (Pym 25, 1232). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 25 ∧ verseTotal .Hebrew v1_324 = 1232 := ⟨rfl, rfl⟩

/-- Leviticus 25:2 (Pym 63, 5248). -/
def v1_325 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Shin, .Bet, .Tav, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 63 ∧ verseTotal .Hebrew v1_325 = 5248 := ⟨rfl, rfl⟩

/-- Leviticus 25:3 (Pym 41, 5696). -/
def v1_326 : VerseOf .Hebrew := [
    [.Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Shin, .Dalet, .KafFinal],
    [.Vav, .Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Zayin, .Mem, .Resh],
    [.Kaf, .Resh, .Mem, .KafFinal],
    [.Vav, .Alef, .Samekh, .Pe, .Tav],
    [.Alef, .Tav],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 41 ∧ verseTotal .Hebrew v1_326 = 5696 := ⟨rfl, rfl⟩

/-- Leviticus 25:4 (Pym 55, 5715). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Tav],
    [.Shin, .Bet, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Dalet, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Vav, .Kaf, .Resh, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Mem, .Resh]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 55 ∧ verseTotal .Hebrew v1_327 = 5715 := ⟨rfl, rfl⟩

/-- Leviticus 25:5 (Pym 52, 5214). -/
def v1_328 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Samekh, .Pe, .Yod, .Het],
    [.Qof, .Tsadi, .Yod, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Tsadi, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Nun, .Bet, .Yod],
    [.Nun, .Zayin, .Yod, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Tsadi, .Resh],
    [.Shin, .Nun, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 52 ∧ verseTotal .Hebrew v1_328 = 5214 := ⟨rfl, rfl⟩

/-- Leviticus 25:6 (Pym 56, 4017). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Shin, .Bet, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Lamed, .Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .Lamed, .Shin, .Kaf, .Yod, .Resh, .KafFinal],
    [.Vav, .Lamed, .Tav, .Vav, .Shin, .Bet, .KafFinal],
    [.He, .Gimel, .Resh, .Yod, .MemFinal],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 56 ∧ verseTotal .Hebrew v1_329 = 4017 := ⟨rfl, rfl⟩

/-- Leviticus 25:7 (Pym 36, 2741). -/
def v1_330 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .He, .Mem, .Tav, .KafFinal],
    [.Vav, .Lamed, .Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Tav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef, .Kaf, .Lamed]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 36 ∧ verseTotal .Hebrew v1_330 = 2741 := ⟨rfl, rfl⟩

/-- Leviticus 25:8 (Pym 67, 7524). -/
def v1_331 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Pe, .Resh, .Tav],
    [.Lamed, .KafFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Bet, .Tav, .Tav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Yod, .Mem, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Bet, .Tav, .Tav],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 67 ∧ verseTotal .Hebrew v1_331 = 7524 := ⟨rfl, rfl⟩

/-- Leviticus 25:9 (Pym 61, 5661). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Bet, .Resh, .Tav],
    [.Shin, .Vav, .Pe, .Resh],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Ayin, .Yod],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Tav, .Ayin, .Bet, .Yod, .Resh, .Vav],
    [.Shin, .Vav, .Pe, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 61 ∧ verseTotal .Hebrew v1_332 = 5661 := ⟨rfl, rfl⟩

/-- Leviticus 25:10 (Pym 87, 8588). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Nun, .Tav],
    [.He, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Dalet, .Resh, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .He],
    [.Yod, .Vav, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Zayin, .Tav, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav, .Vav],
    [.Tav, .Shin, .Bet, .Vav]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 87 ∧ verseTotal .Hebrew v1_333 = 8588 := ⟨rfl, rfl⟩

/-- Leviticus 25:11 (Pym 64, 5607). -/
def v1_334 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.Shin, .Nun, .Tav],
    [.He, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Tsadi, .Resh, .Vav],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Yod, .Het, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Bet, .Tsadi, .Resh, .Vav],
    [.Alef, .Tav],
    [.Nun, .Zayin, .Resh, .Yod, .He]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 64 ∧ verseTotal .Hebrew v1_334 = 5607 := ⟨rfl, rfl⟩

/-- Leviticus 25:12 (Pym 38, 3080). -/
def v1_335 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Vav, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Dalet, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 38 ∧ verseTotal .Hebrew v1_335 = 3080 := ⟨rfl, rfl⟩

/-- Leviticus 25:13 (Pym 27, 2690). -/
def v1_336 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Yod, .Vav, .Bet, .Lamed],
    [.He, .Zayin, .Alef, .Tav],
    [.Tav, .Shin, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Zayin, .Tav, .Vav]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 27 ∧ verseTotal .Hebrew v1_336 = 2690 := ⟨rfl, rfl⟩

/-- Leviticus 25:14 (Pym 46, 3558). -/
def v1_337 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Mem, .Kaf, .Resh, .Vav],
    [.Mem, .Mem, .Kaf, .Resh],
    [.Lamed, .Ayin, .Mem, .Yod, .Tav, .KafFinal],
    [.Alef, .Vav],
    [.Qof, .Nun, .He],
    [.Mem, .Yod, .Dalet],
    [.Ayin, .Mem, .Yod, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 46 ∧ verseTotal .Hebrew v1_337 = 3558 := ⟨rfl, rfl⟩

/-- Leviticus 25:15 (Pym 48, 4451). -/
def v1_338 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.He, .Yod, .Vav, .Bet, .Lamed],
    [.Tav, .Qof, .Nun, .He],
    [.Mem, .Alef, .Tav],
    [.Ayin, .Mem, .Yod, .Tav, .KafFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Nun, .Yod],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.Yod, .Mem, .Kaf, .Resh],
    [.Lamed, .KafFinal]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 48 ∧ verseTotal .Hebrew v1_338 = 4451 := ⟨rfl, rfl⟩

/-- Leviticus 25:16 (Pym 60, 5246). -/
def v1_339 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Yod],
    [.Resh, .Bet],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Resh, .Bet, .He],
    [.Mem, .Qof, .Nun, .Tav, .Vav],
    [.Vav, .Lamed, .Pe, .Yod],
    [.Mem, .Ayin, .Tet],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Mem, .Ayin, .Yod, .Tet],
    [.Mem, .Qof, .Nun, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.He, .Vav, .Alef],
    [.Mem, .Kaf, .Resh],
    [.Lamed, .KafFinal]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 60 ∧ verseTotal .Hebrew v1_339 = 5246 := ⟨rfl, rfl⟩

/-- Leviticus 25:17 (Pym 43, 2683). -/
def v1_340 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Vav, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Tav],
    [.Mem, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 43 ∧ verseTotal .Hebrew v1_340 = 2683 := ⟨rfl, rfl⟩

/-- Leviticus 25:18 (Pym 50, 6007). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Bet, .Tet, .Het]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 50 ∧ verseTotal .Hebrew v1_341 = 6007 := ⟨rfl, rfl⟩

/-- Leviticus 25:19 (Pym 37, 2923). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Resh, .Yod, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Shin, .Bet, .Tav, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 37 ∧ verseTotal .Hebrew v1_342 = 2923 := ⟨rfl, rfl⟩

/-- Leviticus 25:20 (Pym 48, 3880). -/
def v1_343 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .He],
    [.Nun, .Alef, .Kaf, .Lamed],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Tav],
    [.He, .NunFinal],
    [.Lamed, .Alef],
    [.Nun, .Zayin, .Resh, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Alef, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .Nun, .Vav]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 48 ∧ verseTotal .Hebrew v1_343 = 3880 := ⟨rfl, rfl⟩

/-- Leviticus 25:21 (Pym 46, 5678). -/
def v1_344 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Kaf, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Shin, .Yod, .Tav],
    [.Vav, .Ayin, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Tav, .Bet, .Vav, .Alef, .He],
    [.Lamed, .Shin, .Lamed, .Shin],
    [.He, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 46 ∧ verseTotal .Hebrew v1_344 = 5678 := ⟨rfl, rfl⟩

/-- Leviticus 25:22 (Pym 66, 6988). -/
def v1_345 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Nun, .He],
    [.He, .Shin, .Mem, .Yod, .Nun, .Tav],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Tav, .Bet, .Vav, .Alef, .He],
    [.Yod, .Shin, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Shin, .Nun, .He],
    [.He, .Tav, .Shin, .Yod, .Ayin, .Tav],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Yod, .Shin, .NunFinal]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 66 ∧ verseTotal .Hebrew v1_345 = 6988 := ⟨rfl, rfl⟩

/-- Leviticus 25:23 (Pym 44, 3931). -/
def v1_346 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Kaf, .Resh],
    [.Lamed, .Tsadi, .Mem, .Tav, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 44 ∧ verseTotal .Hebrew v1_346 = 3931 := ⟨rfl, rfl⟩

/-- Leviticus 25:24 (Pym 25, 2041). -/
def v1_347 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Zayin, .Tav, .Kaf, .MemFinal],
    [.Gimel, .Alef, .Lamed, .He],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 25 ∧ verseTotal .Hebrew v1_347 = 2041 := ⟨rfl, rfl⟩

/-- Leviticus 25:25 (Pym 49, 2042). -/
def v1_348 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Mem, .Kaf, .Resh],
    [.Mem, .Alef, .Het, .Zayin, .Tav, .Vav],
    [.Vav, .Bet, .Alef],
    [.Gimel, .Alef, .Lamed, .Vav],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Gimel, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Mem, .Kaf, .Resh],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 49 ∧ verseTotal .Hebrew v1_348 = 2042 := ⟨rfl, rfl⟩

/-- Leviticus 25:26 (Pym 38, 1438). -/
def v1_349 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Gimel, .Alef, .Lamed],
    [.Vav, .He, .Shin, .Yod, .Gimel, .He],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Mem, .Tsadi, .Alef],
    [.Kaf, .Dalet, .Yod],
    [.Gimel, .Alef, .Lamed, .Tav, .Vav]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 38 ∧ verseTotal .Hebrew v1_349 = 1438 := ⟨rfl, rfl⟩

/-- Leviticus 25:27 (Pym 46, 4164). -/
def v1_350 : VerseOf .Hebrew := [
    [.Vav, .Het, .Shin, .Bet],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Mem, .Mem, .Kaf, .Resh, .Vav],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .Dalet, .PeFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Mem, .Kaf, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Shin, .Bet],
    [.Lamed, .Alef, .Het, .Zayin, .Tav, .Vav]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 46 ∧ verseTotal .Hebrew v1_350 = 4164 := ⟨rfl, rfl⟩

/-- Leviticus 25:28 (Pym 66, 3304). -/
def v1_351 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .He],
    [.Yod, .Dalet, .Vav],
    [.Dalet, .Yod],
    [.He, .Shin, .Yod, .Bet],
    [.Lamed, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Mem, .Mem, .Kaf, .Resh, .Vav],
    [.Bet, .Yod, .Dalet],
    [.He, .Qof, .Nun, .He],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.He, .Yod, .Vav, .Bet, .Lamed],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Yod, .Bet, .Lamed],
    [.Vav, .Shin, .Bet],
    [.Lamed, .Alef, .Het, .Zayin, .Tav, .Vav]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 66 ∧ verseTotal .Hebrew v1_351 = 3304 := ⟨rfl, rfl⟩

/-- Leviticus 25:29 (Pym 59, 5112). -/
def v1_352 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Kaf, .Resh],
    [.Bet, .Yod, .Tav],
    [.Mem, .Vav, .Shin, .Bet],
    [.Ayin, .Yod, .Resh],
    [.Het, .Vav, .Mem, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Gimel, .Alef, .Lamed, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Shin, .Nun, .Tav],
    [.Mem, .Mem, .Kaf, .Resh, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Gimel, .Alef, .Lamed, .Tav, .Vav]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 59 ∧ verseTotal .Hebrew v1_352 = 5112 := ⟨rfl, rfl⟩

/-- Leviticus 25:30 (Pym 75, 5872). -/
def v1_353 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Lamed, .Vav],
    [.Shin, .Nun, .He],
    [.Tav, .Mem, .Yod, .Mem, .He],
    [.Vav, .Qof, .MemFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Het, .Mem, .He],
    [.Lamed, .Tsadi, .Mem, .Yod, .Tav, .Tav],
    [.Lamed, .Qof, .Nun, .He],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Bet, .Yod, .Bet, .Lamed]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 75 ∧ verseTotal .Hebrew v1_353 = 5872 := ⟨rfl, rfl⟩

/-- Leviticus 25:31 (Pym 57, 3206). -/
def v1_354 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav, .Yod],
    [.He, .Het, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Het, .Mem, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.Shin, .Dalet, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Het, .Shin, .Bet],
    [.Gimel, .Alef, .Lamed, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Vav, .Bet, .Yod, .Bet, .Lamed],
    [.Yod, .Tsadi, .Alef]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 57 ∧ verseTotal .Hebrew v1_354 = 3206 := ⟨rfl, rfl⟩

/-- Leviticus 25:32 (Pym 37, 2641). -/
def v1_355 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Tav, .Yod],
    [.Ayin, .Resh, .Yod],
    [.Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.Gimel, .Alef, .Lamed, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 37 ∧ verseTotal .Hebrew v1_355 = 2641 := ⟨rfl, rfl⟩

/-- Leviticus 25:33 (Pym 72, 4615). -/
def v1_356 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Kaf, .Resh],
    [.Bet, .Yod, .Tav],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Alef, .Het, .Zayin, .Tav, .Vav],
    [.Bet, .Yod, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Tav, .Yod],
    [.Ayin, .Resh, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 72 ∧ verseTotal .Hebrew v1_356 = 4615 := ⟨rfl, rfl⟩

/-- Leviticus 25:34 (Pym 35, 2163). -/
def v1_357 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Dalet, .He],
    [.Mem, .Gimel, .Resh, .Shin],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Kaf, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Het, .Zayin, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 35 ∧ verseTotal .Hebrew v1_357 = 2163 := ⟨rfl, rfl⟩

/-- Leviticus 25:35 (Pym 42, 1966). -/
def v1_358 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Mem, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Mem, .Tet, .He],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .He, .Het, .Zayin, .Qof, .Tav],
    [.Bet, .Vav],
    [.Gimel, .Resh],
    [.Vav, .Tav, .Vav, .Shin, .Bet],
    [.Vav, .Het, .Yod],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 42 ∧ verseTotal .Hebrew v1_358 = 1966 := ⟨rfl, rfl⟩

/-- Leviticus 25:36 (Pym 39, 3290). -/
def v1_359 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Qof, .Het],
    [.Mem, .Alef, .Tav, .Vav],
    [.Nun, .Shin, .KafFinal],
    [.Vav, .Tav, .Resh, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Resh, .Alef, .Tav],
    [.Mem, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Het, .Yod],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 39 ∧ verseTotal .Hebrew v1_359 = 3290 := ⟨rfl, rfl⟩

/-- Leviticus 25:37 (Pym 33, 3482). -/
def v1_360 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Pe, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Shin, .KafFinal],
    [.Vav, .Bet, .Mem, .Resh, .Bet, .Yod, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Kaf, .Lamed, .KafFinal]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 33 ∧ verseTotal .Hebrew v1_360 = 3482 := ⟨rfl, rfl⟩

/-- Leviticus 25:38 (Pym 64, 4837). -/
def v1_361 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 64 ∧ verseTotal .Hebrew v1_361 = 4837 := ⟨rfl, rfl⟩

/-- Leviticus 25:39 (Pym 36, 1714). -/
def v1_362 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Mem, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Nun, .Mem, .Kaf, .Resh],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Bet, .Vav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Ayin, .Bet, .Dalet]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 36 ∧ verseTotal .Hebrew v1_362 = 1714 := ⟨rfl, rfl⟩

/-- Leviticus 25:40 (Pym 33, 2525). -/
def v1_363 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Kaf, .Yod, .Resh],
    [.Kaf, .Tav, .Vav, .Shin, .Bet],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.He, .Yod, .Bet, .Lamed],
    [.Yod, .Ayin, .Bet, .Dalet],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 33 ∧ verseTotal .Hebrew v1_363 = 2525 := ⟨rfl, rfl⟩

/-- Leviticus 25:41 (Pym 46, 2842). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Het, .Zayin, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Yod, .Shin, .Vav, .Bet]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 46 ∧ verseTotal .Hebrew v1_364 = 2842 := ⟨rfl, rfl⟩

/-- Leviticus 25:42 (Pym 44, 3409). -/
def v1_365 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Kaf, .Resh, .Vav],
    [.Mem, .Mem, .Kaf, .Resh, .Tav],
    [.Ayin, .Bet, .Dalet]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 44 ∧ verseTotal .Hebrew v1_365 = 3409 := ⟨rfl, rfl⟩

/-- Leviticus 25:43 (Pym 23, 1673). -/
def v1_366 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Resh, .Dalet, .He],
    [.Bet, .Vav],
    [.Bet, .Pe, .Resh, .KafFinal],
    [.Vav, .Yod, .Resh, .Alef, .Tav],
    [.Mem, .Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 23 ∧ verseTotal .Hebrew v1_366 = 1673 := ⟨rfl, rfl⟩

/-- Leviticus 25:44 (Pym 52, 3470). -/
def v1_367 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .He, .MemFinal],
    [.Tav, .Qof, .Nun, .Vav],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Alef, .Mem, .He]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 52 ∧ verseTotal .Hebrew v1_367 = 3470 := ⟨rfl, rfl⟩

/-- Leviticus 25:45 (Pym 72, 4651). -/
def v1_368 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Tav, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.He, .Gimel, .Resh, .Yod, .MemFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Mem, .He, .MemFinal],
    [.Tav, .Qof, .Nun, .Vav],
    [.Vav, .Mem, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Bet, .Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Het, .Zayin, .He]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 72 ∧ verseTotal .Hebrew v1_368 = 4651 := ⟨rfl, rfl⟩

/-- Leviticus 25:46 (Pym 78, 5439). -/
def v1_369 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Het, .Zayin, .He],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Bet, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Dalet, .He],
    [.Bet, .Vav],
    [.Bet, .Pe, .Resh, .KafFinal]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 78 ∧ verseTotal .Hebrew v1_369 = 5439 := ⟨rfl, rfl⟩

/-- Leviticus 25:47 (Pym 57, 4856). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet],
    [.Gimel, .Resh],
    [.Vav, .Tav, .Vav, .Shin, .Bet],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Mem, .KafFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Nun, .Mem, .Kaf, .Resh],
    [.Lamed, .Gimel, .Resh],
    [.Tav, .Vav, .Shin, .Bet],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Vav],
    [.Lamed, .Ayin, .Qof, .Resh],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Gimel, .Resh]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 57 ∧ verseTotal .Hebrew v1_370 = 4856 := ⟨rfl, rfl⟩

/-- Leviticus 25:48 (Pym 32, 1202). -/
def v1_371 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.Nun, .Mem, .Kaf, .Resh],
    [.Gimel, .Alef, .Lamed, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Alef, .Het, .Yod, .Vav],
    [.Yod, .Gimel, .Alef, .Lamed, .Nun, .Vav]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 32 ∧ verseTotal .Hebrew v1_371 = 1202 := ⟨rfl, rfl⟩

/-- Leviticus 25:49 (Pym 56, 2664). -/
def v1_372 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Dalet, .Dalet, .Vav],
    [.Alef, .Vav],
    [.Bet, .NunFinal],
    [.Dalet, .Dalet, .Vav],
    [.Yod, .Gimel, .Alef, .Lamed, .Nun, .Vav],
    [.Alef, .Vav],
    [.Mem, .Shin, .Alef, .Resh],
    [.Bet, .Shin, .Resh, .Vav],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav, .Vav],
    [.Yod, .Gimel, .Alef, .Lamed, .Nun, .Vav],
    [.Alef, .Vav],
    [.He, .Shin, .Yod, .Gimel, .He],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Nun, .Gimel, .Alef, .Lamed]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 56 ∧ verseTotal .Hebrew v1_372 = 2664 := ⟨rfl, rfl⟩

/-- Leviticus 25:50 (Pym 66, 4585). -/
def v1_373 : VerseOf .Hebrew := [
    [.Vav, .Het, .Shin, .Bet],
    [.Ayin, .MemFinal],
    [.Qof, .Nun, .He, .Vav],
    [.Mem, .Shin, .Nun, .Tav],
    [.He, .Mem, .Kaf, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.He, .Yod, .Bet, .Lamed],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Mem, .Kaf, .Resh, .Vav],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Shin, .Kaf, .Yod, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 66 ∧ verseTotal .Hebrew v1_373 = 4585 := ⟨rfl, rfl⟩

/-- Leviticus 25:51 (Pym 37, 2864). -/
def v1_374 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Resh, .Bet, .Vav, .Tav],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Yod, .He, .NunFinal],
    [.Yod, .Shin, .Yod, .Bet],
    [.Gimel, .Alef, .Lamed, .Tav, .Vav],
    [.Mem, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Qof, .Nun, .Tav, .Vav]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 37 ∧ verseTotal .Hebrew v1_374 = 2864 := ⟨rfl, rfl⟩

/-- Leviticus 25:52 (Pym 48, 3981). -/
def v1_375 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Ayin, .Tet],
    [.Nun, .Shin, .Alef, .Resh],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.He, .Yod, .Bet, .Lamed],
    [.Vav, .Het, .Shin, .Bet],
    [.Lamed, .Vav],
    [.Kaf, .Pe, .Yod],
    [.Shin, .Nun, .Yod, .Vav],
    [.Yod, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Gimel, .Alef, .Lamed, .Tav, .Vav]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 48 ∧ verseTotal .Hebrew v1_375 = 3981 := ⟨rfl, rfl⟩

/-- Leviticus 25:53 (Pym 36, 2201). -/
def v1_376 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Kaf, .Yod, .Resh],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Dalet, .Nun, .Vav],
    [.Bet, .Pe, .Resh, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 36 ∧ verseTotal .Hebrew v1_376 = 2201 := ⟨rfl, rfl⟩

/-- Leviticus 25:54 (Pym 36, 1268). -/
def v1_377 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Bet, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Yod, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 36 ∧ verseTotal .Hebrew v1_377 = 1268 := ⟨rfl, rfl⟩

/-- Leviticus 25:55 (Pym 58, 3294). -/
def v1_378 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 58 ∧ verseTotal .Hebrew v1_378 = 3294 := ⟨rfl, rfl⟩

/-- Leviticus 26:1 (Pym 80, 5560). -/
def v1_379 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod, .Lamed, .MemFinal],
    [.Vav, .Pe, .Samekh, .Lamed],
    [.Vav, .Mem, .Tsadi, .Bet, .He],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Yod, .Mem, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Mem, .Shin, .Kaf, .Yod, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Vav],
    [.Bet, .Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 80 ∧ verseTotal .Hebrew v1_379 = 5560 := ⟨rfl, rfl⟩

/-- Leviticus 26:2 (Pym 30, 3623). -/
def v1_380 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Tav, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 30 ∧ verseTotal .Hebrew v1_380 = 3623 := ⟨rfl, rfl⟩

/-- Leviticus 26:3 (Pym 33, 4183). -/
def v1_381 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Bet, .Het, .Qof, .Tav, .Yod],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 33 ∧ verseTotal .Hebrew v1_381 = 4183 := ⟨rfl, rfl⟩

/-- Leviticus 26:4 (Pym 43, 3887). -/
def v1_382 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Gimel, .Shin, .Mem, .Yod, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Tav, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Bet, .Vav, .Lamed, .He],
    [.Vav, .Ayin, .TsadiFinal],
    [.He, .Shin, .Dalet, .He],
    [.Yod, .Tav, .NunFinal],
    [.Pe, .Resh, .Yod, .Vav]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 43 ∧ verseTotal .Hebrew v1_382 = 3887 := ⟨rfl, rfl⟩

/-- Leviticus 26:5 (Pym 62, 4937). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Yod, .Gimel],
    [.Lamed, .Kaf, .MemFinal],
    [.Dalet, .Yod, .Shin],
    [.Alef, .Tav],
    [.Bet, .Tsadi, .Yod, .Resh],
    [.Vav, .Bet, .Tsadi, .Yod, .Resh],
    [.Yod, .Shin, .Yod, .Gimel],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Het, .Mem, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Shin, .Bet, .Tav, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Bet, .Alef, .Resh, .Tsadi, .Kaf, .MemFinal]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 62 ∧ verseTotal .Hebrew v1_383 = 4937 := ⟨rfl, rfl⟩

/-- Leviticus 26:6 (Pym 62, 5311). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Kaf, .Bet, .Tav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Het, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Het, .Resh, .Bet],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .Tsadi, .Kaf, .MemFinal]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 62 ∧ verseTotal .Hebrew v1_384 = 5311 := ⟨rfl, rfl⟩

/-- Leviticus 26:7 (Pym 29, 1856). -/
def v1_385 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Dalet, .Pe, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 29 ∧ verseTotal .Hebrew v1_385 = 1856 := ⟨rfl, rfl⟩

/-- Leviticus 26:8 (Pym 52, 2181). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Dalet, .Pe, .Vav],
    [.Mem, .Kaf, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Mem, .Alef, .He],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Kaf, .MemFinal],
    [.Resh, .Bet, .Bet, .He],
    [.Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 52 ∧ verseTotal .Hebrew v1_386 = 2181 := ⟨rfl, rfl⟩

/-- Leviticus 26:9 (Pym 51, 4978). -/
def v1_387 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Pe, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Qof, .Yod, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 51 ∧ verseTotal .Hebrew v1_387 = 4978 := ⟨rfl, rfl⟩

/-- Leviticus 26:10 (Pym 30, 2634). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Yod, .Shin, .NunFinal],
    [.Nun, .Vav, .Shin, .NunFinal],
    [.Vav, .Yod, .Shin, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Dalet, .Shin],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef, .Vav]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 30 ∧ verseTotal .Hebrew v1_388 = 2634 := ⟨rfl, rfl⟩

/-- Leviticus 26:11 (Pym 31, 3215). -/
def v1_389 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Mem, .Shin, .Kaf, .Nun, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Gimel, .Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 31 ∧ verseTotal .Hebrew v1_389 = 3215 := ⟨rfl, rfl⟩

/-- Leviticus 26:12 (Pym 42, 3059). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 42 ∧ verseTotal .Hebrew v1_390 = 3059 := ⟨rfl, rfl⟩

/-- Leviticus 26:13 (Pym 75, 5278). -/
def v1_391 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .He, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Bet, .Resh],
    [.Mem, .Tet, .Tav],
    [.Ayin, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Alef, .Vav, .Lamed, .KafFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Qof, .Vav, .Mem, .Mem, .Yod, .Vav, .Tav]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 75 ∧ verseTotal .Hebrew v1_391 = 5278 := ⟨rfl, rfl⟩

/-- Leviticus 26:14 (Pym 32, 2780). -/
def v1_392 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 32 ∧ verseTotal .Hebrew v1_392 = 2780 := ⟨rfl, rfl⟩

/-- Leviticus 26:15 (Pym 63, 6597). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Het, .Qof, .Tav, .Yod],
    [.Tav, .Mem, .Alef, .Samekh, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tav, .Gimel, .Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Lamed, .He, .Pe, .Resh, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 63 ∧ verseTotal .Hebrew v1_393 = 6597 := ⟨rfl, rfl⟩

/-- Leviticus 26:16 (Pym 92, 7070). -/
def v1_394 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .He, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .He, .Lamed, .He],
    [.Alef, .Tav],
    [.He, .Shin, .Het, .Pe, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Dalet, .Het, .Tav],
    [.Mem, .Kaf, .Lamed, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Dalet, .Yod, .Bet, .Tav],
    [.Nun, .Pe, .Shin],
    [.Vav, .Zayin, .Resh, .Ayin, .Tav, .MemFinal],
    [.Lamed, .Resh, .Yod, .Qof],
    [.Zayin, .Resh, .Ayin, .Kaf, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .He, .Vav],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 92 ∧ verseTotal .Hebrew v1_394 = 7070 := ⟨rfl, rfl⟩

/-- Leviticus 26:17 (Pym 56, 3967). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Nun, .Gimel, .Pe, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Resh, .Dalet, .Vav],
    [.Bet, .Kaf, .MemFinal],
    [.Shin, .Nun, .Alef, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Samekh, .Tav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Resh, .Dalet, .PeFinal],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 56 ∧ verseTotal .Hebrew v1_395 = 3967 := ⟨rfl, rfl⟩

/-- Leviticus 26:18 (Pym 44, 3336). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Samekh, .Pe, .Tav, .Yod],
    [.Lamed, .Yod, .Samekh, .Resh, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 44 ∧ verseTotal .Hebrew v1_396 = 3336 := ⟨rfl, rfl⟩

/-- Leviticus 26:19 (Pym 46, 4593). -/
def v1_397 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Ayin, .Zayin, .Kaf, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Kaf, .Nun, .Het, .Shin, .He]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 46 ∧ verseTotal .Hebrew v1_397 = 4593 := ⟨rfl, rfl⟩

/-- Leviticus 26:20 (Pym 45, 3815). -/
def v1_398 : VerseOf .Hebrew := [
    [.Vav, .Tav, .MemFinal],
    [.Lamed, .Resh, .Yod, .Qof],
    [.Kaf, .Het, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Bet, .Vav, .Lamed, .He],
    [.Vav, .Ayin, .TsadiFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Pe, .Resh, .Yod, .Vav]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 45 ∧ verseTotal .Hebrew v1_398 = 3815 := ⟨rfl, rfl⟩

/-- Leviticus 26:21 (Pym 51, 3540). -/
def v1_399 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Qof, .Resh, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Bet, .Vav],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Samekh, .Pe, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Kaf, .He],
    [.Shin, .Bet, .Ayin],
    [.Kaf, .Het, .Tet, .Alef, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 51 ∧ verseTotal .Hebrew v1_399 = 3540 := ⟨rfl, rfl⟩
