/-!
# The Tapestry — Tanakh 13-Jer, part 2 of 4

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


/-- Jeremiah 16:11 (Pym 95, 6519). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Alef, .Tav, .Yod],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Vav]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 95 ∧ verseTotal .Hebrew v1_0 = 6519 := ⟨rfl, rfl⟩

/-- Jeremiah 16:12 (Pym 61, 5585). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.He, .Resh, .Ayin, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Nun, .Kaf, .MemFinal],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Resh, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .Vav],
    [.He, .Resh, .Ayin],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 61 ∧ verseTotal .Hebrew v1_1 = 5585 := ⟨rfl, rfl⟩

/-- Jeremiah 16:13 (Pym 93, 7129). -/
def v1_2 : VerseOf .Hebrew := [
    [.Vav, .He, .Tet, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Het, .Nun, .Yod, .Nun, .He]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 93 ∧ verseTotal .Hebrew v1_2 = 7129 := ⟨rfl, rfl⟩

/-- Jeremiah 16:14 (Pym 63, 3168). -/
def v1_3 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 63 ∧ verseTotal .Hebrew v1_3 = 3168 := ⟨rfl, rfl⟩

/-- Jeremiah 16:15 (Pym 83, 7186). -/
def v1_4 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Yod, .Het, .MemFinal],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 83 ∧ verseTotal .Hebrew v1_4 = 7186 := ⟨rfl, rfl⟩

/-- Jeremiah 16:16 (Pym 86, 3402). -/
def v1_5 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Dalet, .Vav, .Gimel, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Dalet, .Yod, .Gimel, .Vav, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Shin, .Lamed, .Het],
    [.Lamed, .Resh, .Bet, .Yod, .MemFinal],
    [.Tsadi, .Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Dalet, .Vav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Resh],
    [.Vav, .Mem, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Ayin, .He],
    [.Vav, .Mem, .Nun, .Qof, .Yod, .Qof, .Yod],
    [.He, .Samekh, .Lamed, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 86 ∧ verseTotal .Hebrew v1_5 = 3402 := ⟨rfl, rfl⟩

/-- Jeremiah 16:17 (Pym 47, 2266). -/
def v1_6 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Tav, .Resh, .Vav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tsadi, .Pe, .NunFinal],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 47 ∧ verseTotal .Hebrew v1_6 = 2266 := ⟨rfl, rfl⟩

/-- Jeremiah 16:18 (Pym 71, 6239). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Mem, .Tav, .Yod],
    [.Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Mem, .Shin, .Nun, .He],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Het, .Lamed, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Bet, .Nun, .Bet, .Lamed, .Tav],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .He, .MemFinal],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Yod]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 71 ∧ verseTotal .Hebrew v1_7 = 6239 := ⟨rfl, rfl⟩

/-- Jeremiah 16:19 (Pym 81, 3147). -/
def v1_8 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Zayin, .Yod],
    [.Vav, .Mem, .Ayin, .Zayin, .Yod],
    [.Vav, .Mem, .Nun, .Vav, .Samekh, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Resh, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Mem, .Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .KafFinal],
    [.Shin, .Qof, .Resh],
    [.Nun, .Het, .Lamed, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.He, .Bet, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .MemFinal],
    [.Mem, .Vav, .Ayin, .Yod, .Lamed]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 81 ∧ verseTotal .Hebrew v1_8 = 3147 := ⟨rfl, rfl⟩

/-- Jeremiah 16:20 (Pym 26, 730). -/
def v1_9 : VerseOf .Hebrew := [
    [.He, .Yod, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 26 ∧ verseTotal .Hebrew v1_9 = 730 := ⟨rfl, rfl⟩

/-- Jeremiah 16:21 (Pym 55, 3076). -/
def v1_10 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Vav, .Dalet, .Yod, .Ayin, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Vav, .Dalet, .Yod, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .Yod],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 55 ∧ verseTotal .Hebrew v1_10 = 3076 := ⟨rfl, rfl⟩

/-- Jeremiah 17:1 (Pym 59, 4233). -/
def v1_11 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Tav, .Vav, .Bet, .He],
    [.Bet, .Ayin, .Tet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Bet, .Tsadi, .Pe, .Resh, .NunFinal],
    [.Shin, .Mem, .Yod, .Resh],
    [.Het, .Resh, .Vav, .Shin, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Vav, .Het],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .Lamed, .Qof, .Resh, .Nun, .Vav, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 59 ∧ verseTotal .Hebrew v1_11 = 4233 := ⟨rfl, rfl⟩

/-- Jeremiah 17:2 (Pym 44, 3051). -/
def v1_12 : VerseOf .Hebrew := [
    [.Kaf, .Zayin, .Kaf, .Resh],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.He, .Gimel, .Bet, .He, .Vav, .Tav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 44 ∧ verseTotal .Hebrew v1_12 = 3051 := ⟨rfl, rfl⟩

/-- Jeremiah 17:3 (Pym 47, 3082). -/
def v1_13 : VerseOf .Hebrew := [
    [.He, .Resh, .Resh, .Yod],
    [.Bet, .Shin, .Dalet, .He],
    [.Het, .Yod, .Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Bet, .Zayin],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Mem, .Tav, .Yod, .KafFinal],
    [.Bet, .Het, .Tet, .Alef, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 47 ∧ verseTotal .Hebrew v1_13 = 3082 := ⟨rfl, rfl⟩

/-- Jeremiah 17:4 (Pym 75, 6723). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tet, .Tav, .He],
    [.Vav, .Bet, .KafFinal],
    [.Mem, .Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Ayin, .Bet, .Dalet, .Tav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Shin],
    [.Qof, .Dalet, .Het, .Tav, .MemFinal],
    [.Bet, .Alef, .Pe, .Yod],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Vav, .Qof, .Dalet]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 75 ∧ verseTotal .Hebrew v1_14 = 6723 := ⟨rfl, rfl⟩

/-- Jeremiah 17:5 (Pym 52, 3053). -/
def v1_15 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .Vav, .Resh],
    [.He, .Gimel, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Tet, .Het],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Mem, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Lamed, .Bet, .Vav]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 52 ∧ verseTotal .Hebrew v1_15 = 3053 := ⟨rfl, rfl⟩

/-- Jeremiah 17:6 (Pym 57, 3379). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Ayin, .Resh, .Ayin, .Resh],
    [.Bet, .Ayin, .Resh, .Bet, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Vav, .Alef],
    [.Tet, .Vav, .Bet],
    [.Vav, .Shin, .Kaf, .NunFinal],
    [.Het, .Resh, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Lamed, .Het, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 57 ∧ verseTotal .Hebrew v1_16 = 3379 := ⟨rfl, rfl⟩

/-- Jeremiah 17:7 (Pym 33, 1113). -/
def v1_17 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.He, .Gimel, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Tet, .Het],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Tet, .Het, .Vav]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 33 ∧ verseTotal .Hebrew v1_17 = 1113 := ⟨rfl, rfl⟩

/-- Jeremiah 17:8 (Pym 87, 6298). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Ayin, .TsadiFinal],
    [.Shin, .Tav, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Vav, .Bet, .Lamed],
    [.Yod, .Shin, .Lamed, .Het],
    [.Shin, .Resh, .Shin, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Alef],
    [.Het, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Lamed, .He, .Vav],
    [.Resh, .Ayin, .Nun, .NunFinal],
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Bet, .Tsadi, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Alef, .Gimel],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Shin],
    [.Mem, .Ayin, .Shin, .Vav, .Tav],
    [.Pe, .Resh, .Yod]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 87 ∧ verseTotal .Hebrew v1_18 = 6298 := ⟨rfl, rfl⟩

/-- Jeremiah 17:9 (Pym 23, 858). -/
def v1_19 : VerseOf .Hebrew := [
    [.Ayin, .Qof, .Bet],
    [.He, .Lamed, .Bet],
    [.Mem, .Kaf, .Lamed],
    [.Vav, .Alef, .Nun, .Shin],
    [.He, .Vav, .Alef],
    [.Mem, .Yod],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 23 ∧ verseTotal .Hebrew v1_19 = 858 := ⟨rfl, rfl⟩

/-- Jeremiah 17:10 (Pym 43, 2876). -/
def v1_20 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Qof, .Resh],
    [.Lamed, .Bet],
    [.Bet, .Het, .NunFinal],
    [.Kaf, .Lamed, .Yod, .Vav, .Tav],
    [.Vav, .Lamed, .Tav, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Dalet, .Resh, .Kaf, .Vav],
    [.Kaf, .Pe, .Resh, .Yod],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Vav]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 43 ∧ verseTotal .Hebrew v1_20 = 2876 := ⟨rfl, rfl⟩

/-- Jeremiah 17:11 (Pym 54, 3058). -/
def v1_21 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef],
    [.Dalet, .Gimel, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Dalet],
    [.Ayin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Bet, .Het, .Tsadi, .Yod],
    [.Yod, .Mem, .Vav],
    [.Yod, .Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Vav, .Bet, .Alef, .Het, .Resh, .Yod, .Tav, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Bet, .Lamed]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 54 ∧ verseTotal .Hebrew v1_21 = 3058 := ⟨rfl, rfl⟩

/-- Jeremiah 17:12 (Pym 27, 1682). -/
def v1_22 : VerseOf .Hebrew := [
    [.Kaf, .Samekh, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Qof, .Dalet, .Shin, .Nun, .Vav]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 27 ∧ verseTotal .Hebrew v1_22 = 1682 := ⟨rfl, rfl⟩

/-- Jeremiah 17:13 (Pym 61, 3258). -/
def v1_23 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Zayin, .Bet, .Yod, .KafFinal],
    [.Yod, .Bet, .Shin, .Vav],
    [.Yod, .Samekh, .Vav, .Resh, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Kaf, .Tav, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Mem, .Qof, .Vav, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 61 ∧ verseTotal .Hebrew v1_23 = 3258 := ⟨rfl, rfl⟩

/-- Jeremiah 17:14 (Pym 37, 2775). -/
def v1_24 : VerseOf .Hebrew := [
    [.Resh, .Pe, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Resh, .Pe, .Alef],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Vav, .Shin, .Ayin, .He],
    [.Kaf, .Yod],
    [.Tav, .He, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .He]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 37 ∧ verseTotal .Hebrew v1_24 = 2775 := ⟨rfl, rfl⟩

/-- Jeremiah 17:15 (Pym 30, 760). -/
def v1_25 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.He, .Mem, .He],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Bet, .Vav, .Alef],
    [.Nun, .Alef]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 30 ∧ verseTotal .Hebrew v1_25 = 760 := ⟨rfl, rfl⟩

/-- Jeremiah 17:16 (Pym 61, 4510). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tsadi, .Tav, .Yod],
    [.Mem, .Resh, .Ayin, .He],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Alef, .Nun, .Vav, .Shin],
    [.Lamed, .Alef],
    [.He, .Tav, .Alef, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Mem, .Vav, .Tsadi, .Alef],
    [.Shin, .Pe, .Tav, .Yod],
    [.Nun, .Kaf, .Het],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.He, .Yod, .He]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 61 ∧ verseTotal .Hebrew v1_26 = 4510 := ⟨rfl, rfl⟩

/-- Jeremiah 17:17 (Pym 27, 1831). -/
def v1_27 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Mem, .Het, .Tav, .He],
    [.Mem, .Het, .Samekh, .Yod],
    [.Alef, .Tav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 27 ∧ verseTotal .Hebrew v1_27 = 1831 := ⟨rfl, rfl⟩

/-- Jeremiah 17:18 (Pym 64, 4009). -/
def v1_28 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Shin, .Vav],
    [.Resh, .Dalet, .Pe, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Bet, .Shin, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .Het, .Tav, .Vav],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Het, .Tav, .He],
    [.Alef, .Nun, .Yod],
    [.He, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Mem, .Shin, .Nun, .He],
    [.Shin, .Bet, .Resh, .Vav, .NunFinal],
    [.Shin, .Bet, .Resh, .MemFinal]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 64 ∧ verseTotal .Hebrew v1_28 = 4009 := ⟨rfl, rfl⟩

/-- Jeremiah 17:19 (Pym 71, 4156). -/
def v1_29 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Mem, .Dalet, .Tav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Bet, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 71 ∧ verseTotal .Hebrew v1_29 = 4156 := ⟨rfl, rfl⟩

/-- Jeremiah 17:20 (Pym 66, 3282). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 66 ∧ verseTotal .Hebrew v1_30 = 3282 := ⟨rfl, rfl⟩

/-- Jeremiah 17:21 (Pym 58, 5223). -/
def v1_31 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Pe, .Shin, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Alef, .Vav],
    [.Mem, .Shin, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .He, .Bet, .Alef, .Tav, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 58 ∧ verseTotal .Hebrew v1_31 = 5223 := ⟨rfl, rfl⟩

/-- Jeremiah 17:22 (Pym 73, 7058). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Mem, .Shin, .Alef],
    [.Mem, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Vav, .Qof, .Dalet, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 73 ∧ verseTotal .Hebrew v1_32 = 7058 := ⟨rfl, rfl⟩

/-- Jeremiah 17:23 (Pym 52, 4402). -/
def v1_33 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Tet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .MemFinal],
    [.Vav, .Yod, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Pe, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Vav, .Mem, .Ayin],
    [.Vav, .Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Qof, .Het, .Tav],
    [.Mem, .Vav, .Samekh, .Resh]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 52 ∧ verseTotal .Hebrew v1_33 = 4402 := ⟨rfl, rfl⟩

/-- Jeremiah 17:24 (Pym 90, 7382). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Tav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Bet, .Yod, .Alef],
    [.Mem, .Shin, .Alef],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Lamed, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Bet, .He],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 90 ∧ verseTotal .Hebrew v1_34 = 7382 := ⟨rfl, rfl⟩

/-- Jeremiah 17:25 (Pym 102, 6291). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Resh, .Kaf, .Bet, .Yod, .MemFinal],
    [.Bet, .Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .Shin, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 102 ∧ verseTotal .Hebrew v1_35 = 6291 := ⟨rfl, rfl⟩

/-- Jeremiah 17:26 (Pym 98, 4291). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Mem, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Mem, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Shin, .Pe, .Lamed, .He],
    [.Vav, .Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Vav, .Mem, .NunFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Mem, .Bet, .Alef, .Yod, .MemFinal],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Zayin, .Bet, .Het],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Bet, .Vav, .Nun, .He],
    [.Vav, .Mem, .Bet, .Alef, .Yod],
    [.Tav, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 98 ∧ verseTotal .Hebrew v1_36 = 4291 := ⟨rfl, rfl⟩

/-- Jeremiah 17:27 (Pym 97, 9203). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Alef, .Tav],
    [.Mem, .Shin, .Alef],
    [.Vav, .Bet, .Alef],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .He, .Tsadi, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 97 ∧ verseTotal .Hebrew v1_37 = 9203 := ⟨rfl, rfl⟩

/-- Jeremiah 18:1 (Pym 29, 1772). -/
def v1_38 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 29 ∧ verseTotal .Hebrew v1_38 = 1772 := ⟨rfl, rfl⟩

/-- Jeremiah 18:2 (Pym 32, 2898). -/
def v1_39 : VerseOf .Hebrew := [
    [.Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Yod, .Vav, .Tsadi, .Resh],
    [.Vav, .Shin, .Mem, .He],
    [.Alef, .Shin, .Mem, .Yod, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 32 ∧ verseTotal .Hebrew v1_39 = 2898 := ⟨rfl, rfl⟩

/-- Jeremiah 18:3 (Pym 33, 1685). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Yod, .Vav, .Tsadi, .Resh],
    [.Vav, .He, .Nun, .He, .Vav],
    [.Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 33 ∧ verseTotal .Hebrew v1_40 = 1685 := ⟨rfl, rfl⟩

/-- Jeremiah 18:4 (Pym 67, 5558). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Het, .Tav],
    [.He, .Kaf, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Bet, .Het, .Mem, .Resh],
    [.Bet, .Yod, .Dalet],
    [.He, .Yod, .Vav, .Tsadi, .Resh],
    [.Vav, .Shin, .Bet],
    [.Vav, .Yod, .Ayin, .Shin, .He, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.Alef, .Het, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Yod, .Vav, .Tsadi, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 67 ∧ verseTotal .Hebrew v1_41 = 5558 := ⟨rfl, rfl⟩

/-- Jeremiah 18:5 (Pym 19, 581). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Vav, .Resh]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 19 ∧ verseTotal .Hebrew v1_42 = 581 := ⟨rfl, rfl⟩

/-- Jeremiah 18:6 (Pym 70, 4547). -/
def v1_43 : VerseOf .Hebrew := [
    [.He, .Kaf, .Yod, .Vav, .Tsadi, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Kaf, .Het, .Mem, .Resh],
    [.Bet, .Yod, .Dalet],
    [.He, .Yod, .Vav, .Tsadi, .Resh],
    [.Kaf, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 70 ∧ verseTotal .Hebrew v1_43 = 4547 := ⟨rfl, rfl⟩

/-- Jeremiah 18:7 (Pym 38, 2266). -/
def v1_44 : VerseOf .Hebrew := [
    [.Resh, .Gimel, .Ayin],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Nun, .Tav, .Vav, .Shin],
    [.Vav, .Lamed, .Nun, .Tav, .Vav, .TsadiFinal],
    [.Vav, .Lamed, .He, .Alef, .Bet, .Yod, .Dalet]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 38 ∧ verseTotal .Hebrew v1_44 = 2266 := ⟨rfl, rfl⟩

/-- Jeremiah 18:8 (Pym 55, 5255). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Resh, .Ayin, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Bet, .Tav, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Vav]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 55 ∧ verseTotal .Hebrew v1_45 = 5255 := ⟨rfl, rfl⟩

/-- Jeremiah 18:9 (Pym 30, 1493). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Gimel, .Ayin],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Bet, .Nun, .Tav],
    [.Vav, .Lamed, .Nun, .Tet, .Ayin]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 30 ∧ verseTotal .Hebrew v1_46 = 1493 := ⟨rfl, rfl⟩

/-- Jeremiah 18:10 (Pym 57, 4105). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.He, .Resh, .Ayin, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed, .Yod],
    [.Vav, .Nun, .Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .He, .Yod, .Tet, .Yod, .Bet],
    [.Alef, .Vav, .Tav, .Vav]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 57 ∧ verseTotal .Hebrew v1_47 = 4105 := ⟨rfl, rfl⟩

/-- Jeremiah 18:11 (Pym 118, 6275). -/
def v1_48 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Mem, .Resh],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Het, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Het, .Shin, .Bet, .He],
    [.Shin, .Vav, .Bet, .Vav],
    [.Nun, .Alef],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .He, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 118 ∧ verseTotal .Hebrew v1_48 = 6275 := ⟨rfl, rfl⟩

/-- Jeremiah 18:12 (Pym 46, 3942). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Vav, .Alef, .Shin],
    [.Kaf, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Nun, .Lamed, .KafFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Shin, .Resh, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .Vav],
    [.He, .Resh, .Ayin],
    [.Nun, .Ayin, .Shin, .He]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 46 ∧ verseTotal .Hebrew v1_49 = 3942 := ⟨rfl, rfl⟩

/-- Jeremiah 18:13 (Pym 54, 4726). -/
def v1_50 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Alef, .Lamed, .Vav],
    [.Nun, .Alef],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Kaf, .Alef, .Lamed, .He],
    [.Shin, .Ayin, .Resh, .Resh, .Tav],
    [.Ayin, .Shin, .Tav, .He],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 54 ∧ verseTotal .Hebrew v1_50 = 4726 := ⟨rfl, rfl⟩

/-- Jeremiah 18:14 (Pym 44, 2862). -/
def v1_51 : VerseOf .Hebrew := [
    [.He, .Yod, .Ayin, .Zayin, .Bet],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Shin, .Dalet, .Yod],
    [.Shin, .Lamed, .Gimel],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Alef, .MemFinal],
    [.Yod, .Nun, .Tav, .Shin, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .Yod, .MemFinal],
    [.Nun, .Vav, .Zayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 44 ∧ verseTotal .Hebrew v1_51 = 2862 := ⟨rfl, rfl⟩

/-- Jeremiah 18:15 (Pym 62, 4125). -/
def v1_52 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Kaf, .Het, .Nun, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Shin, .Vav, .Alef],
    [.Yod, .Qof, .Tet, .Resh, .Vav],
    [.Vav, .Yod, .Kaf, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .He, .MemFinal],
    [.Shin, .Bet, .Yod, .Lamed, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Nun, .Tav, .Yod, .Bet, .Vav, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.Lamed, .Alef],
    [.Samekh, .Lamed, .Vav, .Lamed, .He]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 62 ∧ verseTotal .Hebrew v1_52 = 4125 := ⟨rfl, rfl⟩

/-- Jeremiah 18:16 (Pym 44, 3616). -/
def v1_53 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Shin, .Resh, .Vav, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Yod, .Shin, .MemFinal],
    [.Vav, .Yod, .Nun, .Yod, .Dalet],
    [.Bet, .Resh, .Alef, .Shin, .Vav]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 44 ∧ verseTotal .Hebrew v1_53 = 3616 := ⟨rfl, rfl⟩

/-- Jeremiah 18:17 (Pym 43, 1720). -/
def v1_54 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Vav, .Het],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Alef, .Pe, .Yod, .Tsadi, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet],
    [.Ayin, .Resh, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Resh, .Alef, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .MemFinal]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 43 ∧ verseTotal .Hebrew v1_54 = 1720 := ⟨rfl, rfl⟩

/-- Jeremiah 18:18 (Pym 93, 4943). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Het, .Shin, .Bet, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Bet, .Dalet],
    [.Tav, .Vav, .Resh, .He],
    [.Mem, .Kaf, .He, .NunFinal],
    [.Vav, .Ayin, .Tsadi, .He],
    [.Mem, .Het, .Kaf, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Mem, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Kaf, .He, .Vav],
    [.Bet, .Lamed, .Shin, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Nun, .Qof, .Shin, .Yod, .Bet, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 93 ∧ verseTotal .Hebrew v1_55 = 4943 := ⟨rfl, rfl⟩

/-- Jeremiah 18:19 (Pym 26, 1303). -/
def v1_56 : VerseOf .Hebrew := [
    [.He, .Qof, .Shin, .Yod, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Yod, .Resh, .Yod, .Bet, .Yod]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 26 ∧ verseTotal .Hebrew v1_56 = 1303 := ⟨rfl, rfl⟩

/-- Jeremiah 18:20 (Pym 68, 4790). -/
def v1_57 : VerseOf .Hebrew := [
    [.He, .Yod, .Shin, .Lamed, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Tet, .Vav, .Bet, .He],
    [.Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.Kaf, .Resh, .Vav],
    [.Shin, .Vav, .Het, .He],
    [.Lamed, .Nun, .Pe, .Shin, .Yod],
    [.Zayin, .Kaf, .Resh],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Tet, .Vav, .Bet, .He],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Het, .Mem, .Tav, .KafFinal],
    [.Mem, .He, .MemFinal]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 68 ∧ verseTotal .Hebrew v1_57 = 4790 := ⟨rfl, rfl⟩

/-- Jeremiah 18:21 (Pym 89, 5901). -/
def v1_58 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Tav, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Ayin, .Bet],
    [.Vav, .He, .Gimel, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Tav, .He, .Yod, .Nun, .He],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Shin, .Kaf, .Lamed, .Vav, .Tav],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.He, .Resh, .Gimel, .Yod],
    [.Mem, .Vav, .Tav],
    [.Bet, .Het, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Mem, .Kaf, .Yod],
    [.Het, .Resh, .Bet],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 89 ∧ verseTotal .Hebrew v1_58 = 5901 := ⟨rfl, rfl⟩

/-- Jeremiah 18:22 (Pym 62, 3870). -/
def v1_59 : VerseOf .Hebrew := [
    [.Tav, .Shin, .Mem, .Ayin],
    [.Zayin, .Ayin, .Qof, .He],
    [.Mem, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Dalet],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Resh, .Vav],
    [.Shin, .Yod, .Het, .He],
    [.Lamed, .Lamed, .Kaf, .Dalet, .Nun, .Yod],
    [.Vav, .Pe, .Het, .Yod, .MemFinal],
    [.Tet, .Mem, .Nun, .Vav],
    [.Lamed, .Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 62 ∧ verseTotal .Hebrew v1_59 = 3870 := ⟨rfl, rfl⟩

/-- Jeremiah 18:23 (Pym 84, 6391). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Het, .Yod],
    [.Vav, .He, .Yod, .Vav],
    [.Mem, .Kaf, .Shin, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Ayin, .Tav],
    [.Alef, .Pe, .KafFinal],
    [.Ayin, .Shin, .He],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 84 ∧ verseTotal .Hebrew v1_60 = 6391 := ⟨rfl, rfl⟩

/-- Jeremiah 19:1 (Pym 50, 2608). -/
def v1_61 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Qof, .Nun, .Yod, .Tav],
    [.Bet, .Qof, .Bet, .Qof],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.Het, .Resh, .Shin],
    [.Vav, .Mem, .Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Mem, .Zayin, .Qof, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 50 ∧ verseTotal .Hebrew v1_61 = 2608 := ⟨rfl, rfl⟩

/-- Jeremiah 19:2 (Pym 56, 5415). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Tav],
    [.Alef, .Lamed],
    [.Gimel, .Yod, .Alef],
    [.Bet, .NunFinal],
    [.He, .Nun, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Resh, .Samekh, .Vav, .Tav],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 56 ∧ verseTotal .Hebrew v1_62 = 5415 := ⟨rfl, rfl⟩

/-- Jeremiah 19:3 (Pym 99, 6083). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .Ayin, .He],
    [.Tav, .Tsadi, .Lamed, .Nun, .He],
    [.Alef, .Zayin, .Nun, .Yod, .Vav]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 99 ∧ verseTotal .Hebrew v1_63 = 6083 := ⟨rfl, rfl⟩

/-- Jeremiah 19:4 (Pym 98, 4639). -/
def v1_64 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Vav, .Yod, .Nun, .Kaf, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Qof, .Tet, .Resh, .Vav],
    [.Bet, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod, .MemFinal]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 98 ∧ verseTotal .Hebrew v1_64 = 4639 := ⟨rfl, rfl⟩

/-- Jeremiah 19:5 (Pym 66, 5464). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Lamed, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Lamed, .Tav, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Yod]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 66 ∧ verseTotal .Hebrew v1_65 = 5464 := ⟨rfl, rfl⟩

/-- Jeremiah 19:6 (Pym 64, 2446). -/
def v1_66 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Vav, .Dalet],
    [.He, .Tav, .Pe, .Tav],
    [.Vav, .Gimel, .Yod, .Alef],
    [.Bet, .NunFinal],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Gimel, .Yod, .Alef],
    [.He, .He, .Resh, .Gimel, .He]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 64 ∧ verseTotal .Hebrew v1_66 = 2446 := ⟨rfl, rfl⟩

/-- Jeremiah 19:7 (Pym 100, 7541). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .He, .Mem, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 100 ∧ verseTotal .Hebrew v1_67 = 7541 := ⟨rfl, rfl⟩

/-- Jeremiah 19:8 (Pym 50, 4889). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Lamed, .Shin, .Resh, .Qof, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Yod, .Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .Qof],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .Tav, .He]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 50 ∧ verseTotal .Hebrew v1_68 = 4889 := ⟨rfl, rfl⟩

/-- Jeremiah 19:9 (Pym 84, 6475). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Kaf, .Lamed, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Bet, .Shin, .Resh],
    [.Resh, .Ayin, .He, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Bet, .Mem, .Tsadi, .Vav, .Qof],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Yod, .Qof, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .MemFinal]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 84 ∧ verseTotal .Hebrew v1_69 = 6475 := ⟨rfl, rfl⟩

/-- Jeremiah 19:10 (Pym 31, 2230). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Resh, .Tav],
    [.He, .Bet, .Qof, .Bet, .Qof],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .KafFinal]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 31 ∧ verseTotal .Hebrew v1_70 = 2230 := ⟨rfl, rfl⟩

/-- Jeremiah 19:11 (Pym 108, 8344). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Kaf, .Kaf, .He],
    [.Alef, .Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.He, .Yod, .Vav, .Tsadi, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Resh, .Pe, .He],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Bet, .Tav, .Pe, .Tav],
    [.Yod, .Qof, .Bet, .Resh, .Vav],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Qof, .Bet, .Vav, .Resh]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 108 ∧ verseTotal .Hebrew v1_71 = 8344 := ⟨rfl, rfl⟩

/-- Jeremiah 19:12 (Pym 47, 4001). -/
def v1_72 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Yod, .Vav, .Shin, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Tav, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Tav, .Pe, .Tav]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 47 ∧ verseTotal .Hebrew v1_72 = 4001 := ⟨rfl, rfl⟩

/-- Jeremiah 19:13 (Pym 95, 5897). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Bet, .Tav, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Tav, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Tav, .Pe, .Tav],
    [.He, .Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Qof, .Tet, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Gimel, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .KafFinal],
    [.Nun, .Samekh, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 95 ∧ verseTotal .Hebrew v1_73 = 5897 := ⟨rfl, rfl⟩

/-- Jeremiah 19:14 (Pym 61, 3835). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .He, .Tav, .Pe, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .MemFinal],
    [.Lamed, .He, .Nun, .Bet, .Alef],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 61 ∧ verseTotal .Hebrew v1_74 = 3835 := ⟨rfl, rfl⟩

/-- Jeremiah 19:15 (Pym 96, 7415). -/
def v1_75 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.He, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Pe, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 96 ∧ verseTotal .Hebrew v1_75 = 7415 := ⟨rfl, rfl⟩

/-- Jeremiah 20:1 (Pym 62, 3540). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Pe, .Qof, .Yod, .Dalet],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Nun, .Bet, .Alef],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 62 ∧ verseTotal .Hebrew v1_76 = 3540 := ⟨rfl, rfl⟩

/-- Jeremiah 20:2 (Pym 66, 5235). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .He],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 66 ∧ verseTotal .Hebrew v1_77 = 5235 := ⟨rfl, rfl⟩

/-- Jeremiah 20:3 (Pym 79, 5053). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .NunFinal],
    [.He, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Alef],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Gimel, .Vav, .Resh],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 79 ∧ verseTotal .Hebrew v1_78 = 5053 := ⟨rfl, rfl⟩

/-- Jeremiah 20:4 (Pym 99, 4119). -/
def v1_79 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .Nun, .KafFinal],
    [.Lamed, .Mem, .Gimel, .Vav, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .He, .Bet, .Yod, .KafFinal],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Resh, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .He, .Gimel, .Lamed, .MemFinal],
    [.Bet, .Bet, .Lamed, .He],
    [.Vav, .He, .Kaf, .MemFinal],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 99 ∧ verseTotal .Hebrew v1_79 = 4119 := ⟨rfl, rfl⟩

/-- Jeremiah 20:5 (Pym 94, 5652). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Samekh, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Gimel, .Yod, .Ayin, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Zayin, .Zayin, .Vav, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het, .Vav, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 94 ∧ verseTotal .Hebrew v1_80 = 5652 := ⟨rfl, rfl⟩

/-- Jeremiah 20:6 (Pym 75, 7406). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Bet, .Shin, .Bet, .Yod],
    [.Vav, .Bet, .Bet, .Lamed],
    [.Tav, .Bet, .Vav, .Alef],
    [.Vav, .Shin, .MemFinal],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Shin, .MemFinal],
    [.Tav, .Qof, .Bet, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .He, .Bet, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Bet, .Alef, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Shin, .Qof, .Resh]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 75 ∧ verseTotal .Hebrew v1_81 = 7406 := ⟨rfl, rfl⟩

/-- Jeremiah 20:7 (Pym 49, 3688). -/
def v1_82 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Yod, .Tav, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Pe, .Tav],
    [.Het, .Zayin, .Qof, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .Vav, .Kaf, .Lamed],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Shin, .Het, .Vav, .Qof],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.Lamed, .Ayin, .Gimel],
    [.Lamed, .Yod]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 49 ∧ verseTotal .Hebrew v1_82 = 3688 := ⟨rfl, rfl⟩

/-- Jeremiah 20:8 (Pym 53, 2171). -/
def v1_83 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Zayin, .Ayin, .Qof],
    [.Het, .Mem, .Samekh],
    [.Vav, .Shin, .Dalet],
    [.Alef, .Qof, .Resh, .Alef],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Lamed, .Het, .Resh, .Pe, .He],
    [.Vav, .Lamed, .Qof, .Lamed, .Samekh],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 53 ∧ verseTotal .Hebrew v1_83 = 2171 := ⟨rfl, rfl⟩

/-- Jeremiah 20:9 (Pym 70, 4380). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Zayin, .Kaf, .Resh, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Shin, .Mem, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Lamed, .Bet, .Yod],
    [.Kaf, .Alef, .Shin],
    [.Bet, .Ayin, .Resh, .Tav],
    [.Ayin, .Tsadi, .Resh],
    [.Bet, .Ayin, .Tsadi, .Mem, .Tav, .Yod],
    [.Vav, .Nun, .Lamed, .Alef, .Yod, .Tav, .Yod],
    [.Kaf, .Lamed, .Kaf, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 70 ∧ verseTotal .Hebrew v1_84 = 4380 := ⟨rfl, rfl⟩

/-- Jeremiah 20:10 (Pym 85, 5217). -/
def v1_85 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Dalet, .Bet, .Tav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Gimel, .Vav, .Resh],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Vav, .Nun, .Gimel, .Yod, .Dalet, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Vav, .Shin],
    [.Shin, .Lamed, .Vav, .Mem, .Yod],
    [.Shin, .Mem, .Resh, .Yod],
    [.Tsadi, .Lamed, .Ayin, .Yod],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Pe, .Tav, .He],
    [.Vav, .Nun, .Vav, .Kaf, .Lamed, .He],
    [.Lamed, .Vav],
    [.Vav, .Nun, .Qof, .Het, .He],
    [.Nun, .Qof, .Mem, .Tav, .Nun, .Vav],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 85 ∧ verseTotal .Hebrew v1_85 = 5217 := ⟨rfl, rfl⟩

/-- Jeremiah 20:11 (Pym 68, 4163). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .Yod],
    [.Kaf, .Gimel, .Bet, .Vav, .Resh],
    [.Ayin, .Resh, .Yod, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Resh, .Dalet, .Pe, .Yod],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Shin, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Shin, .Kaf, .Yod, .Lamed, .Vav],
    [.Kaf, .Lamed, .Mem, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Het]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 68 ∧ verseTotal .Hebrew v1_86 = 4163 := ⟨rfl, rfl⟩

/-- Jeremiah 20:12 (Pym 57, 3574). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Het, .NunFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Resh, .Alef, .He],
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
theorem v1_87_pair : verseCount .Hebrew v1_87 = 57 ∧ verseTotal .Hebrew v1_87 = 3574 := ⟨rfl, rfl⟩

/-- Jeremiah 20:13 (Pym 43, 2549). -/
def v1_88 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 43 ∧ verseTotal .Hebrew v1_88 = 2549 := ⟨rfl, rfl⟩

/-- Jeremiah 20:14 (Pym 42, 2827). -/
def v1_89 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod],
    [.Bet, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .Tav, .Nun, .Yod],
    [.Alef, .Mem, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Yod],
    [.Bet, .Resh, .Vav, .KafFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 42 ∧ verseTotal .Hebrew v1_89 = 2827 := ⟨rfl, rfl⟩

/-- Jeremiah 20:15 (Pym 41, 3491). -/
def v1_90 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Resh],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Lamed, .Dalet],
    [.Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh],
    [.Shin, .Mem, .Het],
    [.Shin, .Mem, .Het, .He, .Vav]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 41 ∧ verseTotal .Hebrew v1_90 = 3491 := ⟨rfl, rfl⟩

/-- Jeremiah 20:16 (Pym 59, 3872). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Het, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Zayin, .Ayin, .Qof, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Bet, .Ayin, .Tav],
    [.Tsadi, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 59 ∧ verseTotal .Hebrew v1_91 = 3872 := ⟨rfl, rfl⟩

/-- Jeremiah 20:17 (Pym 40, 3560). -/
def v1_92 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Vav, .Tav, .Tav, .Nun, .Yod],
    [.Mem, .Resh, .Het, .MemFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Yod],
    [.Alef, .Mem, .Yod],
    [.Qof, .Bet, .Resh, .Yod],
    [.Vav, .Resh, .Het, .Mem, .He],
    [.He, .Resh, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 40 ∧ verseTotal .Hebrew v1_92 = 3560 := ⟨rfl, rfl⟩

/-- Jeremiah 20:18 (Pym 39, 2574). -/
def v1_93 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Mem, .Resh, .Het, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Tav, .Yod],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .Yod, .Gimel, .Vav, .NunFinal],
    [.Vav, .Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Bet, .Shin, .Tav],
    [.Yod, .Mem, .Yod]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 39 ∧ verseTotal .Hebrew v1_93 = 2574 := ⟨rfl, rfl⟩

/-- Jeremiah 21:1 (Pym 80, 4820). -/
def v1_94 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Pe, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 80 ∧ verseTotal .Hebrew v1_94 = 4820 := ⟨rfl, rfl⟩

/-- Jeremiah 21:2 (Pym 80, 4030). -/
def v1_95 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Shin],
    [.Nun, .Alef],
    [.Bet, .Ayin, .Dalet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .Nun, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Nun, .Pe, .Lamed, .Alef, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 80 ∧ verseTotal .Hebrew v1_95 = 4030 := ⟨rfl, rfl⟩

/-- Jeremiah 21:3 (Pym 31, 1576). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 31 ∧ verseTotal .Hebrew v1_96 = 1576 := ⟨rfl, rfl⟩

/-- Jeremiah 21:4 (Pym 117, 7642). -/
def v1_97 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Samekh, .Bet],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.He, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Het, .Vav, .Mem, .He],
    [.Vav, .Alef, .Samekh, .Pe, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 117 ∧ verseTotal .Hebrew v1_97 = 7642 := ⟨rfl, rfl⟩

/-- Jeremiah 21:5 (Pym 50, 2044). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Bet, .Alef, .PeFinal],
    [.Vav, .Bet, .Het, .Mem, .He],
    [.Vav, .Bet, .Qof, .Tsadi, .PeFinal],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 50 ∧ verseTotal .Hebrew v1_98 = 2044 := ⟨rfl, rfl⟩

/-- Jeremiah 21:6 (Pym 48, 3506). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .He, .Mem, .He],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .Mem, .Tav, .Vav]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 48 ∧ verseTotal .Hebrew v1_99 = 3506 := ⟨rfl, rfl⟩

/-- Jeremiah 21:7 (Pym 160, 8145). -/
def v1_100 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh, .Bet],
    [.Vav, .Mem, .NunFinal],
    [.He, .Resh, .Ayin, .Bet],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .He, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Het, .Vav, .Samekh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Mem, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Het, .MemFinal]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 160 ∧ verseTotal .Hebrew v1_100 = 8145 := ⟨rfl, rfl⟩

/-- Jeremiah 21:8 (Pym 55, 3727). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Mem, .Vav, .Tav]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 55 ∧ verseTotal .Hebrew v1_101 = 3727 := ⟨rfl, rfl⟩

/-- Jeremiah 21:9 (Pym 77, 4773). -/
def v1_102 : VerseOf .Hebrew := [
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Yod, .Vav, .Tsadi, .Alef],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.He, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Yod, .Het, .Yod, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Vav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Shin, .Lamed, .Lamed]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 77 ∧ verseTotal .Hebrew v1_102 = 4773 := ⟨rfl, rfl⟩

/-- Jeremiah 21:10 (Pym 57, 4060). -/
def v1_103 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.Vav, .Shin, .Resh, .Pe, .He],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 57 ∧ verseTotal .Hebrew v1_103 = 4060 := ⟨rfl, rfl⟩

/-- Jeremiah 21:11 (Pym 24, 1216). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 24 ∧ verseTotal .Hebrew v1_104 = 1216 := ⟨rfl, rfl⟩

/-- Jeremiah 21:12 (Pym 82, 4764). -/
def v1_105 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Yod, .Nun, .Vav],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Gimel, .Zayin, .Vav, .Lamed],
    [.Mem, .Yod, .Dalet],
    [.Ayin, .Vav, .Shin, .Qof],
    [.Pe, .NunFinal],
    [.Tav, .Tsadi, .Alef],
    [.Kaf, .Alef, .Shin],
    [.Het, .Mem, .Tav, .Yod],
    [.Vav, .Bet, .Ayin, .Resh, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Kaf, .Bet, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 82 ∧ verseTotal .Hebrew v1_105 = 4764 := ⟨rfl, rfl⟩

/-- Jeremiah 21:13 (Pym 64, 3716). -/
def v1_106 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .Shin, .Bet, .Tav],
    [.He, .Ayin, .Mem, .Qof],
    [.Tsadi, .Vav, .Resh],
    [.He, .Mem, .Yod, .Shin, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Het, .Tav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Yod],
    [.Yod, .Bet, .Vav, .Alef],
    [.Bet, .Mem, .Ayin, .Vav, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 64 ∧ verseTotal .Hebrew v1_106 = 3716 := ⟨rfl, rfl⟩

/-- Jeremiah 21:14 (Pym 54, 2737). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Pe, .Resh, .Yod],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Tsadi, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Yod, .Ayin, .Resh, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Yod, .He]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 54 ∧ verseTotal .Hebrew v1_107 = 2737 := ⟨rfl, rfl⟩

/-- Jeremiah 22:1 (Pym 38, 2609). -/
def v1_108 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 38 ∧ verseTotal .Hebrew v1_108 = 2609 := ⟨rfl, rfl⟩

/-- Jeremiah 22:2 (Pym 63, 3296). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 63 ∧ verseTotal .Hebrew v1_109 = 3296 := ⟨rfl, rfl⟩

/-- Jeremiah 22:3 (Pym 84, 5106). -/
def v1_110 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Gimel, .Zayin, .Vav, .Lamed],
    [.Mem, .Yod, .Dalet],
    [.Ayin, .Shin, .Vav, .Qof],
    [.Vav, .Gimel, .Resh],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Alef, .Lamed],
    [.Tav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Mem, .Samekh, .Vav],
    [.Vav, .Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Pe, .Kaf, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 84 ∧ verseTotal .Hebrew v1_110 = 5106 := ⟨rfl, rfl⟩

/-- Jeremiah 22:4 (Pym 84, 4518). -/
def v1_111 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Bet, .Alef, .Vav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Resh, .Kaf, .Bet, .Yod, .MemFinal],
    [.Bet, .Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Ayin, .Mem, .Vav]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 84 ∧ verseTotal .Hebrew v1_111 = 4518 := ⟨rfl, rfl⟩

/-- Jeremiah 22:5 (Pym 55, 3297). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Het, .Resh, .Bet, .He],
    [.Yod, .He, .Yod, .He],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 55 ∧ verseTotal .Hebrew v1_112 = 3297 := ⟨rfl, rfl⟩

/-- Jeremiah 22:6 (Pym 66, 3914). -/
def v1_113 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod],
    [.Resh, .Alef, .Shin],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Tav, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Shin, .Bet, .He]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 66 ∧ verseTotal .Hebrew v1_113 = 3914 := ⟨rfl, rfl⟩

/-- Jeremiah 22:7 (Pym 49, 3794). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Shin, .Het, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Kaf, .Resh, .Tav, .Vav],
    [.Mem, .Bet, .Het, .Resh],
    [.Alef, .Resh, .Zayin, .Yod, .KafFinal],
    [.Vav, .He, .Pe, .Yod, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 49 ∧ verseTotal .Hebrew v1_114 = 3794 := ⟨rfl, rfl⟩

/-- Jeremiah 22:8 (Pym 65, 3636). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .He],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 65 ∧ verseTotal .Hebrew v1_115 = 3636 := ⟨rfl, rfl⟩

/-- Jeremiah 22:9 (Pym 55, 3318). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav, .MemFinal]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 55 ∧ verseTotal .Hebrew v1_116 = 3318 := ⟨rfl, rfl⟩

/-- Jeremiah 22:10 (Pym 54, 3452). -/
def v1_117 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Bet, .Kaf, .Vav],
    [.Lamed, .Mem, .Tav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Nun, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Kaf, .Vav],
    [.Bet, .Kaf, .Vav],
    [.Lamed, .He, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .Vav]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 54 ∧ verseTotal .Hebrew v1_117 = 3452 := ⟨rfl, rfl⟩

/-- Jeremiah 22:11 (Pym 76, 4150). -/
def v1_118 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Shin, .MemFinal],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 76 ∧ verseTotal .Hebrew v1_118 = 4150 := ⟨rfl, rfl⟩

/-- Jeremiah 22:12 (Pym 43, 3409). -/
def v1_119 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Shin, .MemFinal],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 43 ∧ verseTotal .Hebrew v1_119 = 3409 := ⟨rfl, rfl⟩

/-- Jeremiah 22:13 (Pym 55, 2909). -/
def v1_120 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Bet, .Nun, .He],
    [.Bet, .Yod, .Tav, .Vav],
    [.Bet, .Lamed, .Alef],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Ayin, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.Bet, .Lamed, .Alef],
    [.Mem, .Shin, .Pe, .Tet],
    [.Bet, .Resh, .Ayin, .He, .Vav],
    [.Yod, .Ayin, .Bet, .Dalet],
    [.Het, .Nun, .MemFinal],
    [.Vav, .Pe, .Ayin, .Lamed, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 55 ∧ verseTotal .Hebrew v1_120 = 2909 := ⟨rfl, rfl⟩

/-- Jeremiah 22:14 (Pym 58, 4122). -/
def v1_121 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Nun, .He],
    [.Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Mem, .Dalet, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed, .Yod, .Vav, .Tav],
    [.Mem, .Resh, .Vav, .Het, .Yod, .MemFinal],
    [.Vav, .Qof, .Resh, .Ayin],
    [.Lamed, .Vav],
    [.Het, .Lamed, .Vav, .Nun, .Yod],
    [.Vav, .Samekh, .Pe, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .Zayin],
    [.Vav, .Mem, .Shin, .Vav, .Het],
    [.Bet, .Shin, .Shin, .Resh]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 58 ∧ verseTotal .Hebrew v1_121 = 4122 := ⟨rfl, rfl⟩

/-- Jeremiah 22:15 (Pym 54, 3707). -/
def v1_122 : VerseOf .Hebrew := [
    [.He, .Tav, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Mem, .Tav, .Het, .Resh, .He],
    [.Bet, .Alef, .Resh, .Zayin],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Tav, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Alef, .Zayin],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Vav]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 54 ∧ verseTotal .Hebrew v1_122 = 3707 := ⟨rfl, rfl⟩

/-- Jeremiah 22:16 (Pym 40, 1413). -/
def v1_123 : VerseOf .Hebrew := [
    [.Dalet, .NunFinal],
    [.Dalet, .Yod, .NunFinal],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Alef, .Zayin],
    [.Tet, .Vav, .Bet],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Yod, .Alef],
    [.He, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 40 ∧ verseTotal .Hebrew v1_123 = 1413 := ⟨rfl, rfl⟩

/-- Jeremiah 22:17 (Pym 59, 3252). -/
def v1_124 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Tsadi, .Ayin, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .MemFinal],
    [.He, .Nun, .Qof, .Yod],
    [.Lamed, .Shin, .Pe, .Vav, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Ayin, .Shin, .Qof],
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Resh, .Vav, .Tsadi, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 59 ∧ verseTotal .Hebrew v1_124 = 3252 := ⟨rfl, rfl⟩

/-- Jeremiah 22:18 (Pym 83, 2167). -/
def v1_125 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.He, .Vav, .Yod],
    [.Alef, .Het, .Yod],
    [.Vav, .He, .Vav, .Yod],
    [.Alef, .Het, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.He, .Vav, .Yod],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Vav, .He, .Vav, .Yod],
    [.He, .Dalet, .He]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 83 ∧ verseTotal .Hebrew v1_125 = 2167 := ⟨rfl, rfl⟩

/-- Jeremiah 22:19 (Pym 38, 2988). -/
def v1_126 : VerseOf .Hebrew := [
    [.Qof, .Bet, .Vav, .Resh, .Tav],
    [.Het, .Mem, .Vav, .Resh],
    [.Yod, .Qof, .Bet, .Resh],
    [.Samekh, .Het, .Vav, .Bet],
    [.Vav, .He, .Shin, .Lamed, .KafFinal],
    [.Mem, .He, .Lamed, .Alef, .He],
    [.Lamed, .Shin, .Ayin, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 38 ∧ verseTotal .Hebrew v1_126 = 2988 := ⟨rfl, rfl⟩

/-- Jeremiah 22:20 (Pym 52, 2859). -/
def v1_127 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Tsadi, .Ayin, .Qof, .Yod],
    [.Vav, .Bet, .Bet, .Shin, .NunFinal],
    [.Tav, .Nun, .Yod],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Vav, .Tsadi, .Ayin, .Qof, .Yod],
    [.Mem, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Bet, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Alef, .He, .Bet, .Yod, .KafFinal]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 52 ∧ verseTotal .Hebrew v1_127 = 2859 := ⟨rfl, rfl⟩

/-- Jeremiah 22:21 (Pym 52, 4199). -/
def v1_128 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Zayin, .He],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Vav, .Lamed, .Yod]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 52 ∧ verseTotal .Hebrew v1_128 = 4199 := ⟨rfl, rfl⟩

/-- Jeremiah 22:22 (Pym 49, 3779). -/
def v1_129 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Yod, .KafFinal],
    [.Tav, .Resh, .Ayin, .He],
    [.Resh, .Vav, .Het],
    [.Vav, .Mem, .Alef, .He, .Bet, .Yod, .KafFinal],
    [.Bet, .Shin, .Bet, .Yod],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Tav, .Bet, .Shin, .Yod],
    [.Vav, .Nun, .Kaf, .Lamed, .Mem, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Resh, .Ayin, .Tav, .KafFinal]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 49 ∧ verseTotal .Hebrew v1_129 = 3779 := ⟨rfl, rfl⟩

/-- Jeremiah 22:23 (Pym 47, 2587). -/
def v1_130 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Mem, .Qof, .Nun, .Nun, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Mem, .He],
    [.Nun, .Het, .Nun, .Tav],
    [.Bet, .Bet, .Alef],
    [.Lamed, .KafFinal],
    [.Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Yod, .Lamed, .Dalet, .He]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 47 ∧ verseTotal .Hebrew v1_130 = 2587 := ⟨rfl, rfl⟩

/-- Jeremiah 22:24 (Pym 65, 2410). -/
def v1_131 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Het, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Yod, .Mem, .Yod, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav, .Qof, .Nun, .KafFinal]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 65 ∧ verseTotal .Hebrew v1_131 = 2410 := ⟨rfl, rfl⟩

/-- Jeremiah 22:25 (Pym 67, 4297). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Bet, .Yod, .Dalet],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 67 ∧ verseTotal .Hebrew v1_132 = 4297 := ⟨rfl, rfl⟩

/-- Jeremiah 22:26 (Pym 53, 5873). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .He, .Tet, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Tav, .Mem, .Vav, .Tav, .Vav]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 53 ∧ verseTotal .Hebrew v1_133 = 5873 := ⟨rfl, rfl⟩

/-- Jeremiah 22:27 (Pym 40, 3638). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Mem, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Shin, .MemFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet, .Vav]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 40 ∧ verseTotal .Hebrew v1_134 = 3638 := ⟨rfl, rfl⟩

/-- Jeremiah 22:28 (Pym 75, 3091). -/
def v1_135 : VerseOf .Hebrew := [
    [.He, .Ayin, .Tsadi, .Bet],
    [.Nun, .Bet, .Zayin, .He],
    [.Nun, .Pe, .Vav, .TsadiFinal],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Kaf, .Nun, .Yod, .He, .Vav],
    [.Alef, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Vav],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.He, .Vav, .Tet, .Lamed, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .He, .Shin, .Lamed, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 75 ∧ verseTotal .Hebrew v1_135 = 3091 := ⟨rfl, rfl⟩

/-- Jeremiah 22:29 (Pym 20, 1525). -/
def v1_136 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 20 ∧ verseTotal .Hebrew v1_136 = 1525 := ⟨rfl, rfl⟩

/-- Jeremiah 22:30 (Pym 81, 4214). -/
def v1_137 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tav, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Ayin, .Resh, .Yod, .Resh, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Lamed, .Het],
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Lamed, .Het],
    [.Mem, .Zayin, .Resh, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 81 ∧ verseTotal .Hebrew v1_137 = 4214 := ⟨rfl, rfl⟩

/-- Jeremiah 23:1 (Pym 37, 2093). -/
def v1_138 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Mem, .Alef, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Pe, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Mem, .Resh, .Ayin, .Yod, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 37 ∧ verseTotal .Hebrew v1_138 = 2093 := ⟨rfl, rfl⟩

/-- Jeremiah 23:2 (Pym 99, 6921). -/
def v1_139 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.He, .Pe, .Tsadi, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Vav, .Tav, .Dalet, .Het, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 99 ∧ verseTotal .Hebrew v1_139 = 6921 := ⟨rfl, rfl⟩

/-- Jeremiah 23:3 (Pym 65, 6120). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Het, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav, .He, .NunFinal],
    [.Ayin, .Lamed],
    [.Nun, .Vav, .He, .NunFinal],
    [.Vav, .Pe, .Resh, .Vav],
    [.Vav, .Resh, .Bet, .Vav]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 65 ∧ verseTotal .Hebrew v1_140 = 6120 := ⟨rfl, rfl⟩

/-- Jeremiah 23:4 (Pym 53, 2517). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Resh, .Ayin, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Yod, .Resh, .Alef, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Pe, .Qof, .Dalet, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 53 ∧ verseTotal .Hebrew v1_141 = 2517 := ⟨rfl, rfl⟩

/-- Jeremiah 23:5 (Pym 65, 3142). -/
def v1_142 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Tsadi, .Mem, .Het],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Kaf, .Yod, .Lamed],
    [.Vav, .Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 65 ∧ verseTotal .Hebrew v1_142 = 3142 := ⟨rfl, rfl⟩

/-- Jeremiah 23:6 (Pym 51, 3308). -/
def v1_143 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Tav, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Zayin, .He],
    [.Shin, .Mem, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Qof, .Nun, .Vav]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 51 ∧ verseTotal .Hebrew v1_143 = 3308 := ⟨rfl, rfl⟩

/-- Jeremiah 23:7 (Pym 64, 3174). -/
def v1_144 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 64 ∧ verseTotal .Hebrew v1_144 = 3174 := ⟨rfl, rfl⟩

/-- Jeremiah 23:8 (Pym 80, 6459). -/
def v1_145 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Het, .Tav, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 80 ∧ verseTotal .Hebrew v1_145 = 6459 := ⟨rfl, rfl⟩

/-- Jeremiah 23:9 (Pym 76, 4890). -/
def v1_146 : VerseOf .Hebrew := [
    [.Lamed, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Shin, .Bet, .Resh],
    [.Lamed, .Bet, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Resh, .Het, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Shin, .Kaf, .Vav, .Resh],
    [.Vav, .Kaf, .Gimel, .Bet, .Resh],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Pe, .Nun, .Yod],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Qof, .Dalet, .Shin, .Vav]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 76 ∧ verseTotal .Hebrew v1_146 = 4890 := ⟨rfl, rfl⟩

/-- Jeremiah 23:10 (Pym 69, 4454). -/
def v1_147 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Nun, .Alef, .Pe, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He],
    [.Alef, .Bet, .Lamed, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Bet, .Shin, .Vav],
    [.Nun, .Alef, .Vav, .Tav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Tav, .He, .Yod],
    [.Mem, .Resh, .Vav, .Tsadi, .Tav, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 69 ∧ verseTotal .Hebrew v1_147 = 4454 := ⟨rfl, rfl⟩

/-- Jeremiah 23:11 (Pym 40, 2233). -/
def v1_148 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Nun, .Bet, .Yod, .Alef],
    [.Gimel, .MemFinal],
    [.Kaf, .He, .NunFinal],
    [.Het, .Nun, .Pe, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav, .Yod],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 40 ∧ verseTotal .Hebrew v1_148 = 2233 := ⟨rfl, rfl⟩

/-- Jeremiah 23:12 (Pym 67, 3453). -/
def v1_149 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Het, .Lamed, .Qof, .Lamed, .Qof, .Vav, .Tav],
    [.Bet, .Alef, .Pe, .Lamed, .He],
    [.Yod, .Dalet, .Het, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Shin, .Nun, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 67 ∧ verseTotal .Hebrew v1_149 = 3453 := ⟨rfl, rfl⟩

/-- Jeremiah 23:13 (Pym 47, 3936). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Bet, .Yod, .Alef, .Yod],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Tav, .Pe, .Lamed, .He],
    [.He, .Nun, .Bet, .Alef, .Vav],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Tav, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 47 ∧ verseTotal .Hebrew v1_150 = 3936 := ⟨rfl, rfl⟩

/-- Jeremiah 23:14 (Pym 87, 6120). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Bet, .Alef, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Shin, .Ayin, .Resh, .Vav, .Resh, .He],
    [.Nun, .Alef, .Vav, .PeFinal],
    [.Vav, .He, .Lamed, .KafFinal],
    [.Bet, .Shin, .Qof, .Resh],
    [.Vav, .Het, .Zayin, .Qof, .Vav],
    [.Yod, .Dalet, .Yod],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Resh, .Ayin, .Tav, .Vav],
    [.He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Kaf, .Lamed, .MemFinal],
    [.Kaf, .Samekh, .Dalet, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod, .He],
    [.Kaf, .Ayin, .Mem, .Resh, .He]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 87 ∧ verseTotal .Hebrew v1_151 = 6120 := ⟨rfl, rfl⟩

/-- Jeremiah 23:15 (Pym 85, 5084). -/
def v1_152 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Alef, .Kaf, .Yod, .Lamed],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Nun, .He],
    [.Vav, .He, .Shin, .Qof, .Tav, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Resh, .Alef, .Shin],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Tsadi, .Alef, .He],
    [.Het, .Nun, .Pe, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 85 ∧ verseTotal .Hebrew v1_152 = 5084 := ⟨rfl, rfl⟩

/-- Jeremiah 23:16 (Pym 76, 3450). -/
def v1_153 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .He, .Bet, .Lamed, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Het, .Zayin, .Vav, .NunFinal],
    [.Lamed, .Bet, .MemFinal],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Mem, .Pe, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 76 ∧ verseTotal .Hebrew v1_153 = 3450 := ⟨rfl, rfl⟩

/-- Jeremiah 23:17 (Pym 66, 3876). -/
def v1_154 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .Vav, .Resh],
    [.Lamed, .Mem, .Nun, .Alef, .Tsadi, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Shin, .Resh, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 66 ∧ verseTotal .Hebrew v1_154 = 3876 := ⟨rfl, rfl⟩

/-- Jeremiah 23:18 (Pym 46, 2657). -/
def v1_155 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Samekh, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Mem, .Yod],
    [.He, .Qof, .Shin, .Yod, .Bet],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Vav, .Yod, .Shin, .Mem, .Ayin]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 46 ∧ verseTotal .Hebrew v1_155 = 2657 := ⟨rfl, rfl⟩

/-- Jeremiah 23:19 (Pym 42, 3100). -/
def v1_156 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Samekh, .Ayin, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Het, .Mem, .He],
    [.Yod, .Tsadi, .Alef, .He],
    [.Vav, .Samekh, .Ayin, .Resh],
    [.Mem, .Tav, .Het, .Vav, .Lamed, .Lamed],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Het, .Vav, .Lamed]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 42 ∧ verseTotal .Hebrew v1_156 = 3100 := ⟨rfl, rfl⟩

/-- Jeremiah 23:20 (Pym 58, 3792). -/
def v1_157 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Shin, .Tav, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.He, .Qof, .Yod, .Mem, .Vav],
    [.Mem, .Zayin, .Mem, .Vav, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Tav, .Bet, .Vav, .Nun, .Nun, .Vav],
    [.Bet, .He],
    [.Bet, .Yod, .Nun, .He]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 58 ∧ verseTotal .Hebrew v1_157 = 3792 := ⟨rfl, rfl⟩

/-- Jeremiah 23:21 (Pym 40, 2478). -/
def v1_158 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Resh, .Tsadi, .Vav],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Nun, .Bet, .Alef, .Vav]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 40 ∧ verseTotal .Hebrew v1_158 = 2478 := ⟨rfl, rfl⟩

/-- Jeremiah 23:22 (Pym 52, 2902). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Bet, .Samekh, .Vav, .Dalet, .Yod],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Shin, .Bet, .Vav, .MemFinal],
    [.Mem, .Dalet, .Resh, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin],
    [.Vav, .Mem, .Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 52 ∧ verseTotal .Hebrew v1_159 = 2902 := ⟨rfl, rfl⟩

/-- Jeremiah 23:23 (Pym 30, 1002). -/
def v1_160 : VerseOf .Hebrew := [
    [.He, .Alef, .Lamed, .He, .Yod],
    [.Mem, .Qof, .Resh, .Bet],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Resh, .Het, .Qof]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 30 ∧ verseTotal .Hebrew v1_160 = 1002 := ⟨rfl, rfl⟩

/-- Jeremiah 23:24 (Pym 65, 4037). -/
def v1_161 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Samekh, .Tav, .Resh],
    [.Alef, .Yod, .Shin],
    [.Bet, .Mem, .Samekh, .Tav, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Alef, .Nun, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Nun, .Yod],
    [.Mem, .Lamed, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 65 ∧ verseTotal .Hebrew v1_161 = 4037 := ⟨rfl, rfl⟩

/-- Jeremiah 23:25 (Pym 47, 4384). -/
def v1_162 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod],
    [.Shin, .Qof, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Lamed, .Mem, .Tav, .Yod],
    [.Het, .Lamed, .Mem, .Tav, .Yod]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 47 ∧ verseTotal .Hebrew v1_162 = 4384 := ⟨rfl, rfl⟩

/-- Jeremiah 23:26 (Pym 38, 2840). -/
def v1_163 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.He, .Yod, .Shin],
    [.Bet, .Lamed, .Bet],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod],
    [.He, .Shin, .Qof, .Resh],
    [.Vav, .Nun, .Bet, .Yod, .Alef, .Yod],
    [.Tav, .Resh, .Mem, .Tav],
    [.Lamed, .Bet, .MemFinal]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 38 ∧ verseTotal .Hebrew v1_163 = 2840 := ⟨rfl, rfl⟩

/-- Jeremiah 23:27 (Pym 65, 5773). -/
def v1_164 : VerseOf .Hebrew := [
    [.He, .Het, .Shin, .Bet, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Kaf, .Yod, .Het],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Shin, .Mem, .Yod],
    [.Bet, .Het, .Lamed, .Vav, .Mem, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Het, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.Bet, .Bet, .Ayin, .Lamed]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 65 ∧ verseTotal .Hebrew v1_164 = 5773 := ⟨rfl, rfl⟩

/-- Jeremiah 23:28 (Pym 63, 4749). -/
def v1_165 : VerseOf .Hebrew := [
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Tav, .Vav],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Mem, .Tav],
    [.Mem, .He],
    [.Lamed, .Tav, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 63 ∧ verseTotal .Hebrew v1_165 = 4749 := ⟨rfl, rfl⟩

/-- Jeremiah 23:29 (Pym 33, 1576). -/
def v1_166 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Kaf, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Kaf, .Alef, .Shin],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Pe, .Tet, .Yod, .Shin],
    [.Yod, .Pe, .Tsadi, .TsadiFinal],
    [.Samekh, .Lamed, .Ayin]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 33 ∧ verseTotal .Hebrew v1_166 = 1576 := ⟨rfl, rfl⟩

/-- Jeremiah 23:30 (Pym 41, 1894). -/
def v1_167 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Gimel, .Nun, .Bet, .Yod],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 41 ∧ verseTotal .Hebrew v1_167 = 1894 := ⟨rfl, rfl⟩

/-- Jeremiah 23:31 (Pym 39, 1263). -/
def v1_168 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Qof, .Het, .Yod, .MemFinal],
    [.Lamed, .Shin, .Vav, .Nun, .MemFinal],
    [.Vav, .Yod, .Nun, .Alef, .Mem, .Vav],
    [.Nun, .Alef, .MemFinal]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 39 ∧ verseTotal .Hebrew v1_168 = 1263 := ⟨rfl, rfl⟩

/-- Jeremiah 23:32 (Pym 106, 6163). -/
def v1_169 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Nun, .Bet, .Alef, .Yod],
    [.Het, .Lamed, .Mem, .Vav, .Tav],
    [.Shin, .Qof, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .Vav, .MemFinal],
    [.Vav, .Yod, .Tav, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Shin, .Qof, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Pe, .Het, .Zayin, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Ayin, .Yod, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 106 ∧ verseTotal .Hebrew v1_169 = 6163 := ⟨rfl, rfl⟩

/-- Jeremiah 23:33 (Pym 73, 4242). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Shin, .Alef, .Lamed, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Vav],
    [.Kaf, .He, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Mem, .Shin, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .He],
    [.Mem, .Shin, .Alef],
    [.Vav, .Nun, .Tet, .Shin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 73 ∧ verseTotal .Hebrew v1_170 = 4242 := ⟨rfl, rfl⟩

/-- Jeremiah 23:34 (Pym 52, 2957). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 52 ∧ verseTotal .Hebrew v1_171 = 2957 := ⟨rfl, rfl⟩

/-- Jeremiah 23:35 (Pym 45, 2216). -/
def v1_172 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Mem, .He],
    [.Ayin, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 45 ∧ verseTotal .Hebrew v1_172 = 2216 := ⟨rfl, rfl⟩

/-- Jeremiah 23:36 (Pym 72, 4025). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.He, .Mem, .Shin, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Vav, .He, .Pe, .Kaf, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 72 ∧ verseTotal .Hebrew v1_173 = 4025 := ⟨rfl, rfl⟩

/-- Jeremiah 23:37 (Pym 32, 1259). -/
def v1_174 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Mem, .He],
    [.Ayin, .Nun, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 32 ∧ verseTotal .Hebrew v1_174 = 1259 := ⟨rfl, rfl⟩

/-- Jeremiah 23:38 (Pym 79, 4642). -/
def v1_175 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Shin, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Mem, .Resh, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Mem, .Shin, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Shin, .Alef],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 79 ∧ verseTotal .Hebrew v1_175 = 4642 := ⟨rfl, rfl⟩

/-- Jeremiah 23:39 (Pym 62, 5977). -/
def v1_176 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Vav, .Nun, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Shin, .Alef],
    [.Vav, .Nun, .Tet, .Shin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 62 ∧ verseTotal .Hebrew v1_176 = 5977 := ⟨rfl, rfl⟩

/-- Jeremiah 23:40 (Pym 37, 3778). -/
def v1_177 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Het, .Resh, .Pe, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Mem, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Het]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 37 ∧ verseTotal .Hebrew v1_177 = 3778 := ⟨rfl, rfl⟩

/-- Jeremiah 24:1 (Pym 134, 7191). -/
def v1_178 : VerseOf .Hebrew := [
    [.He, .Resh, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet, .Alef, .Yod],
    [.Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Gimel, .Lamed, .Vav, .Tav],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Kaf, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Resh, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Samekh, .Gimel, .Resh],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .MemFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 134 ∧ verseTotal .Hebrew v1_178 = 7191 := ⟨rfl, rfl⟩

/-- Jeremiah 24:2 (Pym 64, 4717). -/
def v1_179 : VerseOf .Hebrew := [
    [.He, .Dalet, .Vav, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.Tet, .Bet, .Vav, .Tav],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Tav, .Alef, .Nun, .Yod],
    [.He, .Bet, .Kaf, .Resh, .Vav, .Tav],
    [.Vav, .He, .Dalet, .Vav, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Mem, .Resh, .Ayin]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 64 ∧ verseTotal .Hebrew v1_179 = 4717 := ⟨rfl, rfl⟩

/-- Jeremiah 24:3 (Pym 80, 6146). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.He, .Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.He, .Tet, .Bet, .Vav, .Tav],
    [.Tet, .Bet, .Vav, .Tav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .He, .Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Mem, .Resh, .Ayin]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 80 ∧ verseTotal .Hebrew v1_180 = 6146 := ⟨rfl, rfl⟩

/-- Jeremiah 24:4 (Pym 18, 575). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 18 ∧ verseTotal .Hebrew v1_181 = 575 := ⟨rfl, rfl⟩

/-- Jeremiah 24:5 (Pym 81, 5298). -/
def v1_182 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.He, .Tet, .Bet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .NunFinal],
    [.Alef, .Kaf, .Yod, .Resh],
    [.Alef, .Tav],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Tet, .Vav, .Bet, .He]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 81 ∧ verseTotal .Hebrew v1_182 = 5298 := ⟨rfl, rfl⟩

/-- Jeremiah 24:6 (Pym 64, 4825). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .He, .Resh, .Samekh],
    [.Vav, .Nun, .Tet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tav, .Vav, .Shin]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 64 ∧ verseTotal .Hebrew v1_183 = 4825 := ⟨rfl, rfl⟩

/-- Jeremiah 24:7 (Pym 68, 3024). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Bet],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .MemFinal]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 68 ∧ verseTotal .Hebrew v1_184 = 3024 := ⟨rfl, rfl⟩

/-- Jeremiah 24:8 (Pym 110, 9320). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.He, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Mem, .Resh, .Ayin],
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .NunFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 110 ∧ verseTotal .Hebrew v1_185 = 9320 := ⟨rfl, rfl⟩

/-- Jeremiah 24:9 (Pym 69, 5163). -/
def v1_186 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Lamed, .Zayin, .Vav, .Ayin, .He],
    [.Lamed, .Resh, .Ayin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Het, .Resh, .Pe, .He],
    [.Vav, .Lamed, .Mem, .Shin, .Lamed],
    [.Lamed, .Shin, .Nun, .Yod, .Nun, .He],
    [.Vav, .Lamed, .Qof, .Lamed, .Lamed, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Yod, .Het, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 69 ∧ verseTotal .Hebrew v1_186 = 5163 := ⟨rfl, rfl⟩

/-- Jeremiah 24:10 (Pym 59, 5393). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Tav, .Mem, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 59 ∧ verseTotal .Hebrew v1_187 = 5393 := ⟨rfl, rfl⟩

/-- Jeremiah 25:1 (Pym 93, 5221). -/
def v1_188 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Resh, .Bet, .Ayin, .Yod, .Tav],
    [.Lamed, .Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .Alef],
    [.He, .Shin, .Nun, .He],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 93 ∧ verseTotal .Hebrew v1_188 = 5221 := ⟨rfl, rfl⟩

/-- Jeremiah 25:2 (Pym 47, 2602). -/
def v1_189 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 47 ∧ verseTotal .Hebrew v1_189 = 2602 := ⟨rfl, rfl⟩

/-- Jeremiah 25:3 (Pym 97, 6139). -/
def v1_190 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Zayin, .He],
    [.Shin, .Lamed, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Kaf, .Yod, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 97 ∧ verseTotal .Hebrew v1_190 = 6139 := ⟨rfl, rfl⟩

/-- Jeremiah 25:4 (Pym 63, 4178). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Tet, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 63 ∧ verseTotal .Hebrew v1_191 = 4178 := ⟨rfl, rfl⟩

/-- Jeremiah 25:5 (Pym 80, 4646). -/
def v1_192 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Bet, .Vav],
    [.Nun, .Alef],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Mem, .Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Mem, .NunFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 80 ∧ verseTotal .Hebrew v1_192 = 4646 := ⟨rfl, rfl⟩

/-- Jeremiah 25:6 (Pym 69, 4352). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .MemFinal],
    [.Vav, .Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Ayin, .Yod, .Samekh, .Vav],
    [.Alef, .Vav, .Tav, .Yod],
    [.Bet, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Resh, .Ayin],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 69 ∧ verseTotal .Hebrew v1_193 = 4352 := ⟨rfl, rfl⟩

/-- Jeremiah 25:7 (Pym 45, 2347). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Kaf, .Ayin, .Samekh, .Vav, .Nun, .Yod],
    [.Bet, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Ayin],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 45 ∧ verseTotal .Hebrew v1_194 = 2347 := ⟨rfl, rfl⟩

/-- Jeremiah 25:8 (Pym 36, 3020). -/
def v1_195 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 36 ∧ verseTotal .Hebrew v1_195 = 3020 := ⟨rfl, rfl⟩

/-- Jeremiah 25:9 (Pym 134, 8815). -/
def v1_196 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Lamed, .Het],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .He, .Het, .Resh, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Tav, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Lamed, .Shin, .Resh, .Qof, .He],
    [.Vav, .Lamed, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 134 ∧ verseTotal .Hebrew v1_196 = 8815 := ⟨rfl, rfl⟩

/-- Jeremiah 25:10 (Pym 51, 3448). -/
def v1_197 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Mem, .He, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Shin, .Mem, .Het, .He],
    [.Qof, .Vav, .Lamed],
    [.Het, .Tav, .NunFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Kaf, .Lamed, .He],
    [.Qof, .Vav, .Lamed],
    [.Resh, .Het, .Yod, .MemFinal],
    [.Vav, .Alef, .Vav, .Resh],
    [.Nun, .Resh]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 51 ∧ verseTotal .Hebrew v1_197 = 3448 := ⟨rfl, rfl⟩

/-- Jeremiah 25:11 (Pym 54, 3300). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Het, .Resh, .Bet, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 54 ∧ verseTotal .Hebrew v1_198 = 3300 := ⟨rfl, rfl⟩

/-- Jeremiah 25:12 (Pym 83, 5436). -/
def v1_199 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Mem, .Lamed, .Alef, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Shin, .Mem, .Mem, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 83 ∧ verseTotal .Hebrew v1_199 = 5436 := ⟨rfl, rfl⟩

/-- Jeremiah 25:13 (Pym 74, 5032). -/
def v1_200 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Bet, .Alef],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 74 ∧ verseTotal .Hebrew v1_200 = 5032 := ⟨rfl, rfl⟩

/-- Jeremiah 25:14 (Pym 58, 2408). -/
def v1_201 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .MemFinal],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Mem, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Pe, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .He, .MemFinal]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 58 ∧ verseTotal .Hebrew v1_201 = 2408 := ⟨rfl, rfl⟩

/-- Jeremiah 25:15 (Pym 84, 5336). -/
def v1_202 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Vav, .Samekh],
    [.He, .Yod, .Yod, .NunFinal],
    [.He, .Het, .Mem, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Vav, .He, .Shin, .Qof, .Yod, .Tav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 84 ∧ verseTotal .Hebrew v1_202 = 5336 := ⟨rfl, rfl⟩

/-- Jeremiah 25:16 (Pym 41, 3801). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Vav],
    [.Vav, .He, .Tav, .Gimel, .Ayin, .Shin, .Vav],
    [.Vav, .He, .Tav, .He, .Lamed, .Lamed, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Het, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Bet, .Yod, .Nun, .Tav, .MemFinal]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 41 ∧ verseTotal .Hebrew v1_203 = 3801 := ⟨rfl, rfl⟩

/-- Jeremiah 25:17 (Pym 48, 2625). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Kaf, .Vav, .Samekh],
    [.Mem, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Shin, .Qof, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 48 ∧ verseTotal .Hebrew v1_204 = 2625 := ⟨rfl, rfl⟩

/-- Jeremiah 25:18 (Pym 66, 5952). -/
def v1_205 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod, .He],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Lamed, .Shin, .Resh, .Qof, .He],
    [.Vav, .Lamed, .Qof, .Lamed, .Lamed, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 66 ∧ verseTotal .Hebrew v1_205 = 5952 := ⟨rfl, rfl⟩

/-- Jeremiah 25:19 (Pym 37, 3221). -/
def v1_206 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 37 ∧ verseTotal .Hebrew v1_206 = 3221 := ⟨rfl, rfl⟩

/-- Jeremiah 25:20 (Pym 79, 7310). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Ayin, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Zayin, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 79 ∧ verseTotal .Hebrew v1_207 = 7310 := ⟨rfl, rfl⟩

/-- Jeremiah 25:21 (Pym 23, 1543). -/
def v1_208 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 23 ∧ verseTotal .Hebrew v1_208 = 1543 := ⟨rfl, rfl⟩

/-- Jeremiah 25:22 (Pym 45, 2917). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Tsadi, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .MemFinal]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 45 ∧ verseTotal .Hebrew v1_209 = 2917 := ⟨rfl, rfl⟩

/-- Jeremiah 25:23 (Pym 32, 2584). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Dalet, .Dalet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Yod, .Mem, .Alef],
    [.Vav, .Alef, .Tav],
    [.Bet, .Vav, .Zayin],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Qof, .Tsadi, .Vav, .Tsadi, .Yod],
    [.Pe, .Alef, .He]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 32 ∧ verseTotal .Hebrew v1_210 = 2584 := ⟨rfl, rfl⟩

/-- Jeremiah 25:24 (Pym 36, 2336). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Ayin, .Resh, .Bet],
    [.He, .Shin, .Kaf, .Nun, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 36 ∧ verseTotal .Hebrew v1_211 = 2336 := ⟨rfl, rfl⟩

/-- Jeremiah 25:25 (Pym 38, 2132). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 38 ∧ verseTotal .Hebrew v1_212 = 2132 := ⟨rfl, rfl⟩

/-- Jeremiah 25:26 (Pym 82, 5666). -/
def v1_213 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.He, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Het, .Qof, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Shin, .Shin, .KafFinal],
    [.Yod, .Shin, .Tav, .He],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 82 ∧ verseTotal .Hebrew v1_213 = 5666 := ⟨rfl, rfl⟩

/-- Jeremiah 25:27 (Pym 82, 5679). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Tav, .Vav],
    [.Vav, .Shin, .Kaf, .Resh, .Vav],
    [.Vav, .Qof, .Yod, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Vav, .Mem, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Het, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 82 ∧ verseTotal .Hebrew v1_214 = 5679 := ⟨rfl, rfl⟩

/-- Jeremiah 25:28 (Pym 59, 5338). -/
def v1_215 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Alef, .Nun, .Vav],
    [.Lamed, .Qof, .Het, .Tav],
    [.He, .Kaf, .Vav, .Samekh],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Tav, .Vav],
    [.Tav, .Shin, .Tav, .Vav]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 59 ∧ verseTotal .Hebrew v1_215 = 5338 := ⟨rfl, rfl⟩

/-- Jeremiah 25:29 (Pym 87, 5889). -/
def v1_216 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Het, .Lamed],
    [.Lamed, .He, .Resh, .Ayin],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.He, .Nun, .Qof, .He],
    [.Tav, .Nun, .Qof, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Qof, .Vav],
    [.Kaf, .Yod],
    [.Het, .Resh, .Bet],
    [.Alef, .Nun, .Yod],
    [.Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 87 ∧ verseTotal .Hebrew v1_216 = 5889 := ⟨rfl, rfl⟩

/-- Jeremiah 25:30 (Pym 106, 6263). -/
def v1_217 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Nun, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Resh, .Vav, .MemFinal],
    [.Yod, .Shin, .Alef, .Gimel],
    [.Vav, .Mem, .Mem, .Ayin, .Vav, .NunFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Shin, .Alef, .Gimel],
    [.Yod, .Shin, .Alef, .Gimel],
    [.Ayin, .Lamed],
    [.Nun, .Vav, .He, .Vav],
    [.He, .Yod, .Dalet, .Dalet],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Yod, .Ayin, .Nun, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 106 ∧ verseTotal .Hebrew v1_217 = 6263 := ⟨rfl, rfl⟩

/-- Jeremiah 25:31 (Pym 64, 3839). -/
def v1_218 : VerseOf .Hebrew := [
    [.Bet, .Alef],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Resh, .Yod, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Shin, .Pe, .Tet],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.He, .Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 64 ∧ verseTotal .Hebrew v1_218 = 3839 := ⟨rfl, rfl⟩

/-- Jeremiah 25:32 (Pym 54, 3372). -/
def v1_219 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Nun, .He],
    [.Resh, .Ayin, .He],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Mem, .Gimel, .Vav, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Samekh, .Ayin, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .Ayin, .Vav, .Resh],
    [.Mem, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 54 ∧ verseTotal .Hebrew v1_219 = 3372 := ⟨rfl, rfl⟩

/-- Jeremiah 25:33 (Pym 79, 2498). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Bet, .Resh, .Vav],
    [.Lamed, .Dalet, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 79 ∧ verseTotal .Hebrew v1_220 = 2498 := ⟨rfl, rfl⟩

/-- Jeremiah 25:34 (Pym 72, 3886). -/
def v1_221 : VerseOf .Hebrew := [
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Zayin, .Ayin, .Qof, .Vav],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Shin, .Vav],
    [.Alef, .Dalet, .Yod, .Resh, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Mem, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Tet, .Bet, .Vav, .Het],
    [.Vav, .Tav, .Pe, .Vav, .Tsadi, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Pe, .Lamed, .Tav, .MemFinal],
    [.Kaf, .Kaf, .Lamed, .Yod],
    [.Het, .Mem, .Dalet, .He]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 72 ∧ verseTotal .Hebrew v1_221 = 3886 := ⟨rfl, rfl⟩

/-- Jeremiah 25:35 (Pym 31, 1135). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Dalet],
    [.Mem, .Nun, .Vav, .Samekh],
    [.Mem, .NunFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Pe, .Lamed, .Yod, .Tet, .He],
    [.Mem, .Alef, .Dalet, .Yod, .Resh, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 31 ∧ verseTotal .Hebrew v1_222 = 1135 := ⟨rfl, rfl⟩

/-- Jeremiah 25:36 (Pym 43, 3493). -/
def v1_223 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Tsadi, .Ayin, .Qof, .Tav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Lamed, .Tav],
    [.Alef, .Dalet, .Yod, .Resh, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Resh, .Ayin, .Yod, .Tav, .MemFinal]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 43 ∧ verseTotal .Hebrew v1_223 = 3493 := ⟨rfl, rfl⟩

/-- Jeremiah 25:37 (Pym 28, 1495). -/
def v1_224 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Dalet, .Mem, .Vav],
    [.Nun, .Alef, .Vav, .Tav],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 28 ∧ verseTotal .Hebrew v1_224 = 1495 := ⟨rfl, rfl⟩

/-- Jeremiah 25:38 (Pym 50, 2708). -/
def v1_225 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Bet],
    [.Kaf, .Kaf, .Pe, .Yod, .Resh],
    [.Samekh, .Kaf, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Vav, .NunFinal],
    [.He, .Yod, .Vav, .Nun, .He],
    [.Vav, .Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 50 ∧ verseTotal .Hebrew v1_225 = 2708 := ⟨rfl, rfl⟩

/-- Jeremiah 26:1 (Pym 56, 3120). -/
def v1_226 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 56 ∧ verseTotal .Hebrew v1_226 = 3120 := ⟨rfl, rfl⟩

/-- Jeremiah 26:2 (Pym 96, 6842). -/
def v1_227 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .KafFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Resh, .Ayin],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 96 ∧ verseTotal .Hebrew v1_227 = 6842 := ⟨rfl, rfl⟩

/-- Jeremiah 26:3 (Pym 69, 4931). -/
def v1_228 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Nun, .Het, .Mem, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Het, .Shin, .Bet],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 69 ∧ verseTotal .Hebrew v1_228 = 4931 := ⟨rfl, rfl⟩

/-- Jeremiah 26:4 (Pym 54, 5043). -/
def v1_229 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Tav, .Vav, .Resh, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 54 ∧ verseTotal .Hebrew v1_229 = 5043 := ⟨rfl, rfl⟩

/-- Jeremiah 26:5 (Pym 52, 3573). -/
def v1_230 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Shin, .Kaf, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 52 ∧ verseTotal .Hebrew v1_230 = 3573 := ⟨rfl, rfl⟩

/-- Jeremiah 26:6 (Pym 49, 4217). -/
def v1_231 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Kaf, .Shin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav, .He],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Qof, .Lamed, .Lamed, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 49 ∧ verseTotal .Hebrew v1_231 = 4217 := ⟨rfl, rfl⟩

/-- Jeremiah 26:7 (Pym 57, 2908). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 57 ∧ verseTotal .Hebrew v1_232 = 2908 := ⟨rfl, rfl⟩

/-- Jeremiah 26:8 (Pym 83, 5712). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Tav, .Pe, .Shin, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 83 ∧ verseTotal .Hebrew v1_233 = 5712 := ⟨rfl, rfl⟩

/-- Jeremiah 26:9 (Pym 81, 4832). -/
def v1_234 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Nun, .Bet, .Yod, .Tav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Shin, .Lamed, .Vav],
    [.Yod, .He, .Yod, .He],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Tav, .Het, .Resh, .Bet],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Vav, .Yod, .Qof, .He, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 81 ∧ verseTotal .Hebrew v1_234 = 4832 := ⟨rfl, rfl⟩

/-- Jeremiah 26:10 (Pym 66, 4509). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Het, .Dalet, .Shin]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 66 ∧ verseTotal .Hebrew v1_235 = 4509 := ⟨rfl, rfl⟩

/-- Jeremiah 26:11 (Pym 83, 5112). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .Pe, .Tet],
    [.Mem, .Vav, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 83 ∧ verseTotal .Hebrew v1_236 = 5112 := ⟨rfl, rfl⟩

/-- Jeremiah 26:12 (Pym 84, 5412). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Lamed, .He, .Nun, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 84 ∧ verseTotal .Hebrew v1_237 = 5412 := ⟨rfl, rfl⟩

/-- Jeremiah 26:13 (Pym 69, 3083). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 69 ∧ verseTotal .Hebrew v1_238 = 3083 := ⟨rfl, rfl⟩

/-- Jeremiah 26:14 (Pym 34, 1449). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Kaf, .Tet, .Vav, .Bet],
    [.Vav, .Kaf, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 34 ∧ verseTotal .Hebrew v1_239 = 1449 := ⟨rfl, rfl⟩

/-- Jeremiah 26:15 (Pym 108, 6718). -/
def v1_240 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Yod, .Dalet, .Ayin],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Mem, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Tav, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Mem, .Tav],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 108 ∧ verseTotal .Hebrew v1_240 = 6718 := ⟨rfl, rfl⟩

/-- Jeremiah 26:16 (Pym 75, 3402). -/
def v1_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 75 ∧ verseTotal .Hebrew v1_241 = 3402 := ⟨rfl, rfl⟩

/-- Jeremiah 26:17 (Pym 39, 1931). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 39 ∧ verseTotal .Hebrew v1_242 = 1931 := ⟨rfl, rfl⟩

/-- Jeremiah 26:18 (Pym 112, 6888). -/
def v1_243 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Kaf, .Yod, .He],
    [.He, .Mem, .Vav, .Resh, .Shin, .Tav, .Yod],
    [.He, .Yod, .He],
    [.Nun, .Bet, .Alef],
    [.Bet, .Yod, .Mem, .Yod],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Shin, .Dalet, .He],
    [.Tav, .Het, .Resh, .Shin],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Yod, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Vav, .He, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Bet, .Mem, .Vav, .Tav],
    [.Yod, .Ayin, .Resh]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 112 ∧ verseTotal .Hebrew v1_243 = 6888 := ⟨rfl, rfl⟩

/-- Jeremiah 26:19 (Pym 110, 5722). -/
def v1_244 : VerseOf .Hebrew := [
    [.He, .He, .Mem, .Tav],
    [.He, .Mem, .Tav, .He, .Vav],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Lamed, .Alef],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Het, .Lamed],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 110 ∧ verseTotal .Hebrew v1_244 = 5722 := ⟨rfl, rfl⟩

/-- Jeremiah 26:20 (Pym 85, 5276). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Yod, .He],
    [.Mem, .Tav, .Nun, .Bet, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He, .Vav],
    [.Mem, .Qof, .Resh, .Yod, .Tav],
    [.He, .Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 85 ∧ verseTotal .Hebrew v1_245 = 5276 := ⟨rfl, rfl⟩

/-- Jeremiah 26:21 (Pym 83, 4689). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Mem, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Vav, .Resh, .Yod, .He, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 83 ∧ verseTotal .Hebrew v1_246 = 4689 := ⟨rfl, rfl⟩

/-- Jeremiah 26:22 (Pym 56, 3918). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Bet, .Vav, .Resh],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 56 ∧ verseTotal .Hebrew v1_247 = 3918 := ⟨rfl, rfl⟩

/-- Jeremiah 26:23 (Pym 73, 3549). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Qof, .Bet, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 73 ∧ verseTotal .Hebrew v1_248 = 3549 := ⟨rfl, rfl⟩

/-- Jeremiah 26:24 (Pym 48, 4069). -/
def v1_249 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Yod, .Dalet],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Tav, .Tav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Vav]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 48 ∧ verseTotal .Hebrew v1_249 = 4069 := ⟨rfl, rfl⟩

/-- Jeremiah 27:1 (Pym 62, 3406). -/
def v1_250 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Yod, .He, .Vav, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Vav, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 62 ∧ verseTotal .Hebrew v1_250 = 3406 := ⟨rfl, rfl⟩

/-- Jeremiah 27:2 (Pym 40, 3244). -/
def v1_251 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Vav, .Samekh, .Resh, .Vav, .Tav],
    [.Vav, .Mem, .Tet, .Vav, .Tav],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 40 ∧ verseTotal .Hebrew v1_251 = 3244 := ⟨rfl, rfl⟩

/-- Jeremiah 27:3 (Pym 93, 3358). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 93 ∧ verseTotal .Hebrew v1_252 = 3358 := ⟨rfl, rfl⟩

/-- Jeremiah 27:4 (Pym 58, 3571). -/
def v1_253 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .Yod, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 58 ∧ verseTotal .Hebrew v1_253 = 3571 := ⟨rfl, rfl⟩

/-- Jeremiah 27:5 (Pym 81, 6048). -/
def v1_254 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Kaf, .Het, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Zayin, .Resh, .Vav, .Ayin, .Yod],
    [.He, .Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .He],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 81 ∧ verseTotal .Hebrew v1_254 = 6048 := ⟨rfl, rfl⟩

/-- Jeremiah 27:6 (Pym 71, 5455). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 71 ∧ verseTotal .Hebrew v1_255 = 5455 := ⟨rfl, rfl⟩

/-- Jeremiah 27:7 (Pym 70, 3130). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Alef],
    [.Ayin, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 70 ∧ verseTotal .Hebrew v1_256 = 3130 := ⟨rfl, rfl⟩

/-- Jeremiah 27:8 (Pym 119, 6640). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Gimel, .Vav, .Yod],
    [.Vav, .He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Tsadi, .Vav, .Alef, .Resh, .Vav],
    [.Bet, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Tav, .Mem, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 119 ∧ verseTotal .Hebrew v1_257 = 6640 := ⟨rfl, rfl⟩

/-- Jeremiah 27:9 (Pym 91, 5381). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Qof, .Samekh, .Mem, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Het, .Lamed, .Mem, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Nun, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Shin, .Pe, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 91 ∧ verseTotal .Hebrew v1_258 = 5381 := ⟨rfl, rfl⟩

/-- Jeremiah 27:10 (Pym 53, 3834). -/
def v1_259 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Qof, .Resh],
    [.He, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Resh, .Het, .Yod, .Qof],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Dalet, .Het, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Bet, .Dalet, .Tav, .MemFinal]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 53 ∧ verseTotal .Hebrew v1_259 = 3834 := ⟨rfl, rfl⟩

/-- Jeremiah 27:11 (Pym 65, 3137). -/
def v1_260 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Tsadi, .Vav, .Alef, .Resh, .Vav],
    [.Bet, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .He, .Nun, .Het, .Tav, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .He]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 65 ∧ verseTotal .Hebrew v1_260 = 3137 := ⟨rfl, rfl⟩

/-- Jeremiah 27:12 (Pym 77, 3290). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Vav, .Het, .Yod, .Vav]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 77 ∧ verseTotal .Hebrew v1_261 = 3290 := ⟨rfl, rfl⟩

/-- Jeremiah 27:13 (Pym 62, 4120). -/
def v1_262 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Tav, .Mem, .Vav, .Tav, .Vav],
    [.Alef, .Tav, .He],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 62 ∧ verseTotal .Hebrew v1_262 = 4120 := ⟨rfl, rfl⟩

/-- Jeremiah 27:14 (Pym 65, 3782). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Resh],
    [.He, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 65 ∧ verseTotal .Hebrew v1_263 = 3782 := ⟨rfl, rfl⟩

/-- Jeremiah 27:15 (Pym 71, 3996). -/
def v1_264 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod],
    [.Lamed, .Shin, .Qof, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Dalet, .Yod, .Het, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 71 ∧ verseTotal .Hebrew v1_264 = 3996 := ⟨rfl, rfl⟩

/-- Jeremiah 27:16 (Pym 118, 5894). -/
def v1_265 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Kaf, .MemFinal],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Mem, .Bet, .Bet, .Lamed, .He],
    [.Ayin, .Tav, .He],
    [.Mem, .He, .Resh, .He],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Resh],
    [.He, .Mem, .He],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 118 ∧ verseTotal .Hebrew v1_265 = 5894 := ⟨rfl, rfl⟩

/-- Jeremiah 27:17 (Pym 47, 2978). -/
def v1_266 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Het, .Yod, .Vav],
    [.Lamed, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Het, .Resh, .Bet, .He]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 47 ∧ verseTotal .Hebrew v1_266 = 2978 := ⟨rfl, rfl⟩

/-- Jeremiah 27:18 (Pym 94, 4880). -/
def v1_267 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Shin],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Pe, .Gimel, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Bet, .Alef, .Vav],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 94 ∧ verseTotal .Hebrew v1_267 = 4880 := ⟨rfl, rfl⟩

/-- Jeremiah 27:19 (Pym 65, 4036). -/
def v1_268 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Tav, .Resh],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 65 ∧ verseTotal .Hebrew v1_268 = 4036 := ⟨rfl, rfl⟩

/-- Jeremiah 27:20 (Pym 86, 4521). -/
def v1_269 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het, .MemFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Gimel, .Lamed, .Vav, .Tav, .Vav],
    [.Alef, .Tav],
    [.Yod, .Kaf, .Vav, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Bet, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 86 ∧ verseTotal .Hebrew v1_269 = 4521 := ⟨rfl, rfl⟩

/-- Jeremiah 27:21 (Pym 65, 3892). -/
def v1_270 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 65 ∧ verseTotal .Hebrew v1_270 = 3892 := ⟨rfl, rfl⟩

/-- Jeremiah 27:22 (Pym 62, 2911). -/
def v1_271 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Lamed, .He],
    [.Yod, .Vav, .Bet, .Alef, .Vav],
    [.Vav, .Shin, .Mem, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Pe, .Qof, .Dalet, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Yod, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 62 ∧ verseTotal .Hebrew v1_271 = 2911 := ⟨rfl, rfl⟩

/-- Jeremiah 28:1 (Pym 116, 6969). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .He, .Yod, .Alef],
    [.Bet, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Resh, .Bet, .Ayin, .Yod, .Tav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Vav, .Resh],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Mem, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 116 ∧ verseTotal .Hebrew v1_272 = 6969 := ⟨rfl, rfl⟩

/-- Jeremiah 28:2 (Pym 42, 3186). -/
def v1_273 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 42 ∧ verseTotal .Hebrew v1_273 = 3186 := ⟨rfl, rfl⟩

/-- Jeremiah 28:3 (Pym 84, 4170). -/
def v1_274 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Mem, .Shin, .Yod, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 84 ∧ verseTotal .Hebrew v1_274 = 4170 := ⟨rfl, rfl⟩

/-- Jeremiah 28:4 (Pym 88, 3805). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .Kaf, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Bet, .Lamed, .He],
    [.Alef, .Nun, .Yod],
    [.Mem, .Shin, .Yod, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 88 ∧ verseTotal .Hebrew v1_275 = 3805 := ⟨rfl, rfl⟩

/-- Jeremiah 28:5 (Pym 63, 2062). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 63 ∧ verseTotal .Hebrew v1_276 = 2062 := ⟨rfl, rfl⟩

/-- Jeremiah 28:6 (Pym 86, 4192). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Mem, .NunFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Bet, .Alef, .Tav],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Mem, .Bet, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 86 ∧ verseTotal .Hebrew v1_277 = 4192 := ⟨rfl, rfl⟩

/-- Jeremiah 28:7 (Pym 41, 1829). -/
def v1_278 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 41 ∧ verseTotal .Hebrew v1_278 = 1829 := ⟨rfl, rfl⟩

/-- Jeremiah 28:8 (Pym 77, 4449). -/
def v1_279 : VerseOf .Hebrew := [
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Nun, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Lamed, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Dalet, .Bet, .Resh]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 77 ∧ verseTotal .Hebrew v1_279 = 4449 := ⟨rfl, rfl⟩

/-- Jeremiah 28:9 (Pym 52, 2789). -/
def v1_280 : VerseOf .Hebrew := [
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Bet, .Alef],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Bet, .Alef],
    [.Dalet, .Bet, .Resh],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Mem, .Tav]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 52 ∧ verseTotal .Hebrew v1_280 = 2789 := ⟨rfl, rfl⟩

/-- Jeremiah 28:10 (Pym 45, 2080). -/
def v1_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Vav, .Tet, .He],
    [.Mem, .Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Shin, .Bet, .Resh, .He, .Vav]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 45 ∧ verseTotal .Hebrew v1_281 = 2080 := ⟨rfl, rfl⟩

/-- Jeremiah 28:11 (Pym 104, 5060). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .He],
    [.Alef, .Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Lamed],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Dalet, .Resh, .Kaf, .Vav]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 104 ∧ verseTotal .Hebrew v1_282 = 5060 := ⟨rfl, rfl⟩

/-- Jeremiah 28:12 (Pym 64, 2984). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Bet, .Vav, .Resh],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Vav, .Tet, .He],
    [.Mem, .Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 64 ∧ verseTotal .Hebrew v1_283 = 2984 := ⟨rfl, rfl⟩

/-- Jeremiah 28:13 (Pym 58, 5295). -/
def v1_284 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Tet, .Tav],
    [.Ayin, .TsadiFinal],
    [.Shin, .Bet, .Resh, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Tav, .Het, .Tav, .Yod, .He, .NunFinal],
    [.Mem, .Tet, .Vav, .Tav],
    [.Bet, .Resh, .Zayin, .Lamed]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 58 ∧ verseTotal .Hebrew v1_284 = 5295 := ⟨rfl, rfl⟩

/-- Jeremiah 28:14 (Pym 96, 6378). -/
def v1_285 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Nun, .Tav, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Ayin, .Bet, .Dalet, .He, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Vav]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 96 ∧ verseTotal .Hebrew v1_285 = 6378 := ⟨rfl, rfl⟩

/-- Jeremiah 28:15 (Pym 69, 3880). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav, .He],
    [.He, .Bet, .Tet, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Shin, .Qof, .Resh]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 69 ∧ verseTotal .Hebrew v1_286 = 3880 := ⟨rfl, rfl⟩

/-- Jeremiah 28:16 (Pym 56, 3404). -/
def v1_287 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Shin, .Lamed, .Het, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.He, .Shin, .Nun, .He],
    [.Alef, .Tav, .He],
    [.Mem, .Tav],
    [.Kaf, .Yod],
    [.Samekh, .Resh, .He],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 56 ∧ verseTotal .Hebrew v1_287 = 3404 := ⟨rfl, rfl⟩

/-- Jeremiah 28:17 (Pym 32, 1736). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Bet, .Shin, .Nun, .He],
    [.He, .He, .Yod, .Alef],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 32 ∧ verseTotal .Hebrew v1_288 = 1736 := ⟨rfl, rfl⟩

/-- Jeremiah 29:1 (Pym 103, 5414). -/
def v1_289 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Tav, .Resh],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 103 ∧ verseTotal .Hebrew v1_289 = 5414 := ⟨rfl, rfl⟩

/-- Jeremiah 29:2 (Pym 64, 4113). -/
def v1_290 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.Tsadi, .Alef, .Tav],
    [.Yod, .Kaf, .Nun, .Yod, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Gimel, .Bet, .Yod, .Resh, .He],
    [.Vav, .He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Het, .Resh, .Shin],
    [.Vav, .He, .Mem, .Samekh, .Gimel, .Resh],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 64 ∧ verseTotal .Hebrew v1_290 = 4113 := ⟨rfl, rfl⟩

/-- Jeremiah 29:3 (Pym 70, 3429). -/
def v1_291 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Dalet],
    [.Alef, .Lamed, .Ayin, .Shin, .He],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Vav, .Gimel, .Mem, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Tsadi, .Dalet, .Qof, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Bet, .Lamed, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 70 ∧ verseTotal .Hebrew v1_291 = 3429 := ⟨rfl, rfl⟩

/-- Jeremiah 29:4 (Pym 51, 3131). -/
def v1_292 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 51 ∧ verseTotal .Hebrew v1_292 = 3131 := ⟨rfl, rfl⟩

/-- Jeremiah 29:5 (Pym 31, 2228). -/
def v1_293 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Vav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.Vav, .Nun, .Tet, .Ayin, .Vav],
    [.Gimel, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod, .NunFinal]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 31 ∧ verseTotal .Hebrew v1_293 = 2228 := ⟨rfl, rfl⟩

/-- Jeremiah 29:6 (Pym 85, 5818). -/
def v1_294 : VerseOf .Hebrew := [
    [.Qof, .Het, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Lamed, .Yod, .Dalet, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Vav, .Qof, .Het, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Lamed, .Dalet, .Nun, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Mem, .Ayin, .Tet, .Vav]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 85 ∧ verseTotal .Hebrew v1_294 = 5818 := ⟨rfl, rfl⟩

/-- Jeremiah 29:7 (Pym 67, 4947). -/
def v1_295 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Bet, .Ayin, .Dalet, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Lamed, .Vav, .Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 67 ∧ verseTotal .Hebrew v1_295 = 4947 := ⟨rfl, rfl⟩

/-- Jeremiah 29:8 (Pym 87, 5672). -/
def v1_296 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Yod, .Alef, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Vav, .Qof, .Samekh, .Mem, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Het, .Lamed, .Mem, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Het, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 87 ∧ verseTotal .Hebrew v1_296 = 5672 := ⟨rfl, rfl⟩

/-- Jeremiah 29:9 (Pym 35, 2158). -/
def v1_297 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Shin, .Qof, .Resh],
    [.He, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 35 ∧ verseTotal .Hebrew v1_297 = 2158 := ⟨rfl, rfl⟩

/-- Jeremiah 29:10 (Pym 80, 4847). -/
def v1_298 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Pe, .Yod],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Lamed],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tet, .Vav, .Bet],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 80 ∧ verseTotal .Hebrew v1_298 = 4847 := ⟨rfl, rfl⟩

/-- Jeremiah 29:11 (Pym 74, 6470). -/
def v1_299 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Het, .Shin, .Bet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Het, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Resh, .Ayin, .He],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Vav, .Tav, .Qof, .Vav, .He]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 74 ∧ verseTotal .Hebrew v1_299 = 6470 := ⟨rfl, rfl⟩

/-- Jeremiah 29:12 (Pym 37, 3618). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 37 ∧ verseTotal .Hebrew v1_300 = 3618 := ⟨rfl, rfl⟩

/-- Jeremiah 29:13 (Pym 31, 2976). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .Mem, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Dalet, .Resh, .Shin, .Nun, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 31 ∧ verseTotal .Hebrew v1_301 = 2976 := ⟨rfl, rfl⟩

/-- Jeremiah 29:14 (Pym 113, 9663). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Yod, .Tav, .Kaf, .MemFinal],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Vav, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Het, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Shin, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Shin, .MemFinal]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 113 ∧ verseTotal .Hebrew v1_302 = 9663 := ⟨rfl, rfl⟩

/-- Jeremiah 29:15 (Pym 27, 1120). -/
def v1_303 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 27 ∧ verseTotal .Hebrew v1_303 = 1120 := ⟨rfl, rfl⟩

/-- Jeremiah 29:16 (Pym 74, 3342). -/
def v1_304 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Gimel, .Vav, .Lamed, .He]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 74 ∧ verseTotal .Hebrew v1_304 = 3342 := ⟨rfl, rfl⟩

/-- Jeremiah 29:17 (Pym 78, 7045). -/
def v1_305 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Shin, .Lamed, .Het],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.Mem, .Resh, .Ayin]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 78 ∧ verseTotal .Hebrew v1_305 = 7045 := ⟨rfl, rfl⟩

/-- Jeremiah 29:18 (Pym 89, 6441). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Dalet, .Pe, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Lamed, .Zayin, .Vav, .Ayin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef, .Lamed, .He],
    [.Vav, .Lamed, .Shin, .Mem, .He],
    [.Vav, .Lamed, .Shin, .Resh, .Qof, .He],
    [.Vav, .Lamed, .Het, .Resh, .Pe, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Het, .Tav, .Yod, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 89 ∧ verseTotal .Hebrew v1_306 = 6441 := ⟨rfl, rfl⟩

/-- Jeremiah 29:19 (Pym 73, 5763). -/
def v1_307 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 73 ∧ verseTotal .Hebrew v1_307 = 5763 := ⟨rfl, rfl⟩

/-- Jeremiah 29:20 (Pym 41, 3108). -/
def v1_308 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 41 ∧ verseTotal .Hebrew v1_308 = 3108 := ⟨rfl, rfl⟩

/-- Jeremiah 29:21 (Pym 107, 5573). -/
def v1_309 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Qof, .Vav, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod],
    [.Shin, .Qof, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .He, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 107 ∧ verseTotal .Hebrew v1_309 = 5573 := ⟨rfl, rfl⟩

/-- Jeremiah 29:22 (Pym 69, 3517). -/
def v1_310 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Mem, .He, .MemFinal],
    [.Qof, .Lamed, .Lamed, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Bet, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Vav, .Kaf, .Alef, .Het, .Bet],
    [.Alef, .Shin, .Resh],
    [.Qof, .Lamed, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 69 ∧ verseTotal .Hebrew v1_310 = 3517 := ⟨rfl, rfl⟩

/-- Jeremiah 29:23 (Pym 82, 5725). -/
def v1_311 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Nun, .Bet, .Lamed, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Alef, .Pe, .Vav],
    [.Alef, .Tav],
    [.Nun, .Shin, .Yod],
    [.Resh, .Ayin, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Shin, .Mem, .Yod],
    [.Shin, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Vav],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Ayin, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 82 ∧ verseTotal .Hebrew v1_311 = 5725 := ⟨rfl, rfl⟩

/-- Jeremiah 29:24 (Pym 23, 1523). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod, .He, .Vav],
    [.He, .Nun, .Het, .Lamed, .Mem, .Yod],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 23 ∧ verseTotal .Hebrew v1_312 = 1523 := ⟨rfl, rfl⟩

/-- Jeremiah 29:25 (Pym 101, 6783). -/
def v1_313 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Shin, .Lamed, .Het, .Tav],
    [.Bet, .Shin, .Mem, .Kaf, .He],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tsadi, .Pe, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 101 ∧ verseTotal .Hebrew v1_313 = 6783 := ⟨rfl, rfl⟩

/-- Jeremiah 29:26 (Pym 81, 6181). -/
def v1_314 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .Nun, .KafFinal],
    [.Kaf, .He, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Mem, .Shin, .Gimel, .Ayin],
    [.Vav, .Mem, .Tav, .Nun, .Bet, .Alef],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Vav, .Alef, .Lamed],
    [.He, .Tsadi, .Yod, .Nun, .Qof]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 81 ∧ verseTotal .Hebrew v1_314 = 6181 := ⟨rfl, rfl⟩

/-- Jeremiah 29:27 (Pym 35, 3056). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Gimel, .Ayin, .Resh, .Tav],
    [.Bet, .Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Ayin, .Nun, .Tav, .Tav, .Yod],
    [.He, .Mem, .Tav, .Nun, .Bet, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 35 ∧ verseTotal .Hebrew v1_315 = 3056 := ⟨rfl, rfl⟩

/-- Jeremiah 29:28 (Pym 60, 3415). -/
def v1_316 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Kaf, .He],
    [.He, .Yod, .Alef],
    [.Bet, .Nun, .Vav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.Vav, .Nun, .Tet, .Ayin, .Vav],
    [.Gimel, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 60 ∧ verseTotal .Hebrew v1_316 = 3415 := ⟨rfl, rfl⟩

/-- Jeremiah 29:29 (Pym 39, 1804). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Tsadi, .Pe, .Nun, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 39 ∧ verseTotal .Hebrew v1_317 = 1804 := ⟨rfl, rfl⟩

/-- Jeremiah 29:30 (Pym 23, 836). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 23 ∧ verseTotal .Hebrew v1_318 = 836 := ⟨rfl, rfl⟩

/-- Jeremiah 29:31 (Pym 81, 4946). -/
def v1_319 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.He, .Nun, .Het, .Lamed, .Mem, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Bet, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Tet, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Qof, .Resh]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 81 ∧ verseTotal .Hebrew v1_319 = 4946 := ⟨rfl, rfl⟩

/-- Jeremiah 29:32 (Pym 109, 5137). -/
def v1_320 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.He, .Nun, .Het, .Lamed, .Mem, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Bet, .Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Samekh, .Resh, .He],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 109 ∧ verseTotal .Hebrew v1_320 = 5137 := ⟨rfl, rfl⟩

/-- Jeremiah 30:1 (Pym 29, 1772). -/
def v1_321 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 29 ∧ verseTotal .Hebrew v1_321 = 1772 := ⟨rfl, rfl⟩

/-- Jeremiah 30:2 (Pym 54, 3883). -/
def v1_322 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Tav, .Bet],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Samekh, .Pe, .Resh]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 54 ∧ verseTotal .Hebrew v1_322 = 3883 := ⟨rfl, rfl⟩

/-- Jeremiah 30:3 (Pym 84, 6608). -/
def v1_323 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Vav, .He]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 84 ∧ verseTotal .Hebrew v1_323 = 6608 := ⟨rfl, rfl⟩

/-- Jeremiah 30:4 (Pym 35, 1675). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 35 ∧ verseTotal .Hebrew v1_324 = 1675 := ⟨rfl, rfl⟩

/-- Jeremiah 30:5 (Pym 34, 1676). -/
def v1_325 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Lamed],
    [.Het, .Resh, .Dalet, .He],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Pe, .Het, .Dalet],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 34 ∧ verseTotal .Hebrew v1_325 = 1676 := ⟨rfl, rfl⟩

/-- Jeremiah 30:6 (Pym 67, 3051). -/
def v1_326 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Lamed, .Vav],
    [.Nun, .Alef],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .Lamed, .Dalet],
    [.Zayin, .Kaf, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Resh],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Het, .Lamed, .Tsadi, .Yod, .Vav],
    [.Kaf, .Yod, .Vav, .Lamed, .Dalet, .He],
    [.Vav, .Nun, .He, .Pe, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Yod, .Resh, .Qof, .Vav, .NunFinal]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 67 ∧ verseTotal .Hebrew v1_326 = 3051 := ⟨rfl, rfl⟩

/-- Jeremiah 30:7 (Pym 48, 1870). -/
def v1_327 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .He, .Vav],
    [.Vav, .Ayin, .Tav],
    [.Tsadi, .Resh, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Mem, .Mem, .Nun, .He],
    [.Yod, .Vav, .Shin, .Ayin]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 48 ∧ verseTotal .Hebrew v1_327 = 1870 := ⟨rfl, rfl⟩

/-- Jeremiah 30:8 (Pym 69, 3556). -/
def v1_328 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Shin, .Bet, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal],
    [.Vav, .Mem, .Vav, .Samekh, .Resh, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Nun, .Tav, .Qof],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Zayin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 69 ∧ verseTotal .Hebrew v1_328 = 3556 := ⟨rfl, rfl⟩

/-- Jeremiah 30:9 (Pym 37, 1884). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Qof, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 37 ∧ verseTotal .Hebrew v1_329 = 1884 := ⟨rfl, rfl⟩

/-- Jeremiah 30:10 (Pym 93, 6798). -/
def v1_330 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Vav, .Shin, .Yod, .Ayin, .KafFinal],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Shin, .Qof, .Tet],
    [.Vav, .Shin, .Alef, .Nun, .NunFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 93 ∧ verseTotal .Hebrew v1_330 = 6798 := ⟨rfl, rfl⟩

/-- Jeremiah 30:11 (Pym 87, 5531). -/
def v1_331 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Lamed, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Shin, .MemFinal],
    [.Alef, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Lamed, .He],
    [.Vav, .Yod, .Samekh, .Resh, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Nun, .Qof, .He],
    [.Lamed, .Alef],
    [.Alef, .Nun, .Qof, .KafFinal]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 87 ∧ verseTotal .Hebrew v1_331 = 5531 := ⟨rfl, rfl⟩

/-- Jeremiah 30:12 (Pym 28, 1804). -/
def v1_332 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Nun, .Vav, .Shin],
    [.Lamed, .Shin, .Bet, .Resh, .KafFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Mem, .Kaf, .Tav, .KafFinal]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 28 ∧ verseTotal .Hebrew v1_332 = 1804 := ⟨rfl, rfl⟩

/-- Jeremiah 30:13 (Pym 28, 1785). -/
def v1_333 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Dalet, .NunFinal],
    [.Dalet, .Yod, .Nun, .KafFinal],
    [.Lamed, .Mem, .Zayin, .Vav, .Resh],
    [.Resh, .Pe, .Alef, .Vav, .Tav],
    [.Tav, .Ayin, .Lamed, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 28 ∧ verseTotal .Hebrew v1_333 = 1785 := ⟨rfl, rfl⟩

/-- Jeremiah 30:14 (Pym 66, 4080). -/
def v1_334 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Alef, .He, .Bet, .Yod, .KafFinal],
    [.Shin, .Kaf, .Het, .Vav, .KafFinal],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Resh, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Kaf, .Tav],
    [.Alef, .Vav, .Yod, .Bet],
    [.He, .Kaf, .Yod, .Tav, .Yod, .KafFinal],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Alef, .Kaf, .Zayin, .Resh, .Yod],
    [.Ayin, .Lamed],
    [.Resh, .Bet],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Het, .Tet, .Alef, .Tav, .Yod, .KafFinal]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 66 ∧ verseTotal .Hebrew v1_334 = 4080 := ⟨rfl, rfl⟩

/-- Jeremiah 30:15 (Pym 49, 3662). -/
def v1_335 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Zayin, .Ayin, .Qof],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Resh, .KafFinal],
    [.Alef, .Nun, .Vav, .Shin],
    [.Mem, .Kaf, .Alef, .Bet, .KafFinal],
    [.Ayin, .Lamed],
    [.Resh, .Bet],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Het, .Tet, .Alef, .Tav, .Yod, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Lamed, .He],
    [.Lamed, .KafFinal]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 49 ∧ verseTotal .Hebrew v1_335 = 3662 := ⟨rfl, rfl⟩

/-- Jeremiah 30:16 (Pym 61, 2589). -/
def v1_336 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed, .Yod, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Resh, .Yod, .KafFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Bet, .Shin, .Bet, .Yod],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .He, .Yod, .Vav],
    [.Shin, .Alef, .Samekh, .Yod, .KafFinal],
    [.Lamed, .Mem, .Shin, .Samekh, .He],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Zayin, .Zayin, .Yod, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Bet, .Zayin]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 61 ∧ verseTotal .Hebrew v1_336 = 2589 := ⟨rfl, rfl⟩

/-- Jeremiah 30:17 (Pym 59, 2599). -/
def v1_337 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Ayin, .Lamed, .He],
    [.Alef, .Resh, .Kaf, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .Mem, .Kaf, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Resh, .Pe, .Alef, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Nun, .Dalet, .Het, .He],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Yod, .Alef],
    [.Dalet, .Resh, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 59 ∧ verseTotal .Hebrew v1_337 = 2599 := ⟨rfl, rfl⟩

/-- Jeremiah 30:18 (Pym 70, 5210). -/
def v1_338 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Bet],
    [.Shin, .Bet, .Vav, .Tav],
    [.Alef, .He, .Lamed, .Yod],
    [.Yod, .Ayin, .Qof, .Vav, .Bet],
    [.Vav, .Mem, .Shin, .Kaf, .Nun, .Tav, .Yod, .Vav],
    [.Alef, .Resh, .Het, .MemFinal],
    [.Vav, .Nun, .Bet, .Nun, .Tav, .He],
    [.Ayin, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Tav, .Lamed, .He],
    [.Vav, .Alef, .Resh, .Mem, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Vav],
    [.Yod, .Shin, .Bet]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 70 ∧ verseTotal .Hebrew v1_338 = 5210 := ⟨rfl, rfl⟩

/-- Jeremiah 30:19 (Pym 52, 2982). -/
def v1_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .He, .MemFinal],
    [.Tav, .Vav, .Dalet, .He],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Mem, .Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Ayin, .Tet, .Vav],
    [.Vav, .He, .Kaf, .Bet, .Dalet, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tsadi, .Ayin, .Resh, .Vav]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 52 ∧ verseTotal .Hebrew v1_339 = 2982 := ⟨rfl, rfl⟩

/-- Jeremiah 30:20 (Pym 40, 2285). -/
def v1_340 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Kaf, .Qof, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Dalet, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Tav, .Kaf, .Vav, .NunFinal],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Lamed, .Het, .Tsadi, .Yod, .Vav]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 40 ∧ verseTotal .Hebrew v1_340 = 2285 := ⟨rfl, rfl⟩

/-- Jeremiah 30:21 (Pym 72, 4049). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Dalet, .Yod, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Mem, .Shin, .Lamed, .Vav],
    [.Mem, .Qof, .Resh, .Bet, .Vav],
    [.Yod, .Tsadi, .Alef],
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Nun, .Gimel, .Shin],
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Zayin, .He],
    [.Ayin, .Resh, .Bet],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Lamed, .Gimel, .Shin, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 72 ∧ verseTotal .Hebrew v1_341 = 4049 := ⟨rfl, rfl⟩

/-- Jeremiah 30:22 (Pym 29, 965). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 29 ∧ verseTotal .Hebrew v1_342 = 965 := ⟨rfl, rfl⟩

/-- Jeremiah 30:23 (Pym 41, 3429). -/
def v1_343 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Samekh, .Ayin, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Het, .Mem, .He],
    [.Yod, .Tsadi, .Alef, .He],
    [.Samekh, .Ayin, .Resh],
    [.Mem, .Tav, .Gimel, .Vav, .Resh, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Het, .Vav, .Lamed]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 41 ∧ verseTotal .Hebrew v1_343 = 3429 := ⟨rfl, rfl⟩

/-- Jeremiah 30:24 (Pym 58, 3989). -/
def v1_344 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Shin, .Tav, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.He, .Qof, .Yod, .Mem, .Vav],
    [.Mem, .Zayin, .Mem, .Vav, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Tav, .Bet, .Vav, .Nun, .Nun, .Vav],
    [.Bet, .He]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 58 ∧ verseTotal .Hebrew v1_344 = 3989 := ⟨rfl, rfl⟩

/-- Jeremiah 31:1 (Pym 51, 2469). -/
def v1_345 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Mem, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 51 ∧ verseTotal .Hebrew v1_345 = 2469 := ⟨rfl, rfl⟩

/-- Jeremiah 31:2 (Pym 45, 2499). -/
def v1_346 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Shin, .Resh, .Yod, .Dalet, .Yod],
    [.Het, .Resh, .Bet],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Lamed, .He, .Resh, .Gimel, .Yod, .Ayin, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 45 ∧ verseTotal .Hebrew v1_346 = 2499 := ⟨rfl, rfl⟩

/-- Jeremiah 31:3 (Pym 43, 2706). -/
def v1_347 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Resh, .Alef, .He],
    [.Lamed, .Yod],
    [.Vav, .Alef, .He, .Bet, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .He, .Bet, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Mem, .Shin, .Kaf, .Tav, .Yod, .KafFinal],
    [.Het, .Samekh, .Dalet]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 43 ∧ verseTotal .Hebrew v1_347 = 2706 := ⟨rfl, rfl⟩

/-- Jeremiah 31:4 (Pym 50, 4215). -/
def v1_348 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Bet, .Nun, .KafFinal],
    [.Vav, .Nun, .Bet, .Nun, .Yod, .Tav],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Ayin, .Dalet, .Yod],
    [.Tav, .Pe, .Yod, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Tav],
    [.Bet, .Mem, .Het, .Vav, .Lamed],
    [.Mem, .Shin, .Het, .Qof, .Yod, .MemFinal]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 50 ∧ verseTotal .Hebrew v1_348 = 4215 := ⟨rfl, rfl⟩

/-- Jeremiah 31:5 (Pym 35, 2086). -/
def v1_349 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.Tav, .Tet, .Ayin, .Yod],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Bet, .He, .Resh, .Yod],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Nun, .Tet, .Ayin, .Vav],
    [.Nun, .Tet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Lamed, .Lamed, .Vav]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 35 ∧ verseTotal .Hebrew v1_349 = 2086 := ⟨rfl, rfl⟩

/-- Jeremiah 31:6 (Pym 49, 2259). -/
def v1_350 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Yod, .Vav, .MemFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Nun, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Qof, .Vav, .Mem, .Vav],
    [.Vav, .Nun, .Ayin, .Lamed, .He],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 49 ∧ verseTotal .Hebrew v1_350 = 2259 := ⟨rfl, rfl⟩

/-- Jeremiah 31:7 (Pym 77, 5393). -/
def v1_351 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Nun, .Vav],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Mem, .Het, .He],
    [.Vav, .Tsadi, .He, .Lamed, .Vav],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.He, .Lamed, .Lamed, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.He, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 77 ∧ verseTotal .Hebrew v1_351 = 5393 := ⟨rfl, rfl⟩

/-- Jeremiah 31:8 (Pym 72, 4513). -/
def v1_352 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod, .MemFinal],
    [.Mem, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .MemFinal],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Pe, .Samekh, .Het],
    [.He, .Resh, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Tav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Qof, .He, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.He, .Nun, .He]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 72 ∧ verseTotal .Hebrew v1_352 = 4513 := ⟨rfl, rfl⟩

/-- Jeremiah 31:9 (Pym 83, 3830). -/
def v1_353 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Kaf, .Yod],
    [.Yod, .Bet, .Alef, .Vav],
    [.Vav, .Bet, .Tav, .Het, .Nun, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Vav, .Bet, .Yod, .Lamed, .MemFinal],
    [.Alef, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Het, .Lamed, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Yod, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Shin, .Lamed, .Vav],
    [.Bet, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Bet],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Resh, .Yod],
    [.He, .Vav, .Alef]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 83 ∧ verseTotal .Hebrew v1_353 = 3830 := ⟨rfl, rfl⟩

/-- Jeremiah 31:10 (Pym 64, 3623). -/
def v1_354 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Alef, .Yod, .Yod, .MemFinal],
    [.Mem, .Mem, .Resh, .Het, .Qof],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Zayin, .Resh, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Qof, .Bet, .Tsadi, .Nun, .Vav],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Kaf, .Resh, .Ayin, .He],
    [.Ayin, .Dalet, .Resh, .Vav]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 64 ∧ verseTotal .Hebrew v1_354 = 3623 := ⟨rfl, rfl⟩

/-- Jeremiah 31:11 (Pym 30, 1079). -/
def v1_355 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Pe, .Dalet, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Gimel, .Alef, .Lamed, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Het, .Zayin, .Qof],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 30 ∧ verseTotal .Hebrew v1_355 = 1079 := ⟨rfl, rfl⟩

/-- Jeremiah 31:12 (Pym 96, 4824). -/
def v1_356 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Vav, .Resh, .Nun, .Nun, .Vav],
    [.Bet, .Mem, .Resh, .Vav, .MemFinal],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Nun, .He, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Tav, .Yod, .Resh, .Shin],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Tsadi, .He, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Kaf, .Gimel, .NunFinal],
    [.Resh, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .Pe, .Vav],
    [.Lamed, .Dalet, .Alef, .Bet, .He],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 96 ∧ verseTotal .Hebrew v1_356 = 4824 := ⟨rfl, rfl⟩

/-- Jeremiah 31:13 (Pym 67, 4579). -/
def v1_357 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Shin, .Mem, .Het],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Bet, .Mem, .Het, .Vav, .Lamed],
    [.Vav, .Bet, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .He, .Pe, .Kaf, .Tav, .Yod],
    [.Alef, .Bet, .Lamed, .MemFinal],
    [.Lamed, .Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Nun, .Het, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Het, .Tav, .Yod, .MemFinal],
    [.Mem, .Yod, .Gimel, .Vav, .Nun, .MemFinal]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 67 ∧ verseTotal .Hebrew v1_357 = 4579 := ⟨rfl, rfl⟩

/-- Jeremiah 31:14 (Pym 40, 2605). -/
def v1_358 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Yod, .Tav, .Yod],
    [.Nun, .Pe, .Shin],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Dalet, .Shin, .NunFinal],
    [.Vav, .Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.Tet, .Vav, .Bet, .Yod],
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 40 ∧ verseTotal .Hebrew v1_358 = 2605 := ⟨rfl, rfl⟩

/-- Jeremiah 31:15 (Pym 68, 3143). -/
def v1_359 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Resh, .Mem, .He],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Nun, .He, .Yod],
    [.Bet, .Kaf, .Yod],
    [.Tav, .Mem, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.Resh, .Het, .Lamed],
    [.Mem, .Bet, .Kaf, .He],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .He],
    [.Mem, .Alef, .Nun, .He],
    [.Lamed, .He, .Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .Nun, .Vav]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 68 ∧ verseTotal .Hebrew v1_359 = 3143 := ⟨rfl, rfl⟩

/-- Jeremiah 31:16 (Pym 64, 3286). -/
def v1_360 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Nun, .Ayin, .Yod],
    [.Qof, .Vav, .Lamed, .KafFinal],
    [.Mem, .Bet, .Kaf, .Yod],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Mem, .Dalet, .Mem, .Ayin, .He],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Shin, .Kaf, .Resh],
    [.Lamed, .Pe, .Ayin, .Lamed, .Tav, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Bet, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 64 ∧ verseTotal .Hebrew v1_360 = 3286 := ⟨rfl, rfl⟩

/-- Jeremiah 31:17 (Pym 35, 2140). -/
def v1_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin],
    [.Tav, .Qof, .Vav, .He],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .Tav, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Bet, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Bet, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 35 ∧ verseTotal .Hebrew v1_361 = 2140 := ⟨rfl, rfl⟩

/-- Jeremiah 31:18 (Pym 65, 4507). -/
def v1_362 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Vav, .Ayin],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Tav, .Nun, .Vav, .Dalet, .Dalet],
    [.Yod, .Samekh, .Resh, .Tav, .Nun, .Yod],
    [.Vav, .Alef, .Vav, .Samekh, .Resh],
    [.Kaf, .Ayin, .Gimel, .Lamed],
    [.Lamed, .Alef],
    [.Lamed, .Mem, .Dalet],
    [.He, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Vav, .Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 65 ∧ verseTotal .Hebrew v1_362 = 4507 := ⟨rfl, rfl⟩

/-- Jeremiah 31:19 (Pym 64, 5501). -/
def v1_363 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Vav, .Bet, .Yod],
    [.Nun, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Dalet, .Ayin, .Yod],
    [.Samekh, .Pe, .Qof, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.Bet, .Shin, .Tav, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Kaf, .Lamed, .Mem, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Het, .Resh, .Pe, .Tav],
    [.Nun, .Ayin, .Vav, .Resh, .Yod]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 64 ∧ verseTotal .Hebrew v1_363 = 5501 := ⟨rfl, rfl⟩

/-- Jeremiah 31:20 (Pym 76, 3569). -/
def v1_364 : VerseOf .Hebrew := [
    [.He, .Bet, .NunFinal],
    [.Yod, .Qof, .Yod, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Lamed, .Dalet],
    [.Shin, .Ayin, .Shin, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Vav],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Zayin, .Kaf, .Resh, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Mem, .Vav],
    [.Mem, .Ayin, .Yod],
    [.Lamed, .Vav],
    [.Resh, .Het, .MemFinal],
    [.Alef, .Resh, .Het, .Mem, .Nun, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 76 ∧ verseTotal .Hebrew v1_364 = 3569 := ⟨rfl, rfl⟩

/-- Jeremiah 31:21 (Pym 69, 5655). -/
def v1_365 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Yod, .Bet, .Yod],
    [.Lamed, .KafFinal],
    [.Tsadi, .Yod, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Yod],
    [.Lamed, .KafFinal],
    [.Tav, .Mem, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .Mem, .Samekh, .Lamed, .He],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Lamed, .Kaf, .Tav, .Yod],
    [.Shin, .Vav, .Bet, .Yod],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Bet, .Yod],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Yod, .KafFinal],
    [.Alef, .Lamed, .He]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 69 ∧ verseTotal .Hebrew v1_365 = 5655 := ⟨rfl, rfl⟩

/-- Jeremiah 31:22 (Pym 50, 3960). -/
def v1_366 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Tav, .Tav, .Het, .Mem, .Qof, .Yod, .NunFinal],
    [.He, .Bet, .Tav],
    [.He, .Shin, .Vav, .Bet, .Bet, .He],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Qof, .Bet, .He],
    [.Tav, .Samekh, .Vav, .Bet, .Bet],
    [.Gimel, .Bet, .Resh]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 50 ∧ verseTotal .Hebrew v1_366 = 3960 := ⟨rfl, rfl⟩

/-- Jeremiah 31:23 (Pym 88, 5577). -/
def v1_367 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Yod, .Vav],
    [.Bet, .Shin, .Vav, .Bet, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav, .MemFinal],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Vav, .He],
    [.Tsadi, .Dalet, .Qof],
    [.He, .Resh],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 88 ∧ verseTotal .Hebrew v1_367 = 5577 := ⟨rfl, rfl⟩

/-- Jeremiah 31:24 (Pym 37, 1470). -/
def v1_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Samekh, .Ayin, .Vav],
    [.Bet, .Ayin, .Dalet, .Resh]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 37 ∧ verseTotal .Hebrew v1_368 = 1470 := ⟨rfl, rfl⟩

/-- Jeremiah 31:25 (Pym 30, 2235). -/
def v1_369 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Resh, .Vav, .Yod, .Tav, .Yod],
    [.Nun, .Pe, .Shin],
    [.Ayin, .Yod, .Pe, .He],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Dalet, .Alef, .Bet, .He],
    [.Mem, .Lamed, .Alef, .Tav, .Yod]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 30 ∧ verseTotal .Hebrew v1_369 = 2235 := ⟨rfl, rfl⟩

/-- Jeremiah 31:26 (Pym 27, 2419). -/
def v1_370 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.He, .Qof, .Yod, .Tsadi, .Tav, .Yod],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Vav, .Shin, .Nun, .Tav, .Yod],
    [.Ayin, .Resh, .Bet, .He],
    [.Lamed, .Yod]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 27 ∧ verseTotal .Hebrew v1_370 = 2419 := ⟨rfl, rfl⟩

/-- Jeremiah 31:27 (Pym 59, 3883). -/
def v1_371 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Zayin, .Resh, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Zayin, .Resh, .Ayin],
    [.Bet, .He, .Mem, .He]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 59 ∧ verseTotal .Hebrew v1_371 = 3883 := ⟨rfl, rfl⟩

/-- Jeremiah 31:28 (Pym 75, 4960). -/
def v1_372 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Nun, .Tav, .Vav, .Shin],
    [.Vav, .Lamed, .Nun, .Tav, .Vav, .TsadiFinal],
    [.Vav, .Lamed, .He, .Resh, .Samekh],
    [.Vav, .Lamed, .He, .Alef, .Bet, .Yod, .Dalet],
    [.Vav, .Lamed, .He, .Resh, .Ayin],
    [.Kaf, .NunFinal],
    [.Alef, .Shin, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Vav, .Lamed, .Nun, .Tet, .Vav, .Ayin],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 75 ∧ verseTotal .Hebrew v1_372 = 4960 := ⟨rfl, rfl⟩

/-- Jeremiah 31:29 (Pym 43, 2286). -/
def v1_373 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Bet, .Vav, .Tav],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Samekh, .Resh],
    [.Vav, .Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Tav, .Qof, .He, .Yod, .Nun, .He]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 43 ∧ verseTotal .Hebrew v1_373 = 2286 := ⟨rfl, rfl⟩

/-- Jeremiah 31:30 (Pym 40, 2331). -/
def v1_374 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Vav, .Nun, .Vav],
    [.Yod, .Mem, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Alef, .Kaf, .Lamed],
    [.He, .Bet, .Samekh, .Resh],
    [.Tav, .Qof, .He, .Yod, .Nun, .He],
    [.Shin, .Nun, .Yod, .Vav]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 40 ∧ verseTotal .Hebrew v1_374 = 2331 := ⟨rfl, rfl⟩

/-- Jeremiah 31:31 (Pym 52, 4098). -/
def v1_375 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Resh, .Yod, .Tav],
    [.Het, .Dalet, .Shin, .He]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 52 ∧ verseTotal .Hebrew v1_375 = 4098 := ⟨rfl, rfl⟩

/-- Jeremiah 31:32 (Pym 87, 6414). -/
def v1_376 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Kaf, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof, .Yod],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.He, .Pe, .Resh, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Ayin, .Lamed, .Tav, .Yod],
    [.Bet, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 87 ∧ verseTotal .Hebrew v1_376 = 6414 := ⟨rfl, rfl⟩

/-- Jeremiah 31:33 (Pym 102, 8198). -/
def v1_377 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Zayin, .Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Lamed, .Bet, .MemFinal],
    [.Alef, .Kaf, .Tav, .Bet, .Nun, .He],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 102 ∧ verseTotal .Hebrew v1_377 = 8198 := ⟨rfl, rfl⟩

/-- Jeremiah 31:34 (Pym 105, 5061). -/
def v1_378 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Mem, .Dalet, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Kaf, .Vav, .Lamed, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Vav, .Tav, .Yod],
    [.Lamed, .Mem, .Qof, .Tet, .Nun, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Samekh, .Lamed, .Het],
    [.Lamed, .Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Lamed, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Zayin, .Kaf, .Resh],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 105 ∧ verseTotal .Hebrew v1_378 = 5061 := ⟨rfl, rfl⟩

/-- Jeremiah 31:35 (Pym 71, 4222). -/
def v1_379 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Shin, .Mem, .Shin],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Het, .Qof, .Tav],
    [.Yod, .Resh, .Het],
    [.Vav, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Lamed, .Yod, .Lamed, .He],
    [.Resh, .Gimel, .Ayin],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Mem, .Vav],
    [.Gimel, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 71 ∧ verseTotal .Hebrew v1_379 = 4222 := ⟨rfl, rfl⟩

/-- Jeremiah 31:36 (Pym 61, 3312). -/
def v1_380 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Mem, .Shin, .Vav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Tav, .Vav],
    [.Mem, .He, .Yod, .Vav, .Tav],
    [.Gimel, .Vav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 61 ∧ verseTotal .Hebrew v1_380 = 3312 := ⟨rfl, rfl⟩

/-- Jeremiah 31:37 (Pym 80, 4043). -/
def v1_381 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .Mem, .Dalet, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Het, .Qof, .Resh, .Vav],
    [.Mem, .Vav, .Samekh, .Dalet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Mem, .Alef, .Samekh],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 80 ∧ verseTotal .Hebrew v1_381 = 4043 := ⟨rfl, rfl⟩

/-- Jeremiah 31:38 (Pym 46, 2097). -/
def v1_382 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Bet, .Nun, .Tav, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Gimel, .Dalet, .Lamed],
    [.Het, .Nun, .Nun, .Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Pe, .Nun, .He]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 46 ∧ verseTotal .Hebrew v1_382 = 2097 := ⟨rfl, rfl⟩

/-- Jeremiah 31:39 (Pym 35, 1791). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Qof, .Vav, .He],
    [.He, .Mem, .Dalet, .He],
    [.Nun, .Gimel, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.Gimel, .Resh, .Bet],
    [.Vav, .Nun, .Samekh, .Bet],
    [.Gimel, .Ayin, .Tav, .He]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 35 ∧ verseTotal .Hebrew v1_383 = 1791 := ⟨rfl, rfl⟩

/-- Jeremiah 31:40 (Pym 85, 5937). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Qof],
    [.He, .Pe, .Gimel, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Dalet, .Shin, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .Mem, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Pe, .Nun, .Tav],
    [.Shin, .Ayin, .Resh],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Tav, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Resh, .Samekh],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 85 ∧ verseTotal .Hebrew v1_384 = 5937 := ⟨rfl, rfl⟩

/-- Jeremiah 32:1 (Pym 78, 5907). -/
def v1_385 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Ayin, .Shin, .Resh, .Yod, .Tav],
    [.Lamed, .Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .Alef],
    [.He, .Shin, .Nun, .He],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 78 ∧ verseTotal .Hebrew v1_385 = 5907 := ⟨rfl, rfl⟩

/-- Jeremiah 32:2 (Pym 66, 3226). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Zayin],
    [.Het, .Yod, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Lamed, .Vav, .Alef],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 66 ∧ verseTotal .Hebrew v1_386 = 3226 := ⟨rfl, rfl⟩

/-- Jeremiah 32:3 (Pym 79, 4225). -/
def v1_387 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Kaf, .Lamed, .Alef, .Vav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Tav, .He],
    [.Nun, .Bet, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Lamed, .Kaf, .Dalet, .He]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 79 ∧ verseTotal .Hebrew v1_387 = 4225 := ⟨rfl, rfl⟩

/-- Jeremiah 32:4 (Pym 79, 3948). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Mem, .Yod, .Dalet],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Nun, .Tav, .NunFinal],
    [.Yod, .Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Pe, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Pe, .Yod, .Vav],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Vav],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 79 ∧ verseTotal .Hebrew v1_388 = 3948 := ⟨rfl, rfl⟩

/-- Jeremiah 32:5 (Pym 62, 3759). -/
def v1_389 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Lamed],
    [.Yod, .Vav, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Vav, .Shin, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Dalet],
    [.Pe, .Qof, .Dalet, .Yod],
    [.Alef, .Tav, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Lamed, .Yod, .Het, .Vav]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 62 ∧ verseTotal .Hebrew v1_389 = 3759 := ⟨rfl, rfl⟩

/-- Jeremiah 32:6 (Pym 28, 1092). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 28 ∧ verseTotal .Hebrew v1_390 = 1092 := ⟨rfl, rfl⟩

/-- Jeremiah 32:7 (Pym 63, 4462). -/
def v1_391 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Het, .Nun, .Mem, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .MemFinal],
    [.Dalet, .Dalet, .KafFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .KafFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Gimel, .Alef, .Lamed, .He],
    [.Lamed, .Qof, .Nun, .Vav, .Tav]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 63 ∧ verseTotal .Hebrew v1_391 = 4462 := ⟨rfl, rfl⟩

/-- Jeremiah 32:8 (Pym 117, 6392). -/
def v1_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Het, .Nun, .Mem, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Dalet, .Dalet, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Nun, .He],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Lamed, .KafFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Yod, .Resh, .Shin, .He],
    [.Vav, .Lamed, .KafFinal],
    [.He, .Gimel, .Alef, .Lamed, .He],
    [.Qof, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 117 ∧ verseTotal .Hebrew v1_392 = 6392 := ⟨rfl, rfl⟩

/-- Jeremiah 32:9 (Pym 65, 5593). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Mem, .Alef, .Tav],
    [.Het, .Nun, .Mem, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Dalet, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .Qof, .Lamed, .He],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .He],
    [.He, .Kaf, .Samekh, .PeFinal]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 65 ∧ verseTotal .Hebrew v1_393 = 5593 := ⟨rfl, rfl⟩

/-- Jeremiah 32:10 (Pym 38, 2183). -/
def v1_394 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Tav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Vav, .Alef, .Het, .Tav, .MemFinal],
    [.Vav, .Alef, .Ayin, .Dalet],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Qof, .Lamed],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Mem, .Alef, .Zayin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 38 ∧ verseTotal .Hebrew v1_394 = 2183 := ⟨rfl, rfl⟩

/-- Jeremiah 32:11 (Pym 40, 2692). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.He, .Mem, .Qof, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Het, .Tav, .Vav, .MemFinal],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Vav, .He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Lamed, .Vav, .Yod]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 40 ∧ verseTotal .Hebrew v1_395 = 2692 := ⟨rfl, rfl⟩

/-- Jeremiah 32:12 (Pym 102, 5021). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Mem, .Qof, .Nun, .He],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Het, .Samekh, .Yod, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Het, .Nun, .Mem, .Alef, .Lamed],
    [.Dalet, .Dalet, .Yod],
    [.Vav, .Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .Yod, .MemFinal],
    [.He, .Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Bet, .Samekh, .Pe, .Resh],
    [.He, .Mem, .Qof, .Nun, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 102 ∧ verseTotal .Hebrew v1_396 = 5021 := ⟨rfl, rfl⟩

/-- Jeremiah 32:13 (Pym 22, 1223). -/
def v1_397 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 22 ∧ verseTotal .Hebrew v1_397 = 1223 := ⟨rfl, rfl⟩

/-- Jeremiah 32:14 (Pym 103, 7139). -/
def v1_398 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Qof, .Vav, .Het],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.He, .Mem, .Qof, .Nun, .He],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Tav, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.He, .Gimel, .Lamed, .Vav, .Yod],
    [.He, .Zayin, .He],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Het, .Resh, .Shin],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 103 ∧ verseTotal .Hebrew v1_398 = 7139 := ⟨rfl, rfl⟩

/-- Jeremiah 32:15 (Pym 55, 3844). -/
def v1_399 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Qof, .Nun, .Vav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Dalet, .Vav, .Tav],
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 55 ∧ verseTotal .Hebrew v1_399 = 3844 := ⟨rfl, rfl⟩
