/-!
# The Tapestry — Tanakh 13-Jer, part 4 of 4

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


/-- Jeremiah 49:20 (Pym 87, 5709). -/
def v3_0 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Ayin, .Tsadi, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .TsadiFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Mem, .Het, .Shin, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Tav, .Yod, .Mem, .NunFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Het, .Bet, .Vav, .MemFinal],
    [.Tsadi, .Ayin, .Yod, .Resh, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Vav, .He, .MemFinal]
  ]
theorem v3_0_pair : verseCount .Hebrew v3_0 = 87 ∧ verseTotal .Hebrew v3_0 = 5709 := ⟨rfl, rfl⟩

/-- Jeremiah 49:21 (Pym 34, 2311). -/
def v3_1 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.Nun, .Pe, .Lamed, .MemFinal],
    [.Resh, .Ayin, .Shin, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Ayin, .Qof, .He],
    [.Bet, .Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed, .He]
  ]
theorem v3_1_pair : verseCount .Hebrew v3_1 = 34 ∧ verseTotal .Hebrew v3_1 = 2311 := ⟨rfl, rfl⟩

/-- Jeremiah 49:22 (Pym 65, 3028). -/
def v3_2 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Dalet, .Alef, .He],
    [.Vav, .Yod, .Pe, .Resh, .Shin],
    [.Kaf, .Nun, .Pe, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Tsadi, .Resh, .He],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Bet],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Shin, .He],
    [.Mem, .Tsadi, .Resh, .He]
  ]
theorem v3_2_pair : verseCount .Hebrew v3_2 = 65 ∧ verseTotal .Hebrew v3_2 = 3028 := ⟨rfl, rfl⟩

/-- Jeremiah 49:23 (Pym 51, 3337). -/
def v3_3 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Mem, .Shin, .Qof],
    [.Bet, .Vav, .Shin, .He],
    [.Het, .Mem, .Tav],
    [.Vav, .Alef, .Resh, .Pe, .Dalet],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .He],
    [.Resh, .Ayin, .He],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Mem, .Gimel, .Vav],
    [.Bet, .Yod, .MemFinal],
    [.Dalet, .Alef, .Gimel, .He],
    [.He, .Shin, .Qof, .Tet],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed]
  ]
theorem v3_3_pair : verseCount .Hebrew v3_3 = 51 ∧ verseTotal .Hebrew v3_3 = 3337 := ⟨rfl, rfl⟩

/-- Jeremiah 49:24 (Pym 47, 3061). -/
def v3_4 : VerseOf .Hebrew := [
    [.Resh, .Pe, .Tav, .He],
    [.Dalet, .Mem, .Shin, .Qof],
    [.He, .Pe, .Nun, .Tav, .He],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Vav, .Resh, .Tet, .Tet],
    [.He, .Het, .Zayin, .Yod, .Qof, .He],
    [.Tsadi, .Resh, .He],
    [.Vav, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Het, .Zayin, .Tav, .He],
    [.Kaf, .Yod, .Vav, .Lamed, .Dalet, .He]
  ]
theorem v3_4_pair : verseCount .Hebrew v3_4 = 47 ∧ verseTotal .Hebrew v3_4 = 3061 := ⟨rfl, rfl⟩

/-- Jeremiah 49:25 (Pym 25, 2232). -/
def v3_5 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .He],
    [.Ayin, .Yod, .Resh],
    [.Tav, .He, .Lamed, .He],
    [.Qof, .Resh, .Yod, .Tav],
    [.Mem, .Shin, .Vav, .Shin, .Yod]
  ]
theorem v3_5_pair : verseCount .Hebrew v3_5 = 25 ∧ verseTotal .Hebrew v3_5 = 2232 := ⟨rfl, rfl⟩

/-- Jeremiah 49:26 (Pym 57, 2380). -/
def v3_6 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Het, .Vav, .Resh, .Yod, .He],
    [.Bet, .Resh, .Het, .Bet, .Tav, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .Dalet, .Mem, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v3_6_pair : verseCount .Hebrew v3_6 = 57 ∧ verseTotal .Hebrew v3_6 = 2380 := ⟨rfl, rfl⟩

/-- Jeremiah 49:27 (Pym 32, 2536). -/
def v3_7 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Het, .Vav, .Mem, .Tav],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet]
  ]
theorem v3_7_pair : verseCount .Hebrew v3_7 = 32 ∧ verseTotal .Hebrew v3_7 = 2536 := ⟨rfl, rfl⟩

/-- Jeremiah 49:28 (Pym 72, 4256). -/
def v3_8 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Dalet, .Resh],
    [.Vav, .Lamed, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Vav, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Mem, .Vav],
    [.Ayin, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Qof, .Dalet, .Resh],
    [.Vav, .Shin, .Dalet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal]
  ]
theorem v3_8_pair : verseCount .Hebrew v3_8 = 72 ∧ verseTotal .Hebrew v3_8 = 4256 := ⟨rfl, rfl⟩

/-- Jeremiah 49:29 (Pym 65, 2671). -/
def v3_9 : VerseOf .Hebrew := [
    [.Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Tsadi, .Alef, .Nun, .MemFinal],
    [.Yod, .Qof, .Het, .Vav],
    [.Yod, .Resh, .Yod, .Ayin, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Gimel, .Mem, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Gimel, .Vav, .Resh],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v3_9_pair : verseCount .Hebrew v3_9 = 65 ∧ verseTotal .Hebrew v3_9 = 2671 := ⟨rfl, rfl⟩

/-- Jeremiah 49:30 (Pym 76, 3985). -/
def v3_10 : VerseOf .Hebrew := [
    [.Nun, .Samekh, .Vav],
    [.Nun, .Dalet, .Vav],
    [.Mem, .Alef, .Dalet],
    [.He, .Ayin, .Mem, .Yod, .Qof, .Vav],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Het, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Het, .Shin, .Bet, .He]
  ]
theorem v3_10_pair : verseCount .Hebrew v3_10 = 76 ∧ verseTotal .Hebrew v3_10 = 3985 := ⟨rfl, rfl⟩

/-- Jeremiah 49:31 (Pym 55, 2342). -/
def v3_11 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .Vav],
    [.Ayin, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Shin, .Lamed, .Yod, .Vav],
    [.Yod, .Vav, .Shin, .Bet],
    [.Lamed, .Bet, .Tet, .Het],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Resh, .Yod, .Het],
    [.Lamed, .Vav],
    [.Bet, .Dalet, .Dalet],
    [.Yod, .Shin, .Kaf, .Nun, .Vav]
  ]
theorem v3_11_pair : verseCount .Hebrew v3_11 = 55 ∧ verseTotal .Hebrew v3_11 = 2342 := ⟨rfl, rfl⟩

/-- Jeremiah 49:32 (Pym 74, 3246). -/
def v3_12 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Gimel, .Mem, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Zayin],
    [.Vav, .He, .Mem, .Vav, .NunFinal],
    [.Mem, .Qof, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Vav, .Zayin, .Resh, .Tav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Resh, .Vav, .Het],
    [.Qof, .Tsadi, .Vav, .Tsadi, .Yod],
    [.Pe, .Alef, .He],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Ayin, .Bet, .Resh, .Yod, .Vav],
    [.Alef, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Yod, .Dalet, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_12_pair : verseCount .Hebrew v3_12 = 74 ∧ verseTotal .Hebrew v3_12 = 3246 := ⟨rfl, rfl⟩

/-- Jeremiah 49:33 (Pym 52, 3385). -/
def v3_13 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Lamed, .Mem, .Ayin, .Vav, .NunFinal],
    [.Tav, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Bet, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v3_13_pair : verseCount .Hebrew v3_13 = 52 ∧ verseTotal .Hebrew v3_13 = 3385 := ⟨rfl, rfl⟩

/-- Jeremiah 49:34 (Pym 60, 3313). -/
def v3_14 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v3_14_pair : verseCount .Hebrew v3_14 = 60 ∧ verseTotal .Hebrew v3_14 = 3313 := ⟨rfl, rfl⟩

/-- Jeremiah 49:35 (Pym 41, 4321). -/
def v3_15 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Qof, .Shin, .Tav],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .MemFinal]
  ]
theorem v3_15_pair : verseCount .Hebrew v3_15 = 41 ∧ verseTotal .Hebrew v3_15 = 4321 := ⟨rfl, rfl⟩

/-- Jeremiah 49:36 (Pym 83, 5405). -/
def v3_16 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Vav, .Het, .Vav, .Tav],
    [.Mem, .Alef, .Resh, .Bet, .Ayin],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Tav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Resh, .Het, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.He, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Shin, .MemFinal],
    [.Nun, .Dalet, .Het, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v3_16_pair : verseCount .Hebrew v3_16 = 83 ∧ verseTotal .Hebrew v3_16 = 5405 := ⟨rfl, rfl⟩

/-- Jeremiah 49:37 (Pym 95, 7064). -/
def v3_17 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v3_17_pair : verseCount .Hebrew v3_17 = 95 ∧ verseTotal .Hebrew v3_17 = 7064 := ⟨rfl, rfl⟩

/-- Jeremiah 49:38 (Pym 39, 2570). -/
def v3_18 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Kaf, .Samekh, .Alef, .Yod],
    [.Bet, .Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Mem, .Shin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Resh, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_18_pair : verseCount .Hebrew v3_18 = 39 ∧ verseTotal .Hebrew v3_18 = 2570 := ⟨rfl, rfl⟩

/-- Jeremiah 49:39 (Pym 36, 2441). -/
def v3_19 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Vav, .Bet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Yod, .Tav],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_19_pair : verseCount .Hebrew v3_19 = 36 ∧ verseTotal .Hebrew v3_19 = 2441 := ⟨rfl, rfl⟩

/-- Jeremiah 50:1 (Pym 43, 2060). -/
def v3_20 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef]
  ]
theorem v3_20_pair : verseCount .Hebrew v3_20 = 43 ∧ verseTotal .Hebrew v3_20 = 2060 := ⟨rfl, rfl⟩

/-- Jeremiah 50:2 (Pym 79, 4258). -/
def v3_21 : VerseOf .Hebrew := [
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Vav, .Shin, .Alef, .Vav],
    [.Nun, .Samekh],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Kaf, .Het, .Dalet, .Vav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.Bet, .Bet, .Lamed],
    [.He, .Bet, .Yod, .Shin],
    [.Bet, .Lamed],
    [.Het, .Tav],
    [.Mem, .Resh, .Dalet, .KafFinal],
    [.He, .Bet, .Yod, .Shin, .Vav],
    [.Ayin, .Tsadi, .Bet, .Yod, .He],
    [.Het, .Tav, .Vav],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He]
  ]
theorem v3_21_pair : verseCount .Hebrew v3_21 = 79 ∧ verseTotal .Hebrew v3_21 = 4258 := ⟨rfl, rfl⟩

/-- Jeremiah 50:3 (Pym 65, 3069). -/
def v3_22 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Gimel, .Vav, .Yod],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .He],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Nun, .Dalet, .Vav],
    [.He, .Lamed, .Kaf, .Vav]
  ]
theorem v3_22_pair : verseCount .Hebrew v3_22 = 65 ∧ verseTotal .Hebrew v3_22 = 3069 := ⟨rfl, rfl⟩

/-- Jeremiah 50:4 (Pym 82, 2674). -/
def v3_23 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Het, .Dalet, .Vav],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Bet, .Kaf, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Yod, .Bet, .Qof, .Shin, .Vav]
  ]
theorem v3_23_pair : verseCount .Hebrew v3_23 = 82 ∧ verseTotal .Hebrew v3_23 = 2674 := ⟨rfl, rfl⟩

/-- Jeremiah 50:5 (Pym 48, 2653). -/
def v3_24 : VerseOf .Hebrew := [
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Nun, .He],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Vav, .Nun, .Lamed, .Vav, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Het]
  ]
theorem v3_24_pair : verseCount .Hebrew v3_24 = 48 ∧ verseTotal .Hebrew v3_24 = 2653 := ⟨rfl, rfl⟩

/-- Jeremiah 50:6 (Pym 55, 3238). -/
def v3_25 : VerseOf .Hebrew := [
    [.Tsadi, .Alef, .NunFinal],
    [.Alef, .Bet, .Dalet, .Vav, .Tav],
    [.He, .Yod, .He],
    [.Ayin, .Mem, .Yod],
    [.Resh, .Ayin, .Yod, .He, .MemFinal],
    [.He, .Tav, .Ayin, .Vav, .MemFinal],
    [.He, .Resh, .Yod, .MemFinal],
    [.Shin, .Vav, .Bet, .Bet, .Yod, .MemFinal],
    [.Mem, .He, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Ayin, .He],
    [.He, .Lamed, .Kaf, .Vav],
    [.Shin, .Kaf, .Het, .Vav],
    [.Resh, .Bet, .Tsadi, .MemFinal]
  ]
theorem v3_25_pair : verseCount .Hebrew v3_25 = 55 ∧ verseTotal .Hebrew v3_25 = 3238 := ⟨rfl, rfl⟩

/-- Jeremiah 50:7 (Pym 67, 3650). -/
def v3_26 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Vav, .Tsadi, .Alef, .Yod, .He, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Vav, .MemFinal],
    [.Vav, .Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Alef, .Shin, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Nun, .Vav, .He],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Mem, .Qof, .Vav, .He],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_26_pair : verseCount .Hebrew v3_26 = 67 ∧ verseTotal .Hebrew v3_26 = 3650 := ⟨rfl, rfl⟩

/-- Jeremiah 50:8 (Pym 42, 2266). -/
def v3_27 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Mem, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .He, .Yod, .Vav],
    [.Kaf, .Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Tsadi, .Alef, .NunFinal]
  ]
theorem v3_27_pair : verseCount .Hebrew v3_27 = 42 ∧ verseTotal .Hebrew v3_27 = 2266 := ⟨rfl, rfl⟩

/-- Jeremiah 50:9 (Pym 81, 4229). -/
def v3_28 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Qof, .He, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Ayin, .Resh, .Kaf, .Vav],
    [.Lamed, .He],
    [.Mem, .Shin, .MemFinal],
    [.Tav, .Lamed, .Kaf, .Dalet],
    [.Het, .Tsadi, .Yod, .Vav],
    [.Kaf, .Gimel, .Bet, .Vav, .Resh],
    [.Mem, .Shin, .Kaf, .Yod, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v3_28_pair : verseCount .Hebrew v3_28 = 81 ∧ verseTotal .Hebrew v3_28 = 4229 := ⟨rfl, rfl⟩

/-- Jeremiah 50:10 (Pym 33, 2120). -/
def v3_29 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Kaf, .Lamed],
    [.Shin, .Lamed, .Lamed, .Yod, .He],
    [.Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_29_pair : verseCount .Hebrew v3_29 = 33 ∧ verseTotal .Hebrew v3_29 = 2120 := ⟨rfl, rfl⟩

/-- Jeremiah 50:11 (Pym 49, 4280). -/
def v3_30 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Het, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Lamed, .Zayin, .Yod],
    [.Shin, .Samekh, .Yod],
    [.Nun, .Het, .Lamed, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Pe, .Vav, .Shin, .Yod],
    [.Kaf, .Ayin, .Gimel, .Lamed, .He],
    [.Dalet, .Shin, .He],
    [.Vav, .Tav, .Tsadi, .He, .Lamed, .Yod],
    [.Kaf, .Alef, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v3_30_pair : verseCount .Hebrew v3_30 = 49 ∧ verseTotal .Hebrew v3_30 = 4280 := ⟨rfl, rfl⟩

/-- Jeremiah 50:12 (Pym 46, 2634). -/
def v3_31 : VerseOf .Hebrew := [
    [.Bet, .Vav, .Shin, .He],
    [.Alef, .Mem, .Kaf, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Het, .Pe, .Resh, .He],
    [.Yod, .Vav, .Lamed, .Dalet, .Tav, .Kaf, .MemFinal],
    [.He, .Nun, .He],
    [.Alef, .Het, .Resh, .Yod, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .Yod, .He],
    [.Vav, .Ayin, .Resh, .Bet, .He]
  ]
theorem v3_31_pair : verseCount .Hebrew v3_31 = 46 ∧ verseTotal .Hebrew v3_31 = 2634 := ⟨rfl, rfl⟩

/-- Jeremiah 50:13 (Pym 53, 3988). -/
def v3_32 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Tsadi, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Shin, .Mem, .Mem, .He],
    [.Kaf, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Yod, .Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .Qof],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .Vav, .Tav, .Yod, .He]
  ]
theorem v3_32_pair : verseCount .Hebrew v3_32 = 53 ∧ verseTotal .Hebrew v3_32 = 3988 := ⟨rfl, rfl⟩

/-- Jeremiah 50:14 (Pym 51, 2407). -/
def v3_33 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Qof, .Shin, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Lamed],
    [.Tav, .Het, .Mem, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Het, .TsadiFinal],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Het, .Tet, .Alef, .He]
  ]
theorem v3_33_pair : verseCount .Hebrew v3_33 = 51 ∧ verseTotal .Hebrew v3_33 = 2407 := ⟨rfl, rfl⟩

/-- Jeremiah 50:15 (Pym 76, 5275). -/
def v3_34 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Nun, .Tav, .Nun, .He],
    [.Yod, .Dalet, .He],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Alef, .Shin, .Vav, .Yod, .Tav, .Yod, .He],
    [.Nun, .He, .Resh, .Samekh, .Vav],
    [.Het, .Vav, .Mem, .Vav, .Tav, .Yod, .He],
    [.Kaf, .Yod],
    [.Nun, .Qof, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Alef],
    [.He, .Nun, .Qof, .Mem, .Vav],
    [.Bet, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He]
  ]
theorem v3_34_pair : verseCount .Hebrew v3_34 = 76 ∧ verseTotal .Hebrew v3_34 = 5275 := ⟨rfl, rfl⟩

/-- Jeremiah 50:16 (Pym 63, 4554). -/
def v3_35 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Tav, .Vav],
    [.Zayin, .Vav, .Resh, .Ayin],
    [.Mem, .Bet, .Bet, .Lamed],
    [.Vav, .Tav, .Pe, .Shin],
    [.Mem, .Gimel, .Lamed],
    [.Bet, .Ayin, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.He, .Yod, .Vav, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Pe, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav],
    [.Yod, .Nun, .Samekh, .Vav]
  ]
theorem v3_35_pair : verseCount .Hebrew v3_35 = 63 ∧ verseTotal .Hebrew v3_35 = 4554 := ⟨rfl, rfl⟩

/-- Jeremiah 50:17 (Pym 67, 4201). -/
def v3_36 : VerseOf .Hebrew := [
    [.Shin, .He],
    [.Pe, .Zayin, .Vav, .Resh, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.He, .Dalet, .Yod, .Het, .Vav],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Zayin, .He],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v3_36_pair : verseCount .Hebrew v3_36 = 67 ∧ verseTotal .Hebrew v3_36 = 4201 := ⟨rfl, rfl⟩

/-- Jeremiah 50:18 (Pym 66, 4009). -/
def v3_37 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v3_37_pair : verseCount .Hebrew v3_37 = 66 ∧ verseTotal .Hebrew v3_37 = 4009 := ⟨rfl, rfl⟩

/-- Jeremiah 50:19 (Pym 56, 4569). -/
def v3_38 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Nun, .Vav, .He, .Vav],
    [.Vav, .Resh, .Ayin, .He],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .He, .Bet, .Shin, .NunFinal],
    [.Vav, .Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Tav, .Shin, .Bet, .Ayin],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v3_38_pair : verseCount .Hebrew v3_38 = 56 ∧ verseTotal .Hebrew v3_38 = 4569 := ⟨rfl, rfl⟩

/-- Jeremiah 50:20 (Pym 80, 5031). -/
def v3_39 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Tet, .Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef, .Yod, .Nun, .He],
    [.Kaf, .Yod],
    [.Alef, .Samekh, .Lamed, .Het],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Alef, .Shin, .Alef, .Yod, .Resh]
  ]
theorem v3_39_pair : verseCount .Hebrew v3_39 = 80 ∧ verseTotal .Hebrew v3_39 = 5031 := ⟨rfl, rfl⟩

/-- Jeremiah 50:21 (Pym 67, 4199). -/
def v3_40 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Pe, .Qof, .Vav, .Dalet],
    [.Het, .Resh, .Bet],
    [.Vav, .He, .Het, .Resh, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .KafFinal]
  ]
theorem v3_40_pair : verseCount .Hebrew v3_40 = 67 ∧ verseTotal .Hebrew v3_40 = 4199 := ⟨rfl, rfl⟩

/-- Jeremiah 50:22 (Pym 20, 1103). -/
def v3_41 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v3_41_pair : verseCount .Hebrew v3_41 = 20 ∧ verseTotal .Hebrew v3_41 = 1103 := ⟨rfl, rfl⟩

/-- Jeremiah 50:23 (Pym 41, 2342). -/
def v3_42 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Nun, .Gimel, .Dalet, .Ayin],
    [.Vav, .Yod, .Shin, .Bet, .Resh],
    [.Pe, .Tet, .Yod, .Shin],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .KafFinal],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v3_42_pair : verseCount .Hebrew v3_42 = 41 ∧ verseTotal .Hebrew v3_42 = 2342 := ⟨rfl, rfl⟩

/-- Jeremiah 50:24 (Pym 53, 5315). -/
def v3_43 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Shin, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Lamed, .Kaf, .Dalet, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Nun, .Mem, .Tsadi, .Alef, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Tav, .Pe, .Shin, .Tav],
    [.Kaf, .Yod],
    [.Bet, .Yod, .He, .Vav, .He],
    [.He, .Tav, .Gimel, .Resh, .Yod, .Tav]
  ]
theorem v3_43_pair : verseCount .Hebrew v3_43 = 53 ∧ verseTotal .Hebrew v3_43 = 5315 := ⟨rfl, rfl⟩

/-- Jeremiah 50:25 (Pym 61, 3344). -/
def v3_44 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav],
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.Zayin, .Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v3_44_pair : verseCount .Hebrew v3_44 = 61 ∧ verseTotal .Hebrew v3_44 = 3344 := ⟨rfl, rfl⟩

/-- Jeremiah 50:26 (Pym 50, 3085). -/
def v3_45 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Vav],
    [.Lamed, .He],
    [.Mem, .Qof, .TsadiFinal],
    [.Pe, .Tav, .Het, .Vav],
    [.Mem, .Alef, .Bet, .Samekh, .Yod, .He],
    [.Samekh, .Lamed, .Vav, .He],
    [.Kaf, .Mem, .Vav],
    [.Ayin, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Resh, .Yod, .Mem, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Lamed, .He],
    [.Shin, .Alef, .Resh, .Yod, .Tav]
  ]
theorem v3_45_pair : verseCount .Hebrew v3_45 = 50 ∧ verseTotal .Hebrew v3_45 = 3085 := ⟨rfl, rfl⟩

/-- Jeremiah 50:27 (Pym 41, 2229). -/
def v3_46 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.Pe, .Resh, .Yod, .He],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Lamed, .Tet, .Bet, .Het],
    [.He, .Vav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Ayin, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal]
  ]
theorem v3_46_pair : verseCount .Hebrew v3_46 = 41 ∧ verseTotal .Hebrew v3_46 = 2229 := ⟨rfl, rfl⟩

/-- Jeremiah 50:28 (Pym 55, 2826). -/
def v3_47 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Nun, .Samekh, .Yod, .MemFinal],
    [.Vav, .Pe, .Lamed, .Tet, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Nun, .Qof, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Nun, .Qof, .Mem, .Tav],
    [.He, .Yod, .Kaf, .Lamed, .Vav]
  ]
theorem v3_47_pair : verseCount .Hebrew v3_47 = 55 ∧ verseTotal .Hebrew v3_47 = 2826 := ⟨rfl, rfl⟩

/-- Jeremiah 50:29 (Pym 92, 5723). -/
def v3_48 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Qof, .Shin, .Tav],
    [.Het, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Lamed],
    [.Yod, .He, .Yod],
    [.Pe, .Lamed, .Tet, .He],
    [.Shin, .Lamed, .Mem, .Vav],
    [.Lamed, .He],
    [.Kaf, .Pe, .Ayin, .Lamed, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He],
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Dalet, .He],
    [.Alef, .Lamed],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_48_pair : verseCount .Hebrew v3_48 = 92 ∧ verseTotal .Hebrew v3_48 = 5723 := ⟨rfl, rfl⟩

/-- Jeremiah 50:30 (Pym 52, 2276). -/
def v3_49 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Het, .Vav, .Resh, .Yod, .He],
    [.Bet, .Resh, .Het, .Bet, .Tav, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .He],
    [.Yod, .Dalet, .Mem, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_49_pair : verseCount .Hebrew v3_49 = 52 ∧ verseTotal .Hebrew v3_49 = 2276 := ⟨rfl, rfl⟩

/-- Jeremiah 50:31 (Pym 44, 2117). -/
def v3_50 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Zayin, .Dalet, .Vav, .NunFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Yod, .Vav, .Mem, .KafFinal],
    [.Ayin, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .Yod, .KafFinal]
  ]
theorem v3_50_pair : verseCount .Hebrew v3_50 = 44 ∧ verseTotal .Hebrew v3_50 = 2117 := ⟨rfl, rfl⟩

/-- Jeremiah 50:32 (Pym 48, 2584). -/
def v3_51 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Shin, .Lamed],
    [.Zayin, .Dalet, .Vav, .NunFinal],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Mem, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Tsadi, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Ayin, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v3_51_pair : verseCount .Hebrew v3_51 = 48 ∧ verseTotal .Hebrew v3_51 = 2584 := ⟨rfl, rfl⟩

/-- Jeremiah 50:33 (Pym 65, 3112). -/
def v3_52 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Vav, .Qof, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Bet, .Yod, .He, .MemFinal],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Bet, .MemFinal],
    [.Mem, .Alef, .Nun, .Vav],
    [.Shin, .Lamed, .Het, .MemFinal]
  ]
theorem v3_52_pair : verseCount .Hebrew v3_52 = 65 ∧ verseTotal .Hebrew v3_52 = 3112 := ⟨rfl, rfl⟩

/-- Jeremiah 50:34 (Pym 61, 3939). -/
def v3_53 : VerseOf .Hebrew := [
    [.Gimel, .Alef, .Lamed, .MemFinal],
    [.Het, .Zayin, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav],
    [.Resh, .Yod, .Bet],
    [.Yod, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.Resh, .Yod, .Bet, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Resh, .Gimel, .Yod, .Ayin],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Resh, .Gimel, .Yod, .Zayin],
    [.Lamed, .Yod, .Shin, .Bet, .Yod],
    [.Bet, .Bet, .Lamed]
  ]
theorem v3_53_pair : verseCount .Hebrew v3_53 = 61 ∧ verseTotal .Hebrew v3_53 = 3939 := ⟨rfl, rfl⟩

/-- Jeremiah 50:35 (Pym 42, 1866). -/
def v3_54 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Resh, .Yod, .He],
    [.Vav, .Alef, .Lamed],
    [.Het, .Kaf, .Mem, .Yod, .He]
  ]
theorem v3_54_pair : verseCount .Hebrew v3_54 = 42 ∧ verseTotal .Hebrew v3_54 = 1866 := ⟨rfl, rfl⟩

/-- Jeremiah 50:36 (Pym 30, 1282). -/
def v3_55 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Nun, .Alef, .Lamed, .Vav],
    [.Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .He],
    [.Vav, .Het, .Tav, .Vav]
  ]
theorem v3_55_pair : verseCount .Hebrew v3_55 = 30 ∧ verseTotal .Hebrew v3_55 = 1282 := ⟨rfl, rfl⟩

/-- Jeremiah 50:37 (Pym 60, 3384). -/
def v3_56 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Samekh, .Vav, .Samekh, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Vav, .Tsadi, .Resh, .Tav, .Yod, .He],
    [.Vav, .Bet, .Zayin, .Zayin, .Vav]
  ]
theorem v3_56_pair : verseCount .Hebrew v3_56 = 60 ∧ verseTotal .Hebrew v3_56 = 3384 := ⟨rfl, rfl⟩

/-- Jeremiah 50:38 (Pym 41, 1817). -/
def v3_57 : VerseOf .Hebrew := [
    [.Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Mem, .Yod, .Mem, .Yod, .He],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Samekh, .Lamed, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Bet, .Alef, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Tav, .He, .Lamed, .Lamed, .Vav]
  ]
theorem v3_57_pair : verseCount .Hebrew v3_57 = 41 ∧ verseTotal .Hebrew v3_57 = 1817 := ⟨rfl, rfl⟩

/-- Jeremiah 50:39 (Pym 62, 4264). -/
def v3_58 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Tsadi, .Yod, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Ayin, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh]
  ]
theorem v3_58_pair : verseCount .Hebrew v3_58 = 62 ∧ verseTotal .Hebrew v3_58 = 4264 := ⟨rfl, rfl⟩

/-- Jeremiah 50:40 (Pym 62, 4141). -/
def v3_59 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Kaf, .Nun, .Yod, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Bet, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v3_59_pair : verseCount .Hebrew v3_59 = 62 ∧ verseTotal .Hebrew v3_59 = 4141 := ⟨rfl, rfl⟩

/-- Jeremiah 50:41 (Pym 43, 2162). -/
def v3_60 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Alef],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Yod, .Ayin, .Resh, .Vav],
    [.Mem, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v3_60_pair : verseCount .Hebrew v3_60 = 43 ∧ verseTotal .Hebrew v3_60 = 2162 := ⟨rfl, rfl⟩

/-- Jeremiah 50:42 (Pym 77, 3792). -/
def v3_61 : VerseOf .Hebrew := [
    [.Qof, .Shin, .Tav],
    [.Vav, .Kaf, .Yod, .Dalet, .NunFinal],
    [.Yod, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Alef, .Kaf, .Zayin, .Resh, .Yod],
    [.He, .Mem, .He],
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
    [.Bet, .Bet, .Lamed]
  ]
theorem v3_61_pair : verseCount .Hebrew v3_61 = 77 ∧ verseTotal .Hebrew v3_61 = 3792 := ⟨rfl, rfl⟩

/-- Jeremiah 50:43 (Pym 43, 2666). -/
def v3_62 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin, .MemFinal],
    [.Vav, .Resh, .Pe, .Vav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Tsadi, .Resh, .He],
    [.He, .Het, .Zayin, .Yod, .Qof, .Tav, .He, .Vav],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Yod, .Vav, .Lamed, .Dalet, .He]
  ]
theorem v3_62_pair : verseCount .Hebrew v3_62 = 43 ∧ verseTotal .Hebrew v3_62 = 2666 := ⟨rfl, rfl⟩

/-- Jeremiah 50:44 (Pym 100, 4187). -/
def v3_63 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Yod, .Ayin, .Lamed, .He],
    [.Mem, .Gimel, .Alef, .Vav, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Lamed],
    [.Nun, .Vav, .He],
    [.Alef, .Yod, .Tav, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Gimel, .Ayin, .He],
    [.Alef, .Resh, .Vav, .Tsadi, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Mem, .Yod],
    [.Bet, .Het, .Vav, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Vav, .Mem, .Yod],
    [.Yod, .Vav, .Ayin, .Dalet, .Nun, .Yod],
    [.Vav, .Mem, .Yod],
    [.Zayin, .He],
    [.Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v3_63_pair : verseCount .Hebrew v3_63 = 100 ∧ verseTotal .Hebrew v3_63 = 4187 := ⟨rfl, rfl⟩

/-- Jeremiah 50:45 (Pym 85, 5495). -/
def v3_64 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Ayin, .Tsadi, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .TsadiFinal],
    [.Alef, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Mem, .Het, .Shin, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Het, .Bet, .Vav, .MemFinal],
    [.Tsadi, .Ayin, .Yod, .Resh, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Vav, .He]
  ]
theorem v3_64_pair : verseCount .Hebrew v3_64 = 85 ∧ verseTotal .Hebrew v3_64 = 5495 := ⟨rfl, rfl⟩

/-- Jeremiah 50:46 (Pym 35, 2675). -/
def v3_65 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.Nun, .Tav, .Pe, .Shin, .He],
    [.Bet, .Bet, .Lamed],
    [.Nun, .Resh, .Ayin, .Shin, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Zayin, .Ayin, .Qof, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Shin, .Mem, .Ayin]
  ]
theorem v3_65_pair : verseCount .Hebrew v3_65 = 35 ∧ verseTotal .Hebrew v3_65 = 2675 := ⟨rfl, rfl⟩

/-- Jeremiah 51:1 (Pym 42, 2374). -/
def v3_66 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Lamed, .Bet],
    [.Qof, .Mem, .Yod],
    [.Resh, .Vav, .Het],
    [.Mem, .Shin, .Het, .Yod, .Tav]
  ]
theorem v3_66_pair : verseCount .Hebrew v3_66 = 42 ∧ verseTotal .Hebrew v3_66 = 2374 := ⟨rfl, rfl⟩

/-- Jeremiah 51:2 (Pym 52, 2833). -/
def v3_67 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Lamed, .Bet, .Bet, .Lamed],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Vav, .He],
    [.Vav, .Yod, .Bet, .Qof, .Qof, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v3_67_pair : verseCount .Hebrew v3_67 = 52 ∧ verseTotal .Hebrew v3_67 = 2833 := ⟨rfl, rfl⟩

/-- Jeremiah 51:3 (Pym 58, 3603). -/
def v3_68 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Resh, .KafFinal],
    [.Yod, .Dalet, .Resh, .KafFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Qof, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Tav, .Ayin, .Lamed],
    [.Bet, .Samekh, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Mem, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Het, .Resh, .Yod, .He],
    [.He, .Het, .Resh, .Yod, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .He]
  ]
theorem v3_68_pair : verseCount .Hebrew v3_68 = 58 ∧ verseTotal .Hebrew v3_68 = 3603 := ⟨rfl, rfl⟩

/-- Jeremiah 51:4 (Pym 34, 1884). -/
def v3_69 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Dalet, .Qof, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav, .Yod, .He]
  ]
theorem v3_69_pair : verseCount .Hebrew v3_69 = 34 ∧ verseTotal .Hebrew v3_69 = 1884 := ⟨rfl, rfl⟩

/-- Jeremiah 51:5 (Pym 58, 3185). -/
def v3_70 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .Mem, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Alef, .Lamed, .He, .Yod, .Vav],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Mem, .Lamed, .Alef, .He],
    [.Alef, .Shin, .MemFinal],
    [.Mem, .Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_70_pair : verseCount .Hebrew v3_70 = 58 ∧ verseTotal .Hebrew v3_70 = 3185 := ⟨rfl, rfl⟩

/-- Jeremiah 51:6 (Pym 62, 3371). -/
def v3_71 : VerseOf .Hebrew := [
    [.Nun, .Samekh, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Mem, .Lamed, .Tet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Nun, .Pe, .Shin, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Dalet, .Mem, .Vav],
    [.Bet, .Ayin, .Vav, .Nun, .He],
    [.Kaf, .Yod],
    [.Ayin, .Tav],
    [.Nun, .Qof, .Mem, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.He, .Vav, .Alef],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He]
  ]
theorem v3_71_pair : verseCount .Hebrew v3_71 = 62 ∧ verseTotal .Hebrew v3_71 = 3371 := ⟨rfl, rfl⟩

/-- Jeremiah 51:7 (Pym 53, 3072). -/
def v3_72 : VerseOf .Hebrew := [
    [.Kaf, .Vav, .Samekh],
    [.Zayin, .He, .Bet],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Kaf, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Yod, .Yod, .Nun, .He],
    [.Shin, .Tav, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Tav, .He, .Lamed, .Lamed, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v3_72_pair : verseCount .Hebrew v3_72 = 53 ∧ verseTotal .Hebrew v3_72 = 3072 := ⟨rfl, rfl⟩

/-- Jeremiah 51:8 (Pym 47, 3080). -/
def v3_73 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Nun, .Pe, .Lamed, .He],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Tav, .Shin, .Bet, .Resh],
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Qof, .Het, .Vav],
    [.Tsadi, .Resh, .Yod],
    [.Lamed, .Mem, .Kaf, .Alef, .Vav, .Bet, .He],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Tav, .Resh, .Pe, .Alef]
  ]
theorem v3_73_pair : verseCount .Hebrew v3_73 = 47 ∧ verseTotal .Hebrew v3_73 = 3080 := ⟨rfl, rfl⟩

/-- Jeremiah 51:9 (Pym 63, 4280). -/
def v3_74 : VerseOf .Hebrew := [
    [.Resh, .Pe, .Alef, .Nun, .Vav],
    [.Alef, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Resh, .Pe, .Tav, .He],
    [.Ayin, .Zayin, .Bet, .Vav, .He],
    [.Vav, .Nun, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Ayin],
    [.Alef, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet, .He],
    [.Vav, .Nun, .Shin, .Alef],
    [.Ayin, .Dalet],
    [.Shin, .Het, .Qof, .Yod, .MemFinal]
  ]
theorem v3_74_pair : verseCount .Hebrew v3_74 = 63 ∧ verseTotal .Hebrew v3_74 = 4280 := ⟨rfl, rfl⟩

/-- Jeremiah 51:10 (Pym 48, 2711). -/
def v3_75 : VerseOf .Hebrew := [
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .Alef, .Vav],
    [.Vav, .Nun, .Samekh, .Pe, .Resh, .He],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v3_75_pair : verseCount .Hebrew v3_75 = 48 ∧ verseTotal .Hebrew v3_75 = 2711 := ⟨rfl, rfl⟩

/-- Jeremiah 51:11 (Pym 80, 4655). -/
def v3_76 : VerseOf .Hebrew := [
    [.He, .Bet, .Resh, .Vav],
    [.He, .Het, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .Vav],
    [.He, .Shin, .Lamed, .Tet, .Yod, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Mem, .Zayin, .Mem, .Tav, .Vav],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav, .He],
    [.Kaf, .Yod],
    [.Nun, .Qof, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Alef],
    [.Nun, .Qof, .Mem, .Tav],
    [.He, .Yod, .Kaf, .Lamed, .Vav]
  ]
theorem v3_76_pair : verseCount .Hebrew v3_76 = 80 ∧ verseTotal .Hebrew v3_76 = 4655 := ⟨rfl, rfl⟩

/-- Jeremiah 51:12 (Pym 79, 4856). -/
def v3_77 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Het, .Vav, .Mem, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Shin, .Alef, .Vav],
    [.Nun, .Samekh],
    [.He, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.He, .Mem, .Shin, .Mem, .Resh],
    [.He, .Qof, .Yod, .Mem, .Vav],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.He, .Alef, .Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Zayin, .Mem, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .Bet, .Lamed]
  ]
theorem v3_77_pair : verseCount .Hebrew v3_77 = 79 ∧ verseTotal .Hebrew v3_77 = 4856 := ⟨rfl, rfl⟩

/-- Jeremiah 51:13 (Pym 34, 3357). -/
def v3_78 : VerseOf .Hebrew := [
    [.Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Resh, .Bet, .Tav],
    [.Alef, .Vav, .Tsadi, .Resh, .Tav],
    [.Bet, .Alef],
    [.Qof, .Tsadi, .KafFinal],
    [.Alef, .Mem, .Tav],
    [.Bet, .Tsadi, .Ayin, .KafFinal]
  ]
theorem v3_78_pair : verseCount .Hebrew v3_78 = 34 ∧ verseTotal .Hebrew v3_78 = 3357 := ⟨rfl, rfl⟩

/-- Jeremiah 51:14 (Pym 47, 2447). -/
def v3_79 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Nun, .Pe, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Lamed, .Alef, .Tav, .Yod, .KafFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod, .Lamed, .Qof],
    [.Vav, .Ayin, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.He, .Yod, .Dalet, .Dalet]
  ]
theorem v3_79_pair : verseCount .Hebrew v3_79 = 47 ∧ verseTotal .Hebrew v3_79 = 2447 := ⟨rfl, rfl⟩

/-- Jeremiah 51:15 (Pym 38, 3056). -/
def v3_80 : VerseOf .Hebrew := [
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
theorem v3_80_pair : verseCount .Hebrew v3_80 = 38 ∧ verseTotal .Hebrew v3_80 = 3056 := ⟨rfl, rfl⟩

/-- Jeremiah 51:16 (Pym 61, 4672). -/
def v3_81 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Tav, .Tav, .Vav],
    [.He, .Mem, .Vav, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Resh, .Qof, .Yod, .MemFinal],
    [.Lamed, .Mem, .Tet, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Resh, .Vav, .Het],
    [.Mem, .Alef, .Tsadi, .Resh, .Tav, .Yod, .Vav]
  ]
theorem v3_81_pair : verseCount .Hebrew v3_81 = 61 ∧ verseTotal .Hebrew v3_81 = 4672 := ⟨rfl, rfl⟩

/-- Jeremiah 51:17 (Pym 43, 2937). -/
def v3_82 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Ayin, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .Dalet, .Ayin, .Tav],
    [.He, .Bet, .Yod, .Shin],
    [.Kaf, .Lamed],
    [.Tsadi, .Resh, .PeFinal],
    [.Mem, .Pe, .Samekh, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Resh],
    [.Nun, .Samekh, .Kaf, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Vav, .Het],
    [.Bet, .MemFinal]
  ]
theorem v3_82_pair : verseCount .Hebrew v3_82 = 43 ∧ verseTotal .Hebrew v3_82 = 2937 := ⟨rfl, rfl⟩

/-- Jeremiah 51:18 (Pym 29, 2611). -/
def v3_83 : VerseOf .Hebrew := [
    [.He, .Bet, .Lamed],
    [.He, .Mem, .He],
    [.Mem, .Ayin, .Shin, .He],
    [.Tav, .Ayin, .Tav, .Ayin, .Yod, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Yod, .Alef, .Bet, .Dalet, .Vav]
  ]
theorem v3_83_pair : verseCount .Hebrew v3_83 = 29 ∧ verseTotal .Hebrew v3_83 = 2611 := ⟨rfl, rfl⟩

/-- Jeremiah 51:19 (Pym 47, 2498). -/
def v3_84 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Kaf, .Alef, .Lamed, .He],
    [.Het, .Lamed, .Qof],
    [.Yod, .Ayin, .Qof, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.He, .Kaf, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Bet, .Tet],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v3_84_pair : verseCount .Hebrew v3_84 = 47 ∧ verseTotal .Hebrew v3_84 = 2498 := ⟨rfl, rfl⟩

/-- Jeremiah 51:20 (Pym 42, 2843). -/
def v3_85 : VerseOf .Hebrew := [
    [.Mem, .Pe, .TsadiFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Het, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav]
  ]
theorem v3_85_pair : verseCount .Hebrew v3_85 = 42 ∧ verseTotal .Hebrew v3_85 = 2843 := ⟨rfl, rfl⟩

/-- Jeremiah 51:21 (Pym 32, 2132). -/
def v3_86 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Samekh, .Vav, .Samekh],
    [.Vav, .Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Resh, .Kaf, .Bet, .Vav]
  ]
theorem v3_86_pair : verseCount .Hebrew v3_86 = 32 ∧ verseTotal .Hebrew v3_86 = 2132 := ⟨rfl, rfl⟩

/-- Jeremiah 51:22 (Pym 48, 3745). -/
def v3_87 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .He],
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Nun, .Ayin, .Resh],
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Bet, .Het, .Vav, .Resh],
    [.Vav, .Bet, .Tav, .Vav, .Lamed, .He]
  ]
theorem v3_87_pair : verseCount .Hebrew v3_87 = 48 ∧ verseTotal .Hebrew v3_87 = 3745 := ⟨rfl, rfl⟩

/-- Jeremiah 51:23 (Pym 50, 3565). -/
def v3_88 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Ayin, .Dalet, .Resh, .Vav],
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Alef, .Kaf, .Resh],
    [.Vav, .Tsadi, .Mem, .Dalet, .Vav],
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Pe, .Het, .Vav, .Tav],
    [.Vav, .Samekh, .Gimel, .Nun, .Yod, .MemFinal]
  ]
theorem v3_88_pair : verseCount .Hebrew v3_88 = 50 ∧ verseTotal .Hebrew v3_88 = 3565 := ⟨rfl, rfl⟩

/-- Jeremiah 51:24 (Pym 57, 4181). -/
def v3_89 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Mem, .Tav, .Yod],
    [.Lamed, .Bet, .Bet, .Lamed],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_89_pair : verseCount .Hebrew v3_89 = 57 ∧ verseTotal .Hebrew v3_89 = 4181 := ⟨rfl, rfl⟩

/-- Jeremiah 51:25 (Pym 81, 6324). -/
def v3_90 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Resh],
    [.He, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Tet, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Gimel, .Lamed, .Gimel, .Lamed, .Tav, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Samekh, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .He, .Resh],
    [.Shin, .Resh, .Pe, .He]
  ]
theorem v3_90_pair : verseCount .Hebrew v3_90 = 81 ∧ verseTotal .Hebrew v3_90 = 6324 := ⟨rfl, rfl⟩

/-- Jeremiah 51:26 (Pym 50, 2583). -/
def v3_91 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Het, .Vav],
    [.Mem, .Mem, .KafFinal],
    [.Alef, .Bet, .NunFinal],
    [.Lamed, .Pe, .Nun, .He],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Lamed, .Mem, .Vav, .Samekh, .Dalet, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Mem, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_91_pair : verseCount .Hebrew v3_91 = 50 ∧ verseTotal .Hebrew v3_91 = 2583 := ⟨rfl, rfl⟩

/-- Jeremiah 51:27 (Pym 89, 5844). -/
def v3_92 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav],
    [.Nun, .Samekh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Qof, .Ayin, .Vav],
    [.Shin, .Vav, .Pe, .Resh],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Resh, .Resh, .Tet],
    [.Mem, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Kaf, .Nun, .Zayin],
    [.Pe, .Qof, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Tet, .Pe, .Samekh, .Resh],
    [.He, .Ayin, .Lamed, .Vav],
    [.Samekh, .Vav, .Samekh],
    [.Kaf, .Yod, .Lamed, .Qof],
    [.Samekh, .Mem, .Resh]
  ]
theorem v3_92_pair : verseCount .Hebrew v3_92 = 89 ∧ verseTotal .Hebrew v3_92 = 5844 := ⟨rfl, rfl⟩

/-- Jeremiah 51:28 (Pym 53, 4198). -/
def v3_93 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Shin, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Alef, .Tav],
    [.Pe, .Het, .Vav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Samekh, .Gimel, .Nun, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Shin, .Lamed, .Tav, .Vav]
  ]
theorem v3_93_pair : verseCount .Hebrew v3_93 = 53 ∧ verseTotal .Hebrew v3_93 = 4198 := ⟨rfl, rfl⟩

/-- Jeremiah 51:29 (Pym 57, 4703). -/
def v3_94 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Ayin, .Shin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Het, .Lamed],
    [.Kaf, .Yod],
    [.Qof, .Mem, .He],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .Shin, .Mem, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet]
  ]
theorem v3_94_pair : verseCount .Hebrew v3_94 = 57 ∧ verseTotal .Hebrew v3_94 = 4703 := ⟨rfl, rfl⟩

/-- Jeremiah 51:30 (Pym 68, 5262). -/
def v3_95 : VerseOf .Hebrew := [
    [.Het, .Dalet, .Lamed, .Vav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Mem, .Tsadi, .Dalet, .Vav, .Tav],
    [.Nun, .Shin, .Tav, .He],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .MemFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Tsadi, .Yod, .Tav, .Vav],
    [.Mem, .Shin, .Kaf, .Nun, .Tav, .Yod, .He],
    [.Nun, .Shin, .Bet, .Resh, .Vav],
    [.Bet, .Resh, .Yod, .Het, .Yod, .He]
  ]
theorem v3_95_pair : verseCount .Hebrew v3_95 = 68 ∧ verseTotal .Hebrew v3_95 = 5262 := ⟨rfl, rfl⟩

/-- Jeremiah 51:31 (Pym 54, 3334). -/
def v3_96 : VerseOf .Hebrew := [
    [.Resh, .TsadiFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Resh, .TsadiFinal],
    [.Yod, .Resh, .Vav, .TsadiFinal],
    [.Vav, .Mem, .Gimel, .Yod, .Dalet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Mem, .Gimel, .Yod, .Dalet],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Mem, .Qof, .Tsadi, .He]
  ]
theorem v3_96_pair : verseCount .Hebrew v3_96 = 54 ∧ verseTotal .Hebrew v3_96 = 3334 := ⟨rfl, rfl⟩

/-- Jeremiah 51:32 (Pym 45, 3548). -/
def v3_97 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Ayin, .Bet, .Resh, .Vav, .Tav],
    [.Nun, .Tav, .Pe, .Shin, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Gimel, .Mem, .Yod, .MemFinal],
    [.Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Nun, .Bet, .He, .Lamed, .Vav]
  ]
theorem v3_97_pair : verseCount .Hebrew v3_97 = 45 ∧ verseTotal .Hebrew v3_97 = 3548 := ⟨rfl, rfl⟩

/-- Jeremiah 51:33 (Pym 61, 3954). -/
def v3_98 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Kaf, .Gimel, .Resh, .NunFinal],
    [.Ayin, .Tav],
    [.He, .Dalet, .Resh, .Yod, .Kaf, .He],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Bet, .Alef, .He],
    [.Ayin, .Tav],
    [.He, .Qof, .Tsadi, .Yod, .Resh],
    [.Lamed, .He]
  ]
theorem v3_98_pair : verseCount .Hebrew v3_98 = 61 ∧ verseTotal .Hebrew v3_98 = 3954 := ⟨rfl, rfl⟩

/-- Jeremiah 51:34 (Pym 65, 3021). -/
def v3_99 : VerseOf .Hebrew := [
    [.Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.He, .Mem, .Mem, .Nun, .Vav],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.He, .Tsadi, .Yod, .Gimel, .Nun, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.Resh, .Yod, .Qof],
    [.Bet, .Lamed, .Ayin, .Nun, .Vav],
    [.Kaf, .Tav, .Nun, .Yod, .NunFinal],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .Resh, .Shin, .Vav],
    [.Mem, .Ayin, .Dalet, .Nun, .Yod],
    [.He, .Dalet, .Yod, .Het, .Nun, .Vav]
  ]
theorem v3_99_pair : verseCount .Hebrew v3_99 = 65 ∧ verseTotal .Hebrew v3_99 = 3021 := ⟨rfl, rfl⟩

/-- Jeremiah 51:35 (Pym 51, 4292). -/
def v3_100 : VerseOf .Hebrew := [
    [.Het, .Mem, .Samekh, .Yod],
    [.Vav, .Shin, .Alef, .Resh, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Tav, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Bet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Dalet, .Mem, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Tav, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v3_100_pair : verseCount .Hebrew v3_100 = 51 ∧ verseTotal .Hebrew v3_100 = 4292 := ⟨rfl, rfl⟩

/-- Jeremiah 51:36 (Pym 62, 5521). -/
def v3_101 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Resh, .Bet],
    [.Alef, .Tav],
    [.Resh, .Yod, .Bet, .KafFinal],
    [.Vav, .Nun, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Qof, .Mem, .Tav, .KafFinal],
    [.Vav, .He, .Het, .Resh, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Vav, .He, .Bet, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Qof, .Vav, .Resh, .He]
  ]
theorem v3_101_pair : verseCount .Hebrew v3_101 = 62 ∧ verseTotal .Hebrew v3_101 = 5521 := ⟨rfl, rfl⟩

/-- Jeremiah 51:37 (Pym 37, 2614). -/
def v3_102 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Tav, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .He],
    [.Vav, .Shin, .Resh, .Qof, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet]
  ]
theorem v3_102_pair : verseCount .Hebrew v3_102 = 37 ∧ verseTotal .Hebrew v3_102 = 2614 := ⟨rfl, rfl⟩

/-- Jeremiah 51:38 (Pym 29, 1900). -/
def v3_103 : VerseOf .Hebrew := [
    [.Yod, .Het, .Dalet, .Vav],
    [.Kaf, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef, .Gimel, .Vav],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Kaf, .Gimel, .Vav, .Resh, .Yod],
    [.Alef, .Resh, .Yod, .Vav, .Tav]
  ]
theorem v3_103_pair : verseCount .Hebrew v3_103 = 29 ∧ verseTotal .Hebrew v3_103 = 1900 := ⟨rfl, rfl⟩

/-- Jeremiah 51:39 (Pym 60, 4929). -/
def v3_104 : VerseOf .Hebrew := [
    [.Bet, .Het, .Mem, .MemFinal],
    [.Alef, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .He, .Shin, .Kaf, .Resh, .Tav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Ayin, .Lamed, .Zayin, .Vav],
    [.Vav, .Yod, .Shin, .Nun, .Vav],
    [.Shin, .Nun, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Yod, .Tsadi, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_104_pair : verseCount .Hebrew v3_104 = 60 ∧ verseTotal .Hebrew v3_104 = 4929 := ⟨rfl, rfl⟩

/-- Jeremiah 51:40 (Pym 30, 1357). -/
def v3_105 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Resh, .Yod, .Dalet, .MemFinal],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tet, .Bet, .Vav, .Het],
    [.Kaf, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v3_105_pair : verseCount .Hebrew v3_105 = 30 ∧ verseTotal .Hebrew v3_105 = 1357 := ⟨rfl, rfl⟩

/-- Jeremiah 51:41 (Pym 45, 4048). -/
def v3_106 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.Shin, .Shin, .KafFinal],
    [.Vav, .Tav, .Tav, .Pe, .Shin],
    [.Tav, .He, .Lamed, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .KafFinal],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v3_106_pair : verseCount .Hebrew v3_106 = 45 ∧ verseTotal .Hebrew v3_106 = 4048 := ⟨rfl, rfl⟩

/-- Jeremiah 51:42 (Pym 25, 981). -/
def v3_107 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Bet, .He, .Mem, .Vav, .NunFinal],
    [.Gimel, .Lamed, .Yod, .Vav],
    [.Nun, .Kaf, .Samekh, .Tav, .He]
  ]
theorem v3_107_pair : verseCount .Hebrew v3_107 = 25 ∧ verseTotal .Hebrew v3_107 = 981 := ⟨rfl, rfl⟩

/-- Jeremiah 51:43 (Pym 53, 2885). -/
def v3_108 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav],
    [.Ayin, .Resh, .Yod, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Yod, .He],
    [.Vav, .Ayin, .Resh, .Bet, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .He, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Bet, .He, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v3_108_pair : verseCount .Hebrew v3_108 = 53 ∧ verseTotal .Hebrew v3_108 = 2885 := ⟨rfl, rfl⟩

/-- Jeremiah 51:44 (Pym 62, 3115). -/
def v3_109 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Lamed],
    [.Bet, .Bet, .Bet, .Lamed],
    [.Vav, .He, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Lamed, .Ayin, .Vav],
    [.Mem, .Pe, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Nun, .He, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Het, .Vav, .Mem, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Nun, .Pe, .Lamed, .He]
  ]
theorem v3_109_pair : verseCount .Hebrew v3_109 = 62 ∧ verseTotal .Hebrew v3_109 = 3115 := ⟨rfl, rfl⟩

/-- Jeremiah 51:45 (Pym 36, 2338). -/
def v3_110 : VerseOf .Hebrew := [
    [.Tsadi, .Alef, .Vav],
    [.Mem, .Tav, .Vav, .Kaf, .He],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Mem, .Lamed, .Tet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Mem, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_110_pair : verseCount .Hebrew v3_110 = 36 ∧ verseTotal .Hebrew v3_110 = 2338 := ⟨rfl, rfl⟩

/-- Jeremiah 51:46 (Pym 79, 5723). -/
def v3_111 : VerseOf .Hebrew := [
    [.Vav, .Pe, .NunFinal],
    [.Yod, .Resh, .KafFinal],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Tav, .Yod, .Resh, .Alef, .Vav],
    [.Bet, .Shin, .Mem, .Vav, .Ayin, .He],
    [.He, .Nun, .Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Alef],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Mem, .Vav, .Ayin, .He],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Mem, .Vav, .Ayin, .He],
    [.Vav, .Het, .Mem, .Samekh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Lamed]
  ]
theorem v3_111_pair : verseCount .Hebrew v3_111 = 79 ∧ verseTotal .Hebrew v3_111 = 5723 := ⟨rfl, rfl⟩

/-- Jeremiah 51:47 (Pym 58, 2995). -/
def v3_112 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Samekh, .Yod, .Lamed, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .He],
    [.Tav, .Bet, .Vav, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Lamed, .Lamed, .Yod, .He],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v3_112_pair : verseCount .Hebrew v3_112 = 58 ∧ verseTotal .Hebrew v3_112 = 2995 := ⟨rfl, rfl⟩

/-- Jeremiah 51:48 (Pym 54, 2573). -/
def v3_113 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Nun, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Lamed, .He],
    [.He, .Shin, .Vav, .Dalet, .Dalet, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_113_pair : verseCount .Hebrew v3_113 = 54 ∧ verseTotal .Hebrew v3_113 = 2573 := ⟨rfl, rfl⟩

/-- Jeremiah 51:49 (Pym 38, 1583). -/
def v3_114 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .Nun, .Pe, .Lamed],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .MemFinal],
    [.Lamed, .Bet, .Bet, .Lamed],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_114_pair : verseCount .Hebrew v3_114 = 38 ∧ verseTotal .Hebrew v3_114 = 1583 := ⟨rfl, rfl⟩

/-- Jeremiah 51:50 (Pym 53, 3336). -/
def v3_115 : VerseOf .Hebrew := [
    [.Pe, .Lamed, .Tet, .Yod, .MemFinal],
    [.Mem, .Het, .Resh, .Bet],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Mem, .Dalet, .Vav],
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal]
  ]
theorem v3_115_pair : verseCount .Hebrew v3_115 = 53 ∧ verseTotal .Hebrew v3_115 = 3336 := ⟨rfl, rfl⟩

/-- Jeremiah 51:51 (Pym 51, 3211). -/
def v3_116 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Het, .Resh, .Pe, .He],
    [.Kaf, .Samekh, .Tav, .He],
    [.Kaf, .Lamed, .Mem, .He],
    [.Pe, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Vav],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_116_pair : verseCount .Hebrew v3_116 = 51 ∧ verseTotal .Hebrew v3_116 = 3211 := ⟨rfl, rfl⟩

/-- Jeremiah 51:52 (Pym 50, 1908). -/
def v3_117 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Samekh, .Yod, .Lamed, .Yod, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .He],
    [.Yod, .Alef, .Nun, .Qof],
    [.Het, .Lamed, .Lamed]
  ]
theorem v3_117_pair : verseCount .Hebrew v3_117 = 50 ∧ verseTotal .Hebrew v3_117 = 1908 := ⟨rfl, rfl⟩

/-- Jeremiah 51:53 (Pym 50, 3040). -/
def v3_118 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Lamed, .He],
    [.Bet, .Bet, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Yod],
    [.Tav, .Bet, .Tsadi, .Resh],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Ayin, .Zayin, .He],
    [.Mem, .Alef, .Tav, .Yod],
    [.Yod, .Bet, .Alef, .Vav],
    [.Shin, .Dalet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_118_pair : verseCount .Hebrew v3_118 = 50 ∧ verseTotal .Hebrew v3_118 = 3040 := ⟨rfl, rfl⟩

/-- Jeremiah 51:54 (Pym 28, 1648). -/
def v3_119 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Zayin, .Ayin, .Qof, .He],
    [.Mem, .Bet, .Bet, .Lamed],
    [.Vav, .Shin, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v3_119_pair : verseCount .Hebrew v3_119 = 28 ∧ verseTotal .Hebrew v3_119 = 1648 := ⟨rfl, rfl⟩

/-- Jeremiah 51:55 (Pym 57, 2666). -/
def v3_120 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Bet, .Dalet],
    [.Mem, .Mem, .Nun, .He],
    [.Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Mem, .Vav],
    [.Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.Qof, .Vav, .Lamed, .MemFinal]
  ]
theorem v3_120_pair : verseCount .Hebrew v3_120 = 57 ∧ verseTotal .Hebrew v3_120 = 2666 := ⟨rfl, rfl⟩

/-- Jeremiah 51:56 (Pym 59, 4313). -/
def v3_121 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .He],
    [.Ayin, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Shin, .Vav, .Dalet, .Dalet],
    [.Vav, .Nun, .Lamed, .Kaf, .Dalet, .Vav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .He],
    [.Het, .Tav, .Tav, .He],
    [.Qof, .Shin, .Tav, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Mem, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .MemFinal],
    [.Yod, .Shin, .Lamed, .MemFinal]
  ]
theorem v3_121_pair : verseCount .Hebrew v3_121 = 59 ∧ verseTotal .Hebrew v3_121 = 4313 := ⟨rfl, rfl⟩

/-- Jeremiah 51:57 (Pym 75, 4998). -/
def v3_122 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Kaf, .Resh, .Tav, .Yod],
    [.Shin, .Resh, .Yod, .He],
    [.Vav, .Het, .Kaf, .Mem, .Yod, .He],
    [.Pe, .Het, .Vav, .Tav, .Yod, .He],
    [.Vav, .Samekh, .Gimel, .Nun, .Yod, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Yod, .He],
    [.Vav, .Yod, .Shin, .Nun, .Vav],
    [.Shin, .Nun, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Yod, .Tsadi, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v3_122_pair : verseCount .Hebrew v3_122 = 75 ∧ verseTotal .Hebrew v3_122 = 4998 := ⟨rfl, rfl⟩

/-- Jeremiah 51:58 (Pym 86, 6041). -/
def v3_123 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Het, .Mem, .Vav, .Tav],
    [.Bet, .Bet, .Lamed],
    [.He, .Resh, .Het, .Bet, .He],
    [.Ayin, .Resh, .Ayin, .Resh],
    [.Tav, .Tav, .Ayin, .Resh, .Ayin, .Resh],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .He],
    [.He, .Gimel, .Bet, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Yod, .Tsadi, .Tav, .Vav],
    [.Vav, .Yod, .Gimel, .Ayin, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Dalet, .Yod],
    [.Resh, .Yod, .Qof],
    [.Vav, .Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Bet, .Dalet, .Yod],
    [.Alef, .Shin],
    [.Vav, .Yod, .Ayin, .Pe, .Vav]
  ]
theorem v3_123_pair : verseCount .Hebrew v3_123 = 86 ∧ verseTotal .Hebrew v3_123 = 6041 := ⟨rfl, rfl⟩

/-- Jeremiah 51:59 (Pym 91, 6483). -/
def v3_124 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Het, .Samekh, .Yod, .He],
    [.Bet, .Lamed, .Kaf, .Tav, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Resh, .Bet, .Ayin, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Resh, .Yod, .He],
    [.Shin, .Resh],
    [.Mem, .Nun, .Vav, .Het, .He]
  ]
theorem v3_124_pair : verseCount .Hebrew v3_124 = 91 ∧ verseTotal .Hebrew v3_124 = 6483 := ⟨rfl, rfl⟩

/-- Jeremiah 51:60 (Pym 64, 4094). -/
def v3_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Bet, .Lamed]
  ]
theorem v3_125_pair : verseCount .Hebrew v3_125 = 64 ∧ verseTotal .Hebrew v3_125 = 4094 := ⟨rfl, rfl⟩

/-- Jeremiah 51:61 (Pym 48, 3228). -/
def v3_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Resh, .Yod, .He],
    [.Kaf, .Bet, .Alef, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Resh, .Alef, .Yod, .Tav],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v3_126_pair : verseCount .Hebrew v3_126 = 48 ∧ verseTotal .Hebrew v3_126 = 3228 := ⟨rfl, rfl⟩

/-- Jeremiah 51:62 (Pym 75, 5443). -/
def v3_127 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav, .Vav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Yod, .Vav, .Tav],
    [.Bet, .Vav],
    [.Yod, .Vav, .Shin, .Bet],
    [.Lamed, .Mem, .Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Mem, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .He]
  ]
theorem v3_127_pair : verseCount .Hebrew v3_127 = 75 ∧ verseTotal .Hebrew v3_127 = 5443 := ⟨rfl, rfl⟩

/-- Jeremiah 51:63 (Pym 48, 4683). -/
def v3_128 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Kaf, .Lamed, .Tav, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He],
    [.Tav, .Qof, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .He, .Shin, .Lamed, .Kaf, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.Pe, .Resh, .Tav]
  ]
theorem v3_128_pair : verseCount .Hebrew v3_128 = 48 ∧ verseTotal .Hebrew v3_128 = 4683 := ⟨rfl, rfl⟩

/-- Jeremiah 51:64 (Pym 65, 4182). -/
def v3_129 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .Kaf, .He],
    [.Tav, .Shin, .Qof, .Ayin],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Vav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Ayin, .Pe, .Vav],
    [.Ayin, .Dalet],
    [.He, .Nun, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav]
  ]
theorem v3_129_pair : verseCount .Hebrew v3_129 = 65 ∧ verseTotal .Hebrew v3_129 = 4182 := ⟨rfl, rfl⟩

/-- Jeremiah 52:1 (Pym 70, 5068). -/
def v3_130 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Shin, .Nun, .He],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Het, .Mem, .Yod, .Tet, .Lamed],
    [.Bet, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Lamed, .Bet, .Nun, .He]
  ]
theorem v3_130_pair : verseCount .Hebrew v3_130 = 70 ∧ verseTotal .Hebrew v3_130 = 5068 := ⟨rfl, rfl⟩

/-- Jeremiah 52:2 (Pym 32, 1956). -/
def v3_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal]
  ]
theorem v3_131_pair : verseCount .Hebrew v3_131 = 32 ∧ verseTotal .Hebrew v3_131 = 1956 := ⟨rfl, rfl⟩

/-- Jeremiah 52:3 (Pym 64, 3060). -/
def v3_132 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Resh, .Dalet],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v3_132_pair : verseCount .Hebrew v3_132 = 64 ∧ verseTotal .Hebrew v3_132 = 3060 := ⟨rfl, rfl⟩

/-- Jeremiah 52:4 (Pym 98, 5608). -/
def v3_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Tav, .Shin, .Ayin, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Dalet, .Yod, .Qof],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v3_133_pair : verseCount .Hebrew v3_133 = 98 ∧ verseTotal .Hebrew v3_133 = 5608 := ⟨rfl, rfl⟩

/-- Jeremiah 52:5 (Pym 36, 3151). -/
def v3_134 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh],
    [.Ayin, .Dalet],
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav]
  ]
theorem v3_134_pair : verseCount .Hebrew v3_134 = 36 ∧ verseTotal .Hebrew v3_134 = 3151 := ⟨rfl, rfl⟩

/-- Jeremiah 52:6 (Pym 48, 2991). -/
def v3_135 : VerseOf .Hebrew := [
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Tav, .Shin, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.He, .Resh, .Ayin, .Bet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_135_pair : verseCount .Hebrew v3_135 = 48 ∧ verseTotal .Hebrew v3_135 = 2991 := ⟨rfl, rfl⟩

/-- Jeremiah 52:7 (Pym 96, 5672). -/
def v3_136 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Qof, .Ayin],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .Bet, .Resh, .Het, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .He, .Ayin, .Yod, .Resh],
    [.Lamed, .Yod, .Lamed, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.He, .Het, .Mem, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Gimel, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Ayin, .Resh, .Bet, .He]
  ]
theorem v3_136_pair : verseCount .Hebrew v3_136 = 96 ∧ verseTotal .Hebrew v3_136 = 5672 := ⟨rfl, rfl⟩

/-- Jeremiah 52:8 (Pym 61, 3383). -/
def v3_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Yod, .Gimel, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Ayin, .Resh, .Bet, .Tav],
    [.Yod, .Resh, .Het, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Nun, .Pe, .Tsadi, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v3_137_pair : verseCount .Hebrew v3_137 = 61 ∧ verseTotal .Hebrew v3_137 = 3383 := ⟨rfl, rfl⟩

/-- Jeremiah 52:9 (Pym 54, 4468). -/
def v3_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Resh, .Bet, .Lamed, .Tav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Tav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal]
  ]
theorem v3_138_pair : verseCount .Hebrew v3_138 = 54 ∧ verseTotal .Hebrew v3_138 = 4468 := ⟨rfl, rfl⟩

/-- Jeremiah 52:10 (Pym 52, 3307). -/
def v3_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Het, .Tet],
    [.Bet, .Resh, .Bet, .Lamed, .Tav, .He]
  ]
theorem v3_139_pair : verseCount .Hebrew v3_139 = 52 ∧ verseTotal .Hebrew v3_139 = 3307 := ⟨rfl, rfl⟩

/-- Jeremiah 52:11 (Pym 70, 4391). -/
def v3_140 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Bet, .Nun, .Het, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Bet, .Lamed, .He],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Pe, .Qof, .Dalet, .Tav],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Tav, .Vav]
  ]
theorem v3_140_pair : verseCount .Hebrew v3_140 = 70 ∧ verseTotal .Hebrew v3_140 = 4391 := ⟨rfl, rfl⟩

/-- Jeremiah 52:12 (Pym 92, 6486). -/
def v3_141 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Dalet, .Shin],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .Alef],
    [.Shin, .Nun, .Tav],
    [.Tav, .Shin, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Alef],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v3_141_pair : verseCount .Hebrew v3_141 = 92 ∧ verseTotal .Hebrew v3_141 = 6486 := ⟨rfl, rfl⟩

/-- Jeremiah 52:13 (Pym 57, 5604). -/
def v3_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Tav, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v3_142_pair : verseCount .Hebrew v3_142 = 57 ∧ verseTotal .Hebrew v3_142 = 5604 := ⟨rfl, rfl⟩

/-- Jeremiah 52:14 (Pym 45, 3762). -/
def v3_143 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Mem, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Nun, .Tav, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal]
  ]
theorem v3_143_pair : verseCount .Hebrew v3_143 = 45 ∧ verseTotal .Hebrew v3_143 = 3762 := ⟨rfl, rfl⟩

/-- Jeremiah 52:15 (Pym 83, 5818). -/
def v3_144 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Dalet, .Lamed, .Vav, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .Alef, .Mem, .Vav, .NunFinal],
    [.He, .Gimel, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal]
  ]
theorem v3_144_pair : verseCount .Hebrew v3_144 = 83 ∧ verseTotal .Hebrew v3_144 = 5818 := ⟨rfl, rfl⟩

/-- Jeremiah 52:16 (Pym 43, 2330). -/
def v3_145 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Dalet, .Lamed, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Yod, .Gimel, .Bet, .Yod, .MemFinal]
  ]
theorem v3_145_pair : verseCount .Hebrew v3_145 = 43 ∧ verseTotal .Hebrew v3_145 = 2330 := ⟨rfl, rfl⟩

/-- Jeremiah 52:17 (Pym 81, 7851). -/
def v3_146 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Yod, .MemFinal],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Resh, .Vav],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Het, .Shin, .Tav, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v3_146_pair : verseCount .Hebrew v3_146 = 81 ∧ verseTotal .Hebrew v3_146 = 7851 := ⟨rfl, rfl⟩

/-- Jeremiah 52:18 (Pym 71, 7690). -/
def v3_147 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Resh, .Qof, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Pe, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh, .Tav, .Vav],
    [.Bet, .He, .MemFinal],
    [.Lamed, .Qof, .Het, .Vav]
  ]
theorem v3_147_pair : verseCount .Hebrew v3_147 = 71 ∧ verseTotal .Hebrew v3_147 = 7690 := ⟨rfl, rfl⟩

/-- Jeremiah 52:19 (Pym 92, 8930). -/
def v3_148 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Het, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Pe, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Qof, .Yod, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Zayin, .He, .Bet],
    [.Zayin, .He, .Bet],
    [.Vav, .Alef, .Shin, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Qof, .Het],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal]
  ]
theorem v3_148_pair : verseCount .Hebrew v3_148 = 92 ∧ verseTotal .Hebrew v3_148 = 8930 := ⟨rfl, rfl⟩

/-- Jeremiah 52:20 (Pym 93, 7873). -/
def v3_149 : VerseOf .Hebrew := [
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .He, .Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Het, .Tav],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Nun, .Het, .Shin, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v3_149_pair : verseCount .Hebrew v3_149 = 93 ∧ verseTotal .Hebrew v3_149 = 7873 := ⟨rfl, rfl⟩

/-- Jeremiah 52:21 (Pym 70, 4009). -/
def v3_150 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .He],
    [.He, .Ayin, .Mem, .Dalet],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Het, .Vav, .Tet],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Yod, .Samekh, .Bet, .Nun, .Vav],
    [.Vav, .Ayin, .Bet, .Yod, .Vav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Tsadi, .Bet, .Ayin, .Vav, .Tav],
    [.Nun, .Bet, .Vav, .Bet]
  ]
theorem v3_150_pair : verseCount .Hebrew v3_150 = 70 ∧ verseTotal .Hebrew v3_150 = 4009 := ⟨rfl, rfl⟩

/-- Jeremiah 52:22 (Pym 86, 8318). -/
def v3_151 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Resh, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Qof, .Vav, .Mem, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.He, .Alef, .Het, .Tav],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Shin, .Bet, .Kaf, .He],
    [.Vav, .Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Vav, .Tav, .Resh, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.He, .Kaf, .Lamed],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Kaf, .Alef, .Lamed, .He],
    [.Lamed, .Ayin, .Mem, .Vav, .Dalet],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal]
  ]
theorem v3_151_pair : verseCount .Hebrew v3_151 = 86 ∧ verseTotal .Hebrew v3_151 = 8318 := ⟨rfl, rfl⟩

/-- Jeremiah 52:23 (Pym 47, 2985). -/
def v3_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Resh, .Mem, .Nun, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Resh, .Vav, .Het, .He],
    [.Kaf, .Lamed],
    [.He, .Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Ayin, .Lamed],
    [.He, .Shin, .Bet, .Kaf, .He],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v3_152_pair : verseCount .Hebrew v3_152 = 47 ∧ verseTotal .Hebrew v3_152 = 2985 := ⟨rfl, rfl⟩

/-- Jeremiah 52:24 (Pym 54, 5141). -/
def v3_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod, .He],
    [.Kaf, .He, .NunFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Pe, .Nun, .Yod, .He],
    [.Kaf, .He, .NunFinal],
    [.He, .Mem, .Shin, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Samekh, .PeFinal]
  ]
theorem v3_153_pair : verseCount .Hebrew v3_153 = 54 ∧ verseTotal .Hebrew v3_153 = 5141 := ⟨rfl, rfl⟩

/-- Jeremiah 52:25 (Pym 127, 9058). -/
def v3_154 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Qof, .Het],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Alef, .Het, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Pe, .Qof, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Resh, .Alef, .Yod],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.Shin, .Resh],
    [.He, .Tsadi, .Bet, .Alef],
    [.He, .Mem, .Tsadi, .Bet, .Alef],
    [.Alef, .Tav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v3_154_pair : verseCount .Hebrew v3_154 = 127 ∧ verseTotal .Hebrew v3_154 = 9058 := ⟨rfl, rfl⟩

/-- Jeremiah 52:26 (Pym 44, 2467). -/
def v3_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Resh, .Bet, .Lamed, .Tav, .He]
  ]
theorem v3_155_pair : verseCount .Hebrew v3_155 = 44 ∧ verseTotal .Hebrew v3_155 = 2467 := ⟨rfl, rfl⟩

/-- Jeremiah 52:27 (Pym 48, 2758). -/
def v3_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Mem, .Tav, .MemFinal],
    [.Bet, .Resh, .Bet, .Lamed, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Tav],
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Vav]
  ]
theorem v3_156_pair : verseCount .Hebrew v3_156 = 48 ∧ verseTotal .Hebrew v3_156 = 2758 := ⟨rfl, rfl⟩

/-- Jeremiah 52:28 (Pym 54, 4901). -/
def v3_157 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v3_157_pair : verseCount .Hebrew v3_157 = 54 ∧ verseTotal .Hebrew v3_157 = 4901 := ⟨rfl, rfl⟩

/-- Jeremiah 52:29 (Pym 51, 5315). -/
def v3_158 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v3_158_pair : verseCount .Hebrew v3_158 = 51 ∧ verseTotal .Hebrew v3_158 = 5315 := ⟨rfl, rfl⟩

/-- Jeremiah 52:30 (Pym 91, 7618). -/
def v3_159 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.He, .Gimel, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v3_159_pair : verseCount .Hebrew v3_159 = 91 ∧ verseTotal .Hebrew v3_159 = 7618 := ⟨rfl, rfl⟩

/-- Jeremiah 52:31 (Pym 125, 8948). -/
def v3_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .He],
    [.Lamed, .Gimel, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .Yod, .Kaf, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Het, .Dalet, .Shin],
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Nun, .Shin, .Alef],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Mem, .Resh, .Dalet, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Shin, .Nun, .Tav],
    [.Mem, .Lamed, .Kaf, .Tav, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Yod, .He, .Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Vav, .Tav, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .Alef]
  ]
theorem v3_160_pair : verseCount .Hebrew v3_160 = 125 ∧ verseTotal .Hebrew v3_160 = 8948 := ⟨rfl, rfl⟩

/-- Jeremiah 52:32 (Pym 45, 3375). -/
def v3_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Tet, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Kaf, .Samekh, .Alef],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Bet, .Bet, .Lamed]
  ]
theorem v3_161_pair : verseCount .Hebrew v3_161 = 45 ∧ verseTotal .Hebrew v3_161 = 3375 := ⟨rfl, rfl⟩

/-- Jeremiah 52:33 (Pym 38, 1737). -/
def v3_162 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .He],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Kaf, .Lamed, .Alef, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Vav]
  ]
theorem v3_162_pair : verseCount .Hebrew v3_162 = 38 ∧ verseTotal .Hebrew v3_162 = 1737 := ⟨rfl, rfl⟩

/-- Jeremiah 52:34 (Pym 58, 3842). -/
def v3_163 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Het, .Tav, .Vav],
    [.Alef, .Resh, .Het, .Tav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Nun, .Tav, .Nun, .He],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav]
  ]
theorem v3_163_pair : verseCount .Hebrew v3_163 = 58 ∧ verseTotal .Hebrew v3_163 = 3842 := ⟨rfl, rfl⟩
