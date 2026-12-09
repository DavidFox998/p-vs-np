/-!
# The Tapestry — Tanakh 11-2Kgs, part 2 of 2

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


/-- 2 Kings 15:9 (Pym 63, 4811). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 63 ∧ verseTotal .Hebrew v1_0 = 4811 := ⟨rfl, rfl⟩

/-- 2 Kings 15:10 (Pym 44, 3162). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Bet, .Shin],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Qof, .Bet, .Lamed],
    [.Ayin, .MemFinal],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 44 ∧ verseTotal .Hebrew v1_1 = 3162 := ⟨rfl, rfl⟩

/-- 2 Kings 15:11 (Pym 46, 3079). -/
def v1_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 46 ∧ verseTotal .Hebrew v1_2 = 3079 := ⟨rfl, rfl⟩

/-- 2 Kings 15:12 (Pym 57, 2860). -/
def v1_3 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Nun, .Yod],
    [.Resh, .Bet, .Yod, .Ayin, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .NunFinal]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 57 ∧ verseTotal .Hebrew v1_3 = 2860 := ⟨rfl, rfl⟩

/-- 2 Kings 15:13 (Pym 60, 4667). -/
def v1_4 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Bet, .Yod, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Shin, .Nun, .He],
    [.Lamed, .Ayin, .Zayin, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Het],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 60 ∧ verseTotal .Hebrew v1_4 = 4667 := ⟨rfl, rfl⟩

/-- 2 Kings 15:14 (Pym 65, 4865). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Bet, .NunFinal],
    [.Gimel, .Dalet, .Yod],
    [.Mem, .Tav, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Bet, .Yod, .Shin],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 65 ∧ verseTotal .Hebrew v1_5 = 4865 := ⟨rfl, rfl⟩

/-- 2 Kings 15:15 (Pym 55, 4920). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Qof, .Shin, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Qof, .Shin, .Resh],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 55 ∧ verseTotal .Hebrew v1_6 = 4920 := ⟨rfl, rfl⟩

/-- 2 Kings 15:16 (Pym 63, 5132). -/
def v1_7 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Kaf, .He],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Pe, .Samekh, .Het],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .Yod, .He],
    [.Mem, .Tav, .Resh, .Tsadi, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Pe, .Tav, .Het],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .He, .Resh, .Vav, .Tav, .Yod, .He],
    [.Bet, .Qof, .Ayin]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 63 ∧ verseTotal .Hebrew v1_7 = 5132 := ⟨rfl, rfl⟩

/-- 2 Kings 15:17 (Pym 62, 5511). -/
def v1_8 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Shin, .Nun, .He],
    [.Lamed, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Bet, .NunFinal],
    [.Gimel, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 62 ∧ verseTotal .Hebrew v1_8 = 5511 := ⟨rfl, rfl⟩

/-- 2 Kings 15:18 (Pym 59, 3711). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 59 ∧ verseTotal .Hebrew v1_9 = 3711 := ⟨rfl, rfl⟩

/-- 2 Kings 15:19 (Pym 67, 3583). -/
def v1_10 : VerseOf .Hebrew := [
    [.Bet, .Alef],
    [.Pe, .Vav, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Lamed, .Pe, .Vav, .Lamed],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .He, .Het, .Zayin, .Yod, .Qof],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 67 ∧ verseTotal .Hebrew v1_10 = 3583 := ⟨rfl, rfl⟩

/-- 2 Kings 15:20 (Pym 88, 6424). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Shin, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 88 ∧ verseTotal .Hebrew v1_11 = 6424 := ⟨rfl, rfl⟩

/-- 2 Kings 15:21 (Pym 57, 3899). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Mem, .Nun, .Het, .MemFinal],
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
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 57 ∧ verseTotal .Hebrew v1_12 = 3899 := ⟨rfl, rfl⟩

/-- 2 Kings 15:22 (Pym 34, 2196). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Pe, .Qof, .Het, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 34 ∧ verseTotal .Hebrew v1_13 = 2196 := ⟨rfl, rfl⟩

/-- 2 Kings 15:23 (Pym 58, 4469). -/
def v1_14 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Lamed, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Qof, .Het, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 58 ∧ verseTotal .Hebrew v1_14 = 4469 := ⟨rfl, rfl⟩

/-- 2 Kings 15:24 (Pym 51, 3495). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 51 ∧ verseTotal .Hebrew v1_15 = 3495 := ⟨rfl, rfl⟩

/-- 2 Kings 15:25 (Pym 101, 7087). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Pe, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Shin, .Lamed, .Yod, .Shin, .Vav],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .Mem, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Gimel, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 101 ∧ verseTotal .Hebrew v1_16 = 7087 := ⟨rfl, rfl⟩

/-- 2 Kings 15:26 (Pym 55, 3972). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Pe, .Qof, .Het, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 55 ∧ verseTotal .Hebrew v1_17 = 3972 := ⟨rfl, rfl⟩

/-- 2 Kings 15:27 (Pym 66, 5538). -/
def v1_18 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Lamed, .Ayin, .Zayin, .Resh, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 66 ∧ verseTotal .Hebrew v1_18 = 5538 := ⟨rfl, rfl⟩

/-- 2 Kings 15:28 (Pym 52, 3545). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .NunFinal],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 52 ∧ verseTotal .Hebrew v1_19 = 3545 := ⟨rfl, rfl⟩

/-- 2 Kings 15:29 (Pym 113, 8857). -/
def v1_20 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod],
    [.Pe, .Qof, .Het],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef],
    [.Tav, .Gimel, .Lamed, .Tav],
    [.Pe, .Lamed, .Alef, .Samekh, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Ayin, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Nun, .Vav, .Het],
    [.Vav, .Alef, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Tav],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Lamed, .Yod, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Yod, .Gimel, .Lamed, .MemFinal],
    [.Alef, .Shin, .Vav, .Resh, .He]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 113 ∧ verseTotal .Hebrew v1_20 = 8857 := ⟨rfl, rfl⟩

/-- 2 Kings 15:30 (Pym 72, 5772). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh],
    [.Qof, .Shin, .Resh],
    [.He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Pe, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Bet, .Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Yod, .He]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 72 ∧ verseTotal .Hebrew v1_21 = 5772 := ⟨rfl, rfl⟩

/-- 2 Kings 15:31 (Pym 53, 3957). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Pe, .Qof, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 53 ∧ verseTotal .Hebrew v1_22 = 3957 := ⟨rfl, rfl⟩

/-- 2 Kings 15:32 (Pym 50, 3510). -/
def v1_23 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 50 ∧ verseTotal .Hebrew v1_23 = 3510 := ⟨rfl, rfl⟩

/-- 2 Kings 15:33 (Pym 59, 5225). -/
def v1_24 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.He, .Yod, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Alef],
    [.Bet, .Tav],
    [.Tsadi, .Dalet, .Vav, .Qof]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 59 ∧ verseTotal .Hebrew v1_24 = 5225 := ⟨rfl, rfl⟩

/-- 2 Kings 15:34 (Pym 38, 2507). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Ayin, .Zayin, .Yod, .He, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Ayin, .Shin, .He]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 38 ∧ verseTotal .Hebrew v1_25 = 2507 := ⟨rfl, rfl⟩

/-- 2 Kings 15:35 (Pym 60, 3856). -/
def v1_26 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Bet, .Bet, .Mem, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .He],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 60 ∧ verseTotal .Hebrew v1_26 = 3856 := ⟨rfl, rfl⟩

/-- 2 Kings 15:36 (Pym 53, 3644). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Vav, .Tav, .MemFinal],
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
theorem v1_27_pair : verseCount .Hebrew v1_27 = 53 ∧ verseTotal .Hebrew v1_27 = 3644 := ⟨rfl, rfl⟩

/-- 2 Kings 15:37 (Pym 51, 2255). -/
def v1_28 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.He, .Het, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Shin, .Lamed, .Yod, .Het],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Pe, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 51 ∧ verseTotal .Hebrew v1_28 = 2255 := ⟨rfl, rfl⟩

/-- 2 Kings 15:38 (Pym 55, 3489). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 55 ∧ verseTotal .Hebrew v1_29 = 3489 := ⟨rfl, rfl⟩

/-- 2 Kings 16:1 (Pym 46, 3349). -/
def v1_30 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Pe, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 46 ∧ verseTotal .Hebrew v1_30 = 3349 := ⟨rfl, rfl⟩

/-- 2 Kings 16:2 (Pym 70, 4555). -/
def v1_31 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Het, .Zayin],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .He],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Kaf, .Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 70 ∧ verseTotal .Hebrew v1_31 = 4555 := ⟨rfl, rfl⟩

/-- 2 Kings 16:3 (Pym 71, 5265). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.He, .Ayin, .Bet, .Yod, .Resh],
    [.Bet, .Alef, .Shin],
    [.Kaf, .Tav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 71 ∧ verseTotal .Hebrew v1_32 = 5265 := ⟨rfl, rfl⟩

/-- 2 Kings 16:4 (Pym 36, 2794). -/
def v1_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Bet, .Bet, .Mem, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 36 ∧ verseTotal .Hebrew v1_33 = 2794 := ⟨rfl, rfl⟩

/-- 2 Kings 16:5 (Pym 70, 3355). -/
def v1_34 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Ayin, .Lamed, .He],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Pe, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Resh, .Mem, .Lamed, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Tsadi, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Zayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Lamed, .Het, .MemFinal]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 70 ∧ verseTotal .Hebrew v1_34 = 3355 := ⟨rfl, rfl⟩

/-- 2 Kings 16:6 (Pym 80, 5531). -/
def v1_35 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.He, .Shin, .Yod, .Bet],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Lamed, .Tav],
    [.Lamed, .Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Nun, .Shin, .Lamed],
    [.Alef, .Tav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Alef, .Yod, .Lamed, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Alef, .Yod, .Lamed, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 80 ∧ verseTotal .Hebrew v1_35 = 5531 := ⟨rfl, rfl⟩

/-- 2 Kings 16:7 (Pym 86, 4959). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Het, .Zayin],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Lamed, .Tav],
    [.Pe, .Lamed, .Samekh, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Bet, .Nun, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Lamed, .He],
    [.Vav, .He, .Vav, .Shin, .Ayin, .Nun, .Yod],
    [.Mem, .Kaf, .PeFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Mem, .Kaf, .PeFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Qof, .Vav, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 86 ∧ verseTotal .Hebrew v1_36 = 4959 := ⟨rfl, rfl⟩

/-- 2 Kings 16:8 (Pym 62, 4261). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Het, .Zayin],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Shin, .Het, .Dalet]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 62 ∧ verseTotal .Hebrew v1_37 = 4261 := ⟨rfl, rfl⟩

/-- 2 Kings 16:9 (Pym 59, 4640). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Yod, .Tav, .Pe, .Shin, .He],
    [.Vav, .Yod, .Gimel, .Lamed, .He],
    [.Qof, .Yod, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.He, .Mem, .Yod, .Tav]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 59 ∧ verseTotal .Hebrew v1_38 = 4640 := ⟨rfl, rfl⟩

/-- 2 Kings 16:10 (Pym 107, 8273). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Tav, .Gimel, .Lamed, .Tav],
    [.Pe, .Lamed, .Alef, .Samekh, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Dalet, .Vav, .Mem, .Shin, .Qof],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Bet, .Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Alef, .Lamed],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.Tav, .Bet, .Nun, .Yod, .Tav, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He, .Vav]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 107 ∧ verseTotal .Hebrew v1_39 = 8273 := ⟨rfl, rfl⟩

/-- 2 Kings 16:11 (Pym 72, 3762). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Mem, .Dalet, .Mem, .Shin, .Qof],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Mem, .Dalet, .Mem, .Shin, .Qof]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 72 ∧ verseTotal .Hebrew v1_40 = 3762 := ⟨rfl, rfl⟩

/-- 2 Kings 16:12 (Pym 52, 2180). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Yod, .Resh, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 52 ∧ verseTotal .Hebrew v1_41 = 2180 := ⟨rfl, rfl⟩

/-- 2 Kings 16:13 (Pym 56, 4668). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Nun, .Het, .Tav, .Vav],
    [.Vav, .Yod, .Samekh, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Samekh, .Kaf, .Vav],
    [.Vav, .Yod, .Zayin, .Resh, .Qof],
    [.Alef, .Tav],
    [.Dalet, .MemFinal],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 56 ∧ verseTotal .Hebrew v1_42 = 4668 := ⟨rfl, rfl⟩

/-- 2 Kings 16:14 (Pym 82, 5451). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Mem, .Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Mem, .Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Tsadi, .Pe, .Vav, .Nun, .He]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 82 ∧ verseTotal .Hebrew v1_43 = 5451 := ⟨rfl, rfl⟩

/-- 2 Kings 16:15 (Pym 153, 10506). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Alef, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Qof, .Tet, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Nun, .Het, .Tav],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Nun, .Het, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Nun, .Het, .Tav, .MemFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .MemFinal],
    [.Zayin, .Bet, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .Zayin, .Resh, .Qof],
    [.Vav, .Mem, .Zayin, .Bet, .Het],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .Qof, .Resh]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 153 ∧ verseTotal .Hebrew v1_44 = 10506 := ⟨rfl, rfl⟩

/-- 2 Kings 16:16 (Pym 29, 1471). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 29 ∧ verseTotal .Hebrew v1_45 = 1471 := ⟨rfl, rfl⟩

/-- 2 Kings 16:17 (Pym 93, 8253). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tsadi, .TsadiFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Zayin],
    [.Alef, .Tav],
    [.He, .Mem, .Samekh, .Gimel, .Resh, .Vav, .Tav],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.He, .Vav, .Resh, .Dalet],
    [.Mem, .Ayin, .Lamed],
    [.He, .Bet, .Qof, .Resh],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Resh, .Tsadi, .Pe, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 93 ∧ verseTotal .Hebrew v1_46 = 8253 := ⟨rfl, rfl⟩

/-- 2 Kings 16:18 (Pym 60, 4224). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Samekh, .KafFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Bet, .Vav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.He, .Samekh, .Bet],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 60 ∧ verseTotal .Hebrew v1_47 = 4224 := ⟨rfl, rfl⟩

/-- 2 Kings 16:19 (Pym 52, 3204). -/
def v1_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Het, .Zayin],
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
theorem v1_48_pair : verseCount .Hebrew v1_48 = 52 ∧ verseTotal .Hebrew v1_48 = 3204 := ⟨rfl, rfl⟩

/-- 2 Kings 16:20 (Pym 53, 3150). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Het, .Zayin],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 53 ∧ verseTotal .Hebrew v1_49 = 3150 := ⟨rfl, rfl⟩

/-- 2 Kings 17:1 (Pym 56, 5211). -/
def v1_50 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Alef, .Het, .Zayin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Shin, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 56 ∧ verseTotal .Hebrew v1_50 = 5211 := ⟨rfl, rfl⟩

/-- 2 Kings 17:2 (Pym 41, 2519). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Qof],
    [.Lamed, .Alef],
    [.Kaf, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 41 ∧ verseTotal .Hebrew v1_51 = 2519 := ⟨rfl, rfl⟩

/-- 2 Kings 17:3 (Pym 44, 2480). -/
def v1_52 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .He],
    [.Shin, .Lamed, .Mem, .Nun, .Alef, .Samekh, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.He, .Vav, .Shin, .Ayin],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Vav],
    [.Mem, .Nun, .Het, .He]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 44 ∧ verseTotal .Hebrew v1_52 = 2480 := ⟨rfl, rfl⟩

/-- 2 Kings 17:4 (Pym 99, 6619). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Bet, .He, .Vav, .Shin, .Ayin],
    [.Qof, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Samekh, .Vav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Ayin, .Lamed, .He],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Kaf, .Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Tsadi, .Resh, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Bet, .Yod, .Tav],
    [.Kaf, .Lamed, .Alef]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 99 ∧ verseTotal .Hebrew v1_53 = 6619 := ⟨rfl, rfl⟩

/-- 2 Kings 17:5 (Pym 42, 3224). -/
def v1_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 42 ∧ verseTotal .Hebrew v1_54 = 3224 := ⟨rfl, rfl⟩

/-- 2 Kings 17:6 (Pym 80, 7201). -/
def v1_55 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod, .Tav],
    [.Lamed, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Kaf, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Vav, .Resh, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Het, .Lamed, .Het],
    [.Vav, .Bet, .Het, .Bet, .Vav, .Resh],
    [.Nun, .He, .Resh],
    [.Gimel, .Vav, .Zayin, .NunFinal],
    [.Vav, .Ayin, .Resh, .Yod],
    [.Mem, .Dalet, .Yod]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 80 ∧ verseTotal .Hebrew v1_55 = 7201 := ⟨rfl, rfl⟩

/-- 2 Kings 17:7 (Pym 80, 4402). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.He, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 80 ∧ verseTotal .Hebrew v1_56 = 4402 := ⟨rfl, rfl⟩

/-- 2 Kings 17:8 (Pym 55, 4007). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Het, .Qof, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 55 ∧ verseTotal .Hebrew v1_57 = 4007 := ⟨rfl, rfl⟩

/-- 2 Kings 17:9 (Pym 78, 3962). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Pe, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Mem, .Vav, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Mem, .Mem, .Gimel, .Dalet, .Lamed],
    [.Nun, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Tsadi, .Resh]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 78 ∧ verseTotal .Hebrew v1_58 = 3962 := ⟨rfl, rfl⟩

/-- 2 Kings 17:10 (Pym 43, 2923). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Bet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Tsadi, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Ayin, .He],
    [.Gimel, .Bet, .He, .He],
    [.Vav, .Tav, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Ayin, .Nun, .NunFinal]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 43 ∧ verseTotal .Hebrew v1_59 = 2923 := ⟨rfl, rfl⟩

/-- 2 Kings 17:11 (Pym 63, 3635). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tet, .Resh, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Bet, .Mem, .Vav, .Tav],
    [.Kaf, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 63 ∧ verseTotal .Hebrew v1_60 = 3635 := ⟨rfl, rfl⟩

/-- 2 Kings 17:12 (Pym 40, 2495). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.He, .Gimel, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 40 ∧ verseTotal .Hebrew v1_61 = 2495 := ⟨rfl, rfl⟩

/-- 2 Kings 17:13 (Pym 122, 7915). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Zayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Bet, .Vav],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Het, .Qof, .Vav, .Tav, .Yod],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 122 ∧ verseTotal .Hebrew v1_62 = 7915 := ⟨rfl, rfl⟩

/-- 2 Kings 17:14 (Pym 49, 3248). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Pe, .MemFinal],
    [.Kaf, .Ayin, .Resh, .PeFinal],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 49 ∧ verseTotal .Hebrew v1_63 = 3248 := ⟨rfl, rfl⟩

/-- 2 Kings 17:15 (Pym 114, 9257). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Het, .Qof, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Dalet, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Yod, .Dalet],
    [.Bet, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .He, .Bet, .Lamed],
    [.Vav, .Yod, .He, .Bet, .Lamed, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .He, .MemFinal]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 114 ∧ verseTotal .Hebrew v1_64 = 9257 := ⟨rfl, rfl⟩

/-- 2 Kings 17:16 (Pym 85, 5168). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Samekh, .Kaf, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 85 ∧ verseTotal .Hebrew v1_65 = 5168 := ⟨rfl, rfl⟩

/-- 2 Kings 17:17 (Pym 75, 5019). -/
def v1_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Vav, .Yod, .Qof, .Samekh, .Mem, .Vav],
    [.Qof, .Samekh, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Het, .Shin, .Vav],
    [.Vav, .Yod, .Tav, .Mem, .Kaf, .Resh, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Vav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 75 ∧ verseTotal .Hebrew v1_66 = 5019 := ⟨rfl, rfl⟩

/-- 2 Kings 17:18 (Pym 51, 3028). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Alef, .Nun, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Samekh, .Resh, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Resh, .Qof],
    [.Shin, .Bet, .Tet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 51 ∧ verseTotal .Hebrew v1_67 = 3028 := ⟨rfl, rfl⟩

/-- 2 Kings 17:19 (Pym 49, 3704). -/
def v1_68 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Het, .Qof, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 49 ∧ verseTotal .Hebrew v1_68 = 3704 := ⟨rfl, rfl⟩

/-- 2 Kings 17:20 (Pym 53, 3287). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .Samekh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Nun, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Samekh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 53 ∧ verseTotal .Hebrew v1_69 = 3287 := ⟨rfl, rfl⟩

/-- 2 Kings 17:21 (Pym 79, 4185). -/
def v1_70 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Resh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Vav, .Yod, .Dalet, .Alef],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Het, .Tet, .Yod, .Alef, .MemFinal],
    [.Het, .Tet, .Alef, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 79 ∧ verseTotal .Hebrew v1_70 = 4185 := ⟨rfl, rfl⟩

/-- 2 Kings 17:22 (Pym 41, 2781). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 41 ∧ verseTotal .Hebrew v1_71 = 2781 := ⟨rfl, rfl⟩

/-- 2 Kings 17:23 (Pym 82, 4952). -/
def v1_72 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Samekh, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Vav],
    [.Alef, .Shin, .Vav, .Resh, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 82 ∧ verseTotal .Hebrew v1_72 = 4952 := ⟨rfl, rfl⟩

/-- 2 Kings 17:24 (Pym 84, 6923). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Mem, .Bet, .Bet, .Lamed],
    [.Vav, .Mem, .Kaf, .Vav, .Tav, .He],
    [.Vav, .Mem, .Ayin, .Vav, .Alef],
    [.Vav, .Mem, .Het, .Mem, .Tav],
    [.Vav, .Samekh, .Pe, .Resh, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Ayin, .Resh, .Yod, .He]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 84 ∧ verseTotal .Hebrew v1_73 = 6923 := ⟨rfl, rfl⟩

/-- 2 Kings 17:25 (Pym 60, 4420). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Tav, .Het, .Lamed, .Tav],
    [.Shin, .Bet, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Resh, .Gimel, .Yod, .MemFinal],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 60 ∧ verseTotal .Hebrew v1_74 = 4420 := ⟨rfl, rfl⟩

/-- 2 Kings 17:26 (Pym 121, 9494). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .Yod, .Tav],
    [.Vav, .Tav, .Vav, .Shin, .Bet],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .He, .Nun, .MemFinal],
    [.Mem, .Mem, .Yod, .Tav, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 121 ∧ verseTotal .Hebrew v1_75 = 9494 := ⟨rfl, rfl⟩

/-- 2 Kings 17:27 (Pym 75, 5112). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Yod, .Kaf, .Vav],
    [.Shin, .Mem, .He],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .Yod, .Tav, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 75 ∧ verseTotal .Hebrew v1_76 = 5112 := ⟨rfl, rfl⟩

/-- 2 Kings 17:28 (Pym 62, 3554). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .Vav],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Vav, .Resh, .He],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Yod, .KafFinal],
    [.Yod, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 62 ∧ verseTotal .Hebrew v1_77 = 3554 := ⟨rfl, rfl⟩

/-- 2 Kings 17:29 (Pym 72, 4639). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Gimel, .Vav, .Yod],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Yod, .Nun, .Yod, .Het, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.He, .Shin, .Mem, .Resh, .Nun, .Yod, .MemFinal],
    [.Gimel, .Vav, .Yod],
    [.Gimel, .Vav, .Yod],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 72 ∧ verseTotal .Hebrew v1_78 = 4639 := ⟨rfl, rfl⟩

/-- 2 Kings 17:30 (Pym 56, 5919). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Bet, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Kaf, .Vav, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Nun, .Resh, .Gimel, .Lamed],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Het, .Mem, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Yod, .Mem, .Alef]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 56 ∧ verseTotal .Hebrew v1_79 = 5919 := ⟨rfl, rfl⟩

/-- 2 Kings 17:31 (Pym 64, 4902). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Vav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Nun, .Bet, .Het, .Zayin],
    [.Vav, .Alef, .Tav],
    [.Tav, .Resh, .Tav, .Qof],
    [.Vav, .He, .Samekh, .Pe, .Resh, .Vav, .Yod, .MemFinal],
    [.Shin, .Resh, .Pe, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Lamed, .Alef, .Dalet, .Resh, .Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Nun, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 64 ∧ verseTotal .Hebrew v1_80 = 4902 := ⟨rfl, rfl⟩

/-- 2 Kings 17:32 (Pym 59, 3800). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Yod, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Qof, .Tsadi, .Vav, .Tav, .MemFinal],
    [.Kaf, .He, .Nun, .Yod],
    [.Bet, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 59 ∧ verseTotal .Hebrew v1_81 = 3800 := ⟨rfl, rfl⟩

/-- 2 Kings 17:33 (Pym 54, 3233). -/
def v1_82 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Vav],
    [.Yod, .Resh, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.He, .Yod, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .MemFinal]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 54 ∧ verseTotal .Hebrew v1_82 = 3233 := ⟨rfl, rfl⟩

/-- 2 Kings 17:34 (Pym 109, 7906). -/
def v1_83 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Yod, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Yod, .Nun, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Kaf, .Het, .Qof, .Tav, .MemFinal],
    [.Vav, .Kaf, .Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.Vav, .Kaf, .Tav, .Vav, .Resh, .He],
    [.Vav, .Kaf, .Mem, .Tsadi, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Shin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 109 ∧ verseTotal .Hebrew v1_83 = 7906 := ⟨rfl, rfl⟩

/-- 2 Kings 17:35 (Pym 74, 5457). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .Tsadi, .Vav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Zayin, .Bet, .Het, .Vav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 74 ∧ verseTotal .Hebrew v1_84 = 5457 := ⟨rfl, rfl⟩

/-- 2 Kings 17:36 (Pym 73, 5376). -/
def v1_85 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Alef, .Tav, .Vav],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Vav],
    [.Tav, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Vav, .Lamed, .Vav],
    [.Tav, .Zayin, .Bet, .Het, .Vav]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 73 ∧ verseTotal .Hebrew v1_85 = 5376 := ⟨rfl, rfl⟩

/-- 2 Kings 17:37 (Pym 75, 6204). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Vav, .Resh, .He],
    [.Vav, .He, .Mem, .Tsadi, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Tav, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 75 ∧ verseTotal .Hebrew v1_86 = 6204 := ⟨rfl, rfl⟩

/-- 2 Kings 17:38 (Pym 42, 3979). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Het, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 42 ∧ verseTotal .Hebrew v1_87 = 3979 := ⟨rfl, rfl⟩

/-- 2 Kings 17:39 (Pym 44, 2027). -/
def v1_88 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 44 ∧ verseTotal .Hebrew v1_88 = 2027 := ⟨rfl, rfl⟩

/-- 2 Kings 17:40 (Pym 29, 2040). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.He, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 29 ∧ verseTotal .Hebrew v1_89 = 2040 := ⟨rfl, rfl⟩

/-- 2 Kings 17:41 (Pym 85, 3901). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Yod, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Pe, .Samekh, .Yod, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Yod, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.He, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 85 ∧ verseTotal .Hebrew v1_90 = 3901 := ⟨rfl, rfl⟩

/-- 2 Kings 18:1 (Pym 50, 2951). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin],
    [.Lamed, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Zayin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 50 ∧ verseTotal .Hebrew v1_91 = 2951 := ⟨rfl, rfl⟩

/-- 2 Kings 18:2 (Pym 61, 4984). -/
def v1_92 : VerseOf .Hebrew := [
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
    [.Alef, .Bet, .Yod],
    [.Bet, .Tav],
    [.Zayin, .Kaf, .Resh, .Yod, .He]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 61 ∧ verseTotal .Hebrew v1_92 = 4984 := ⟨rfl, rfl⟩

/-- 2 Kings 18:3 (Pym 33, 2048). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 33 ∧ verseTotal .Hebrew v1_93 = 2048 := ⟨rfl, rfl⟩

/-- 2 Kings 18:4 (Pym 101, 9777). -/
def v1_94 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.He, .Samekh, .Yod, .Resh],
    [.Alef, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Vav, .Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Bet, .Tav],
    [.Vav, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .He],
    [.Vav, .Kaf, .Tav, .Tav],
    [.Nun, .Het, .Shin],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .He],
    [.Kaf, .Yod],
    [.Ayin, .Dalet],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Nun, .Het, .Shin, .Tav, .NunFinal]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 101 ∧ verseTotal .Hebrew v1_94 = 9777 := ⟨rfl, rfl⟩

/-- 2 Kings 18:5 (Pym 56, 1873). -/
def v1_95 : VerseOf .Hebrew := [
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tet, .Het],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Mem, .He, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 56 ∧ verseTotal .Hebrew v1_95 = 1873 := ⟨rfl, rfl⟩

/-- 2 Kings 18:6 (Pym 46, 3188). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Qof],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 46 ∧ verseTotal .Hebrew v1_96 = 3188 := ⟨rfl, rfl⟩

/-- 2 Kings 18:7 (Pym 45, 2170). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Yod, .Shin, .Kaf, .Yod, .Lamed],
    [.Vav, .Yod, .Mem, .Resh, .Dalet],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 45 ∧ verseTotal .Hebrew v1_97 = 2170 := ⟨rfl, rfl⟩

/-- 2 Kings 18:8 (Pym 48, 3121). -/
def v1_98 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Zayin, .He],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .Yod, .He],
    [.Mem, .Mem, .Gimel, .Dalet, .Lamed],
    [.Nun, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Tsadi, .Resh]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 48 ∧ verseTotal .Hebrew v1_98 = 3121 := ⟨rfl, rfl⟩

/-- 2 Kings 18:9 (Pym 89, 6144). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.He, .Yod, .Alef],
    [.He, .Shin, .Nun, .He],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Lamed, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .He],
    [.Shin, .Lamed, .Mem, .Nun, .Alef, .Samekh, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 89 ∧ verseTotal .Hebrew v1_99 = 6144 := ⟨rfl, rfl⟩

/-- 2 Kings 18:10 (Pym 61, 6135). -/
def v1_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He],
    [.Mem, .Qof, .Tsadi, .He],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Shin],
    [.Lamed, .Het, .Zayin, .Qof, .Yod, .He],
    [.He, .Yod, .Alef],
    [.Shin, .Nun, .Tav],
    [.Tav, .Shin, .Ayin],
    [.Lamed, .He, .Vav, .Shin, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 61 ∧ verseTotal .Hebrew v1_100 = 6135 := ⟨rfl, rfl⟩

/-- 2 Kings 18:11 (Pym 52, 3147). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Vav, .Resh, .He],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Bet, .Het, .Lamed, .Het],
    [.Vav, .Bet, .Het, .Bet, .Vav, .Resh],
    [.Nun, .He, .Resh],
    [.Gimel, .Vav, .Zayin, .NunFinal],
    [.Vav, .Ayin, .Resh, .Yod],
    [.Mem, .Dalet, .Yod]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 52 ∧ verseTotal .Hebrew v1_101 = 3147 := ⟨rfl, rfl⟩

/-- 2 Kings 18:12 (Pym 71, 4982). -/
def v1_102 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Vav]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 71 ∧ verseTotal .Hebrew v1_102 = 4982 := ⟨rfl, rfl⟩

/-- 2 Kings 18:13 (Pym 62, 4492). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He],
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
theorem v1_103_pair : verseCount .Hebrew v1_103 = 62 ∧ verseTotal .Hebrew v1_103 = 4492 := ⟨rfl, rfl⟩

/-- 2 Kings 18:14 (Pym 113, 8638). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Zayin, .Qof, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Kaf, .Yod, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Shin, .Vav, .Bet],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Shin, .Alef],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 113 ∧ verseTotal .Hebrew v1_104 = 8638 := ⟨rfl, rfl⟩

/-- 2 Kings 18:15 (Pym 43, 3048). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Het, .Zayin, .Qof, .Yod, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 43 ∧ verseTotal .Hebrew v1_105 = 3048 := ⟨rfl, rfl⟩

/-- 2 Kings 18:16 (Pym 71, 5203). -/
def v1_106 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Qof, .Tsadi, .TsadiFinal],
    [.Het, .Zayin, .Qof, .Yod, .He],
    [.Alef, .Tav],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Mem, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Pe, .He],
    [.Het, .Zayin, .Qof, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 71 ∧ verseTotal .Hebrew v1_106 = 5203 := ⟨rfl, rfl⟩

/-- 2 Kings 18:17 (Pym 130, 9485). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.Tav, .Resh, .Tav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Bet],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Vav, .Alef, .Tav],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.Mem, .NunFinal],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Het, .Yod, .Lamed],
    [.Kaf, .Bet, .Dalet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Bet, .Tav, .Ayin, .Lamed, .Tav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Samekh, .Lamed, .Tav],
    [.Shin, .Dalet, .He],
    [.Kaf, .Vav, .Bet, .Samekh]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 130 ∧ verseTotal .Hebrew v1_107 = 9485 := ⟨rfl, rfl⟩

/-- 2 Kings 18:18 (Pym 68, 3266). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Shin, .Bet, .Nun, .He],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Vav, .Alef, .Het],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .PeFinal],
    [.He, .Mem, .Zayin, .Kaf, .Yod, .Resh]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 68 ∧ verseTotal .Hebrew v1_108 = 3266 := ⟨rfl, rfl⟩

/-- 2 Kings 18:19 (Pym 67, 3473). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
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
theorem v1_109_pair : verseCount .Hebrew v1_109 = 67 ∧ verseTotal .Hebrew v1_109 = 3473 := ⟨rfl, rfl⟩

/-- 2 Kings 18:20 (Pym 48, 3968). -/
def v1_110 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav],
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
theorem v1_110_pair : verseCount .Hebrew v1_110 = 48 ∧ verseTotal .Hebrew v1_110 = 3968 := ⟨rfl, rfl⟩

/-- 2 Kings 18:21 (Pym 91, 5515). -/
def v1_111 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Bet, .Tet, .Het, .Tav],
    [.Lamed, .KafFinal],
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
theorem v1_111_pair : verseCount .Hebrew v1_111 = 91 ∧ verseTotal .Hebrew v1_111 = 5515 := ⟨rfl, rfl⟩

/-- 2 Kings 18:22 (Pym 110, 6609). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh, .Vav, .NunFinal],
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
    [.Tav, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 110 ∧ verseTotal .Hebrew v1_112 = 6609 := ⟨rfl, rfl⟩

/-- 2 Kings 18:23 (Pym 64, 5326). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Tav, .Ayin, .Resh, .Bet],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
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
theorem v1_113_pair : verseCount .Hebrew v1_113 = 64 ∧ verseTotal .Hebrew v1_113 = 5326 := ⟨rfl, rfl⟩

/-- 2 Kings 18:24 (Pym 58, 4029). -/
def v1_114 : VerseOf .Hebrew := [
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
theorem v1_114_pair : verseCount .Hebrew v1_114 = 58 ∧ verseTotal .Hebrew v1_114 = 4029 := ⟨rfl, rfl⟩

/-- 2 Kings 18:25 (Pym 65, 4195). -/
def v1_115 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.He, .Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Shin, .Het, .Tav, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .He, .Shin, .Het, .Yod, .Tav, .He]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 65 ∧ verseTotal .Hebrew v1_115 = 4195 := ⟨rfl, rfl⟩

/-- 2 Kings 18:26 (Pym 99, 5429). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.Vav, .Shin, .Bet, .Nun, .He],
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
    [.Ayin, .Mem, .Nun, .Vav],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Tav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .He]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 99 ∧ verseTotal .Hebrew v1_116 = 5429 := ⟨rfl, rfl⟩

/-- 2 Kings 18:27 (Pym 105, 6549). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.He, .Ayin, .Lamed],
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
    [.He, .Het, .Mem, .He],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 105 ∧ verseTotal .Hebrew v1_117 = 6549 := ⟨rfl, rfl⟩

/-- 2 Kings 18:28 (Pym 62, 3511). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Resh, .Bet],
    [.Shin, .Qof, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Tav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 62 ∧ verseTotal .Hebrew v1_118 = 3511 := ⟨rfl, rfl⟩

/-- 2 Kings 18:29 (Pym 45, 1752). -/
def v1_119 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Yod, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet, .Vav]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 45 ∧ verseTotal .Hebrew v1_119 = 1752 := ⟨rfl, rfl⟩

/-- 2 Kings 18:30 (Pym 67, 3987). -/
def v1_120 : VerseOf .Hebrew := [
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
    [.Vav, .Lamed, .Alef],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 67 ∧ verseTotal .Hebrew v1_120 = 3987 := ⟨rfl, rfl⟩

/-- 2 Kings 18:31 (Pym 80, 6039). -/
def v1_121 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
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
theorem v1_121_pair : verseCount .Hebrew v1_121 = 80 ∧ verseTotal .Hebrew v1_121 = 6039 := ⟨rfl, rfl⟩

/-- 2 Kings 18:32 (Pym 115, 8472). -/
def v1_122 : VerseOf .Hebrew := [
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
    [.Vav, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Yod, .Tav],
    [.Yod, .Tsadi, .He, .Resh],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Vav, .Het, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Tav, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Samekh, .Yod, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Yod, .Lamed, .Nun, .Vav]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 115 ∧ verseTotal .Hebrew v1_122 = 8472 := ⟨rfl, rfl⟩

/-- 2 Kings 18:33 (Pym 37, 2041). -/
def v1_123 : VerseOf .Hebrew := [
    [.He, .He, .Tsadi, .Lamed],
    [.He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 37 ∧ verseTotal .Hebrew v1_123 = 2041 := ⟨rfl, rfl⟩

/-- 2 Kings 18:34 (Pym 53, 2703). -/
def v1_124 : VerseOf .Hebrew := [
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Het, .Mem, .Tav],
    [.Vav, .Alef, .Resh, .Pe, .Dalet],
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Samekh, .Pe, .Resh, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .Ayin],
    [.Vav, .Ayin, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Mem, .Yod, .Dalet, .Yod]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 53 ∧ verseTotal .Hebrew v1_124 = 2703 := ⟨rfl, rfl⟩

/-- 2 Kings 18:35 (Pym 55, 3535). -/
def v1_125 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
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
theorem v1_125_pair : verseCount .Hebrew v1_125 = 55 ∧ verseTotal .Hebrew v1_125 = 3535 := ⟨rfl, rfl⟩

/-- 2 Kings 18:36 (Pym 46, 2936). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Resh, .Yod, .Shin, .Vav],
    [.He, .Ayin, .MemFinal],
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
theorem v1_126_pair : verseCount .Hebrew v1_126 = 46 ∧ verseTotal .Hebrew v1_126 = 2936 := ⟨rfl, rfl⟩

/-- 2 Kings 18:37 (Pym 85, 4143). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Shin, .Bet, .Nun, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Vav, .Alef, .Het],
    [.Bet, .NunFinal],
    [.Alef, .Samekh, .PeFinal],
    [.He, .Mem, .Zayin, .Kaf, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Qof, .Resh, .Vav, .Ayin, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Bet],
    [.Shin, .Qof, .He]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 85 ∧ verseTotal .Hebrew v1_127 = 4143 := ⟨rfl, rfl⟩

/-- 2 Kings 19:1 (Pym 49, 2859). -/
def v1_128 : VerseOf .Hebrew := [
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
theorem v1_128_pair : verseCount .Hebrew v1_128 = 49 ∧ verseTotal .Hebrew v1_128 = 2859 := ⟨rfl, rfl⟩

/-- 2 Kings 19:2 (Pym 74, 5083). -/
def v1_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Shin, .Bet, .Nun, .Alef],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Tav, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Bet, .Shin, .Qof, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav, .TsadiFinal]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 74 ∧ verseTotal .Hebrew v1_129 = 5083 := ⟨rfl, rfl⟩

/-- 2 Kings 19:3 (Pym 70, 2659). -/
def v1_130 : VerseOf .Hebrew := [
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
theorem v1_130_pair : verseCount .Hebrew v1_130 = 70 ∧ verseTotal .Hebrew v1_130 = 2659 := ⟨rfl, rfl⟩

/-- 2 Kings 19:4 (Pym 111, 7539). -/
def v1_131 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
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
theorem v1_131_pair : verseCount .Hebrew v1_131 = 111 ∧ verseTotal .Hebrew v1_131 = 7539 := ⟨rfl, rfl⟩

/-- 2 Kings 19:5 (Pym 27, 774). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 27 ∧ verseTotal .Hebrew v1_132 = 774 := ⟨rfl, rfl⟩

/-- 2 Kings 19:6 (Pym 83, 6229). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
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
    [.Alef, .Tav, .Yod]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 83 ∧ verseTotal .Hebrew v1_133 = 6229 := ⟨rfl, rfl⟩

/-- 2 Kings 19:7 (Pym 45, 3357). -/
def v1_134 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Vav],
    [.Resh, .Vav, .Het],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Shin, .Mem, .Vav, .Ayin, .He],
    [.Vav, .Shin, .Bet],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 45 ∧ verseTotal .Hebrew v1_134 = 3357 := ⟨rfl, rfl⟩

/-- 2 Kings 19:8 (Pym 48, 3435). -/
def v1_135 : VerseOf .Hebrew := [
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
theorem v1_135_pair : verseCount .Hebrew v1_135 = 48 ∧ verseTotal .Hebrew v1_135 = 3435 := ⟨rfl, rfl⟩

/-- 2 Kings 19:9 (Pym 63, 3800). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Tav, .Resh, .He, .Qof, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Vav, .Shin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 63 ∧ verseTotal .Hebrew v1_136 = 3800 := ⟨rfl, rfl⟩

/-- 2 Kings 19:10 (Pym 76, 5043). -/
def v1_137 : VerseOf .Hebrew := [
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
    [.Bet, .Tet, .Het],
    [.Bet, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 76 ∧ verseTotal .Hebrew v1_137 = 5043 := ⟨rfl, rfl⟩

/-- 2 Kings 19:11 (Pym 50, 5258). -/
def v1_138 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Tav, .He],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Tav],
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
theorem v1_138_pair : verseCount .Hebrew v1_138 = 50 ∧ verseTotal .Hebrew v1_138 = 5258 := ⟨rfl, rfl⟩

/-- 2 Kings 19:12 (Pym 62, 5465). -/
def v1_139 : VerseOf .Hebrew := [
    [.He, .He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Het, .Tav, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Gimel, .Vav, .Zayin, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Resh, .NunFinal],
    [.Vav, .Resh, .Tsadi, .PeFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Dalet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Lamed, .Alef, .Shin, .Resh]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 62 ∧ verseTotal .Hebrew v1_139 = 5465 := ⟨rfl, rfl⟩

/-- 2 Kings 19:13 (Pym 38, 1950). -/
def v1_140 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Vav],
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
theorem v1_140_pair : verseCount .Hebrew v1_140 = 38 ∧ verseTotal .Hebrew v1_140 = 1950 := ⟨rfl, rfl⟩

/-- 2 Kings 19:14 (Pym 66, 3106). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Pe, .Resh, .Shin, .He, .Vav],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 66 ∧ verseTotal .Hebrew v1_141 = 3106 := ⟨rfl, rfl⟩

/-- 2 Kings 19:15 (Pym 97, 6509). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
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
theorem v1_142_pair : verseCount .Hebrew v1_142 = 97 ∧ verseTotal .Hebrew v1_142 = 6509 := ⟨rfl, rfl⟩

/-- 2 Kings 19:16 (Pym 65, 3755). -/
def v1_143 : VerseOf .Hebrew := [
    [.He, .Tet, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Pe, .Qof, .Het],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Lamed, .Het, .Resh, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Yod]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 65 ∧ verseTotal .Hebrew v1_143 = 3755 := ⟨rfl, rfl⟩

/-- 2 Kings 19:17 (Pym 36, 2198). -/
def v1_144 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Het, .Resh, .Yod, .Bet, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 36 ∧ verseTotal .Hebrew v1_144 = 2198 := ⟨rfl, rfl⟩

/-- 2 Kings 19:18 (Pym 55, 2347). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .Vav],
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
theorem v1_145_pair : verseCount .Hebrew v1_145 = 55 ∧ verseTotal .Hebrew v1_145 = 2347 := ⟨rfl, rfl⟩

/-- 2 Kings 19:19 (Pym 62, 2749). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav],
    [.Nun, .Alef],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .KafFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 62 ∧ verseTotal .Hebrew v1_146 = 2749 := ⟨rfl, rfl⟩

/-- 2 Kings 19:20 (Pym 78, 5516). -/
def v1_147 : VerseOf .Hebrew := [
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
    [.Samekh, .Nun, .Het, .Resh, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 78 ∧ verseTotal .Hebrew v1_147 = 5516 := ⟨rfl, rfl⟩

/-- 2 Kings 19:21 (Pym 63, 4558). -/
def v1_148 : VerseOf .Hebrew := [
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
theorem v1_148_pair : verseCount .Hebrew v1_148 = 63 ∧ verseTotal .Hebrew v1_148 = 4558 := ⟨rfl, rfl⟩

/-- 2 Kings 19:22 (Pym 51, 4789). -/
def v1_149 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Het, .Resh, .Pe, .Tav],
    [.Vav, .Gimel, .Dalet, .Pe, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Yod],
    [.He, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Vav, .Tav, .Shin, .Alef],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 51 ∧ verseTotal .Hebrew v1_149 = 4789 := ⟨rfl, rfl⟩

/-- 2 Kings 19:23 (Pym 101, 6982). -/
def v1_150 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .KafFinal],
    [.Het, .Resh, .Pe, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Kaf, .Bet],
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
    [.Mem, .Bet, .Het, .Vav, .Resh],
    [.Bet, .Resh, .Shin, .Yod, .Vav],
    [.Vav, .Alef, .Bet, .Vav, .Alef, .He],
    [.Mem, .Lamed, .Vav, .NunFinal],
    [.Qof, .Tsadi, .He],
    [.Yod, .Ayin, .Resh],
    [.Kaf, .Resh, .Mem, .Lamed, .Vav]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 101 ∧ verseTotal .Hebrew v1_150 = 6982 := ⟨rfl, rfl⟩

/-- 2 Kings 19:24 (Pym 42, 3370). -/
def v1_151 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Qof, .Resh, .Tav, .Yod],
    [.Vav, .Shin, .Tav, .Yod, .Tav, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Bet],
    [.Bet, .Kaf, .PeFinal],
    [.Pe, .Ayin, .Mem, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Alef, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Resh]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 42 ∧ verseTotal .Hebrew v1_151 = 3370 := ⟨rfl, rfl⟩

/-- 2 Kings 19:25 (Pym 72, 6782). -/
def v1_152 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Lamed, .Mem, .Resh, .Het, .Vav, .Qof],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Mem, .Yod, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Resh, .Tav, .Yod, .He],
    [.Ayin, .Tav, .He],
    [.He, .Bet, .Yod, .Alef, .Tav, .Yod, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .He, .Shin, .Vav, .Tav],
    [.Gimel, .Lamed, .Yod, .MemFinal],
    [.Nun, .Tsadi, .Yod, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 72 ∧ verseTotal .Hebrew v1_152 = 6782 := ⟨rfl, rfl⟩

/-- 2 Kings 19:26 (Pym 57, 4288). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Yod, .He, .NunFinal],
    [.Qof, .Tsadi, .Resh, .Yod],
    [.Yod, .Dalet],
    [.Het, .Tav, .Vav],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.He, .Yod, .Vav],
    [.Ayin, .Shin, .Bet],
    [.Shin, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Qof],
    [.Dalet, .Shin, .Alef],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Gimel, .Gimel, .Vav, .Tav],
    [.Vav, .Shin, .Dalet, .Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Qof, .Mem, .He]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 57 ∧ verseTotal .Hebrew v1_153 = 4288 := ⟨rfl, rfl⟩

/-- 2 Kings 19:27 (Pym 31, 2851). -/
def v1_154 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .KafFinal],
    [.Vav, .Tsadi, .Alef, .Tav, .KafFinal],
    [.Vav, .Bet, .Alef, .KafFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Resh, .Gimel, .Zayin, .KafFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 31 ∧ verseTotal .Hebrew v1_154 = 2851 := ⟨rfl, rfl⟩

/-- 2 Kings 19:28 (Pym 68, 5444). -/
def v1_155 : VerseOf .Hebrew := [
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
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Tav],
    [.Bet, .He]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 68 ∧ verseTotal .Hebrew v1_155 = 5444 := ⟨rfl, rfl⟩

/-- 2 Kings 19:29 (Pym 75, 5508). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Lamed, .KafFinal],
    [.He, .Alef, .Vav, .Tav],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.He, .Shin, .Nun, .He],
    [.Samekh, .Pe, .Yod, .Het],
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Samekh, .Het, .Yod, .Shin],
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod, .Tav],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Qof, .Tsadi, .Resh, .Vav],
    [.Vav, .Nun, .Tet, .Ayin, .Vav],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 75 ∧ verseTotal .Hebrew v1_156 = 5508 := ⟨rfl, rfl⟩

/-- 2 Kings 19:30 (Pym 43, 3423). -/
def v1_157 : VerseOf .Hebrew := [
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
theorem v1_157_pair : verseCount .Hebrew v1_157 = 43 ∧ verseTotal .Hebrew v1_157 = 3423 := ⟨rfl, rfl⟩

/-- 2 Kings 19:31 (Pym 45, 4359). -/
def v1_158 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .Tsadi, .Alef],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Vav, .Pe, .Lamed, .Yod, .Tet, .He],
    [.Mem, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Qof, .Nun, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Zayin, .Alef, .Tav]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 45 ∧ verseTotal .Hebrew v1_158 = 4359 := ⟨rfl, rfl⟩

/-- 2 Kings 19:32 (Pym 74, 3515). -/
def v1_159 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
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
theorem v1_159_pair : verseCount .Hebrew v1_159 = 74 ∧ verseTotal .Hebrew v1_159 = 3515 := ⟨rfl, rfl⟩

/-- 2 Kings 19:33 (Pym 39, 1961). -/
def v1_160 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef],
    [.Bet, .He],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 39 ∧ verseTotal .Hebrew v1_160 = 1961 := ⟨rfl, rfl⟩

/-- 2 Kings 19:34 (Pym 40, 2126). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Nun, .Vav, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Lamed, .Mem, .Ayin, .Nun, .Yod],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 40 ∧ verseTotal .Hebrew v1_161 = 2126 := ⟨rfl, rfl⟩

/-- 2 Kings 19:35 (Pym 81, 3634). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .KafFinal],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Alef, .Shin, .Vav, .Resh],
    [.Mem, .Alef, .He],
    [.Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Pe, .Gimel, .Resh, .Yod, .MemFinal],
    [.Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 81 ∧ verseTotal .Hebrew v1_162 = 3634 := ⟨rfl, rfl⟩

/-- 2 Kings 19:36 (Pym 35, 1898). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Samekh, .Nun, .Het, .Resh, .Yod, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Nun, .Yod, .Nun, .Vav, .He]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 35 ∧ verseTotal .Hebrew v1_163 = 1898 := ⟨rfl, rfl⟩

/-- 2 Kings 19:37 (Pym 81, 5145). -/
def v1_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Vav, .Alef],
    [.Mem, .Shin, .Tav, .Het, .Vav, .He],
    [.Bet, .Yod, .Tav],
    [.Nun, .Samekh, .Resh, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Vav, .Alef, .Dalet, .Resh, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Resh, .Alef, .Tsadi, .Resh],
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
theorem v1_164_pair : verseCount .Hebrew v1_164 = 81 ∧ verseTotal .Hebrew v1_164 = 5145 := ⟨rfl, rfl⟩

/-- 2 Kings 20:1 (Pym 85, 4021). -/
def v1_165 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Het, .Lamed, .He],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Bet, .Alef],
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
theorem v1_165_pair : verseCount .Hebrew v1_165 = 85 ∧ verseTotal .Hebrew v1_165 = 4021 := ⟨rfl, rfl⟩

/-- 2 Kings 20:2 (Pym 32, 1855). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 32 ∧ verseTotal .Hebrew v1_166 = 1855 := ⟨rfl, rfl⟩

/-- 2 Kings 20:3 (Pym 74, 4406). -/
def v1_167 : VerseOf .Hebrew := [
    [.Alef, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Kaf, .Resh],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Alef, .Mem, .Tav],
    [.Vav, .Bet, .Lamed, .Bet, .Bet],
    [.Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Bet, .Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 74 ∧ verseTotal .Hebrew v1_167 = 4406 := ⟨rfl, rfl⟩

/-- 2 Kings 20:4 (Pym 44, 1915). -/
def v1_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Tav, .Yod, .Kaf, .Nun, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 44 ∧ verseTotal .Hebrew v1_168 = 1915 := ⟨rfl, rfl⟩

/-- 2 Kings 20:5 (Pym 97, 7503). -/
def v1_169 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Mem, .Yod],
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
    [.Resh, .Pe, .Alef],
    [.Lamed, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Tav, .Ayin, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 97 ∧ verseTotal .Hebrew v1_169 = 7503 := ⟨rfl, rfl⟩

/-- 2 Kings 20:6 (Pym 82, 5787). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Pe, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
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
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Mem, .Ayin, .Nun, .Yod],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 82 ∧ verseTotal .Hebrew v1_170 = 5787 := ⟨rfl, rfl⟩

/-- 2 Kings 20:7 (Pym 45, 2718). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Qof, .Het, .Vav],
    [.Dalet, .Bet, .Lamed, .Tav],
    [.Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Het, .Yod, .NunFinal],
    [.Vav, .Yod, .Het, .Yod]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 45 ∧ verseTotal .Hebrew v1_171 = 2718 := ⟨rfl, rfl⟩

/-- 2 Kings 20:8 (Pym 59, 3341). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Mem, .He],
    [.Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Pe, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Vav, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 59 ∧ verseTotal .Hebrew v1_172 = 3341 := ⟨rfl, rfl⟩

/-- 2 Kings 20:9 (Pym 76, 6130). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Zayin, .He],
    [.Lamed, .KafFinal],
    [.He, .Alef, .Vav, .Tav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.He, .Lamed, .KafFinal],
    [.He, .Tsadi, .Lamed],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 76 ∧ verseTotal .Hebrew v1_173 = 6130 := ⟨rfl, rfl⟩

/-- 2 Kings 20:10 (Pym 56, 4633). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Nun, .Qof, .Lamed],
    [.Lamed, .Tsadi, .Lamed],
    [.Lamed, .Nun, .Tet, .Vav, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Vav, .Bet],
    [.He, .Tsadi, .Lamed],
    [.Alef, .Het, .Resh, .Nun, .Yod, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 56 ∧ verseTotal .Hebrew v1_174 = 4633 := ⟨rfl, rfl⟩

/-- 2 Kings 20:11 (Pym 67, 5304). -/
def v1_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav],
    [.He, .Tsadi, .Lamed],
    [.Bet, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet, .He],
    [.Bet, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Het, .Zayin],
    [.Alef, .Het, .Resh, .Nun, .Yod, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 67 ∧ verseTotal .Hebrew v1_175 = 5304 := ⟨rfl, rfl⟩

/-- 2 Kings 20:12 (Pym 67, 2723). -/
def v1_176 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Shin, .Lamed, .Het],
    [.Bet, .Resh, .Alef, .Dalet, .KafFinal],
    [.Bet, .Lamed, .Alef, .Dalet, .NunFinal],
    [.Bet, .NunFinal],
    [.Bet, .Lamed, .Alef, .Dalet, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Kaf, .Yod],
    [.Het, .Lamed, .He],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 67 ∧ verseTotal .Hebrew v1_176 = 2723 := ⟨rfl, rfl⟩

/-- 2 Kings 20:13 (Pym 132, 10131). -/
def v1_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Nun, .Kaf, .Tav, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .NunFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Alef, .Vav, .Tsadi, .Resh, .Tav, .Yod, .Vav],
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
theorem v1_177_pair : verseCount .Hebrew v1_177 = 132 ∧ verseTotal .Hebrew v1_177 = 10131 := ⟨rfl, rfl⟩

/-- 2 Kings 20:14 (Pym 92, 3106). -/
def v1_178 : VerseOf .Hebrew := [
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
    [.Mem, .Bet, .Bet, .Lamed]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 92 ∧ verseTotal .Hebrew v1_178 = 3106 := ⟨rfl, rfl⟩

/-- 2 Kings 20:15 (Pym 66, 5067). -/
def v1_179 : VerseOf .Hebrew := [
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
    [.He, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Tsadi, .Resh, .Tav, .Yod]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 66 ∧ verseTotal .Hebrew v1_179 = 5067 := ⟨rfl, rfl⟩

/-- 2 Kings 20:16 (Pym 29, 1467). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 29 ∧ verseTotal .Hebrew v1_180 = 1467 := ⟨rfl, rfl⟩

/-- 2 Kings 20:17 (Pym 67, 4103). -/
def v1_181 : VerseOf .Hebrew := [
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
    [.Bet, .Bet, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Tav, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 67 ∧ verseTotal .Hebrew v1_181 = 4103 := ⟨rfl, rfl⟩

/-- 2 Kings 20:18 (Pym 48, 2503). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Vav, .Lamed, .Yod, .Dalet],
    [.Yod, .Qof, .Het],
    [.Vav, .He, .Yod, .Vav],
    [.Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 48 ∧ verseTotal .Hebrew v1_182 = 2503 := ⟨rfl, rfl⟩

/-- 2 Kings 20:19 (Pym 63, 3436). -/
def v1_183 : VerseOf .Hebrew := [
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
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Mem, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Yod, .Mem, .Yod]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 63 ∧ verseTotal .Hebrew v1_183 = 3436 := ⟨rfl, rfl⟩

/-- 2 Kings 20:20 (Pym 95, 6358). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Ayin, .Yod, .Resh, .He],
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
theorem v1_184_pair : verseCount .Hebrew v1_184 = 95 ∧ verseTotal .Hebrew v1_184 = 6358 := ⟨rfl, rfl⟩

/-- 2 Kings 20:21 (Pym 35, 2386). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 35 ∧ verseTotal .Hebrew v1_185 = 2386 := ⟨rfl, rfl⟩

/-- 2 Kings 21:1 (Pym 57, 4604). -/
def v1_186 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Het, .Pe, .Tsadi, .Yod],
    [.Bet, .He]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 57 ∧ verseTotal .Hebrew v1_186 = 4604 := ⟨rfl, rfl⟩

/-- 2 Kings 21:2 (Pym 51, 3622). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 51 ∧ verseTotal .Hebrew v1_187 = 3622 := ⟨rfl, rfl⟩

/-- 2 Kings 21:3 (Pym 96, 6910). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Bet, .Dalet],
    [.Het, .Zayin, .Qof, .Yod, .He, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Tav],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Shin, .Resh, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 96 ∧ verseTotal .Hebrew v1_188 = 6910 := ⟨rfl, rfl⟩

/-- 2 Kings 21:4 (Pym 43, 3418). -/
def v1_189 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .He],
    [.Mem, .Zayin, .Bet, .Het, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 43 ∧ verseTotal .Hebrew v1_189 = 3418 := ⟨rfl, rfl⟩

/-- 2 Kings 21:5 (Pym 37, 2953). -/
def v1_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Tav, .Yod],
    [.Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 37 ∧ verseTotal .Hebrew v1_190 = 2953 := ⟨rfl, rfl⟩

/-- 2 Kings 21:6 (Pym 64, 3837). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Ayin, .Vav, .Nun, .NunFinal],
    [.Vav, .Nun, .Het, .Shin],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Bet],
    [.Vav, .Yod, .Dalet, .Ayin, .Nun, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 64 ∧ verseTotal .Hebrew v1_191 = 3837 := ⟨rfl, rfl⟩

/-- 2 Kings 21:7 (Pym 98, 8387). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Samekh, .Lamed],
    [.He, .Alef, .Shin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 98 ∧ verseTotal .Hebrew v1_192 = 8387 := ⟨rfl, rfl⟩

/-- 2 Kings 21:8 (Pym 91, 8052). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Samekh, .Yod, .PeFinal],
    [.Lamed, .He, .Nun, .Yod, .Dalet],
    [.Resh, .Gimel, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Resh, .Qof],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Mem, .Shin, .He]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 91 ∧ verseTotal .Hebrew v1_193 = 8052 := ⟨rfl, rfl⟩

/-- 2 Kings 21:9 (Pym 57, 4679). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Tav, .Ayin, .MemFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Mem, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 57 ∧ verseTotal .Hebrew v1_194 = 4679 := ⟨rfl, rfl⟩

/-- 2 Kings 21:10 (Pym 28, 745). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 28 ∧ verseTotal .Hebrew v1_195 = 745 := ⟨rfl, rfl⟩

/-- 2 Kings 21:11 (Pym 77, 5215). -/
def v1_196 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Tav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.He, .Resh, .Ayin],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Het, .Tet, .Alef],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .Vav]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 77 ∧ verseTotal .Hebrew v1_196 = 5215 := ⟨rfl, rfl⟩

/-- 2 Kings 21:12 (Pym 69, 4480). -/
def v1_197 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod, .Vav],
    [.Tav, .Tsadi, .Lamed, .Nun, .He],
    [.Shin, .Tav, .Yod],
    [.Alef, .Zayin, .Nun, .Yod, .Vav]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 69 ∧ verseTotal .Hebrew v1_197 = 4480 := ⟨rfl, rfl⟩

/-- 2 Kings 21:13 (Pym 80, 7363). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tet, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Vav],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Qof, .Lamed, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Mem, .Het, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Mem, .Het, .He],
    [.Alef, .Tav],
    [.He, .Tsadi, .Lamed, .Het, .Tav],
    [.Mem, .Het, .He],
    [.Vav, .He, .Pe, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 80 ∧ verseTotal .Hebrew v1_198 = 7363 := ⟨rfl, rfl⟩

/-- 2 Kings 21:14 (Pym 55, 4230). -/
def v1_199 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tet, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Yod],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Zayin],
    [.Vav, .Lamed, .Mem, .Shin, .Samekh, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 55 ∧ verseTotal .Hebrew v1_199 = 4230 := ⟨rfl, rfl⟩

/-- 2 Kings 21:15 (Pym 67, 4299). -/
def v1_200 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Mem, .Kaf, .Ayin, .Samekh, .Yod, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 67 ∧ verseTotal .Hebrew v1_200 = 4299 := ⟨rfl, rfl⟩

/-- 2 Kings 21:16 (Pym 84, 5852). -/
def v1_201 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Shin, .Pe, .KafFinal],
    [.Mem, .Nun, .Shin, .He],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Pe, .He],
    [.Lamed, .Pe, .He],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 84 ∧ verseTotal .Hebrew v1_201 = 5852 := ⟨rfl, rfl⟩

/-- 2 Kings 21:17 (Pym 68, 4588). -/
def v1_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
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
theorem v1_202_pair : verseCount .Hebrew v1_202 = 68 ∧ verseTotal .Hebrew v1_202 = 4588 := ⟨rfl, rfl⟩

/-- 2 Kings 21:18 (Pym 51, 3271). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Mem, .Nun, .Shin, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Gimel, .NunFinal],
    [.Bet, .Yod, .Tav, .Vav],
    [.Bet, .Gimel, .NunFinal],
    [.Ayin, .Zayin, .Alef],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 51 ∧ verseTotal .Hebrew v1_203 = 3271 := ⟨rfl, rfl⟩

/-- 2 Kings 21:19 (Pym 66, 5837). -/
def v1_204 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Mem, .Shin, .Lamed, .Mem, .Tav],
    [.Bet, .Tav],
    [.Het, .Resh, .Vav, .TsadiFinal],
    [.Mem, .NunFinal],
    [.Yod, .Tet, .Bet, .He]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 66 ∧ verseTotal .Hebrew v1_204 = 5837 := ⟨rfl, rfl⟩

/-- 2 Kings 21:20 (Pym 31, 2139). -/
def v1_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 31 ∧ verseTotal .Hebrew v1_205 = 2139 := ⟨rfl, rfl⟩

/-- 2 Kings 21:21 (Pym 53, 2934). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 53 ∧ verseTotal .Hebrew v1_206 = 2934 := ⟨rfl, rfl⟩

/-- 2 Kings 21:22 (Pym 34, 1331). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 34 ∧ verseTotal .Hebrew v1_207 = 1331 := ⟨rfl, rfl⟩

/-- 2 Kings 21:23 (Pym 35, 2309). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 35 ∧ verseTotal .Hebrew v1_208 = 2309 := ⟨rfl, rfl⟩

/-- 2 Kings 21:24 (Pym 58, 3983). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Qof, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 58 ∧ verseTotal .Hebrew v1_209 = 3983 := ⟨rfl, rfl⟩

/-- 2 Kings 21:25 (Pym 53, 3285). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Mem, .Vav, .NunFinal],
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
theorem v1_210_pair : verseCount .Hebrew v1_210 = 53 ∧ verseTotal .Hebrew v1_210 = 3285 := ⟨rfl, rfl⟩

/-- 2 Kings 21:26 (Pym 39, 2888). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Qof, .Bet, .Resh, .Tav, .Vav],
    [.Bet, .Gimel, .NunFinal],
    [.Ayin, .Zayin, .Alef],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 39 ∧ verseTotal .Hebrew v1_211 = 2888 := ⟨rfl, rfl⟩

/-- 2 Kings 22:1 (Pym 65, 4915). -/
def v1_212 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Nun, .He],
    [.Shin, .Nun, .He],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Yod, .Dalet, .Yod, .Dalet, .He],
    [.Bet, .Tav],
    [.Ayin, .Dalet, .Yod, .He],
    [.Mem, .Bet, .Tsadi, .Qof, .Tav]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 65 ∧ verseTotal .Hebrew v1_212 = 4915 := ⟨rfl, rfl⟩

/-- 2 Kings 22:2 (Pym 49, 2234). -/
def v1_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Samekh, .Resh],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 49 ∧ verseTotal .Hebrew v1_213 = 2234 := ⟨rfl, rfl⟩

/-- 2 Kings 22:3 (Pym 67, 4784). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Pe, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Tsadi, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 67 ∧ verseTotal .Hebrew v1_214 = 4784 := ⟨rfl, rfl⟩

/-- 2 Kings 22:4 (Pym 62, 3836). -/
def v1_215 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Mem, .Vav, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Pe, .Vav],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Samekh, .PeFinal],
    [.Mem, .Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 62 ∧ verseTotal .Hebrew v1_215 = 3836 := ⟨rfl, rfl⟩

/-- 2 Kings 22:5 (Pym 73, 4784). -/
def v1_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Mem, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Het, .Zayin, .Qof],
    [.Bet, .Dalet, .Qof],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 73 ∧ verseTotal .Hebrew v1_216 = 4784 := ⟨rfl, rfl⟩

/-- 2 Kings 22:6 (Pym 48, 2993). -/
def v1_217 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Dalet, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Qof, .Nun, .Vav, .Tav],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Mem, .Het, .Tsadi, .Bet],
    [.Lamed, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 48 ∧ verseTotal .Hebrew v1_217 = 2993 := ⟨rfl, rfl⟩

/-- 2 Kings 22:7 (Pym 38, 2236). -/
def v1_218 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Shin, .Bet],
    [.Alef, .Tav, .MemFinal],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Mem, .Vav, .Nun, .He],
    [.He, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 38 ∧ verseTotal .Hebrew v1_218 = 2236 := ⟨rfl, rfl⟩

/-- 2 Kings 22:8 (Pym 77, 5510). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Pe, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .He, .Vav]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 77 ∧ verseTotal .Hebrew v1_219 = 5510 := ⟨rfl, rfl⟩

/-- 2 Kings 22:9 (Pym 93, 5699). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Pe, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Tav, .Yod, .Kaf, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Mem, .Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 93 ∧ verseTotal .Hebrew v1_220 = 5699 := ⟨rfl, rfl⟩

/-- 2 Kings 22:10 (Pym 54, 3325). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Shin, .Pe, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Samekh, .Pe, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .He, .Vav],
    [.Shin, .Pe, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 54 ∧ verseTotal .Hebrew v1_221 = 3325 := ⟨rfl, rfl⟩

/-- 2 Kings 22:11 (Pym 38, 2941). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 38 ∧ verseTotal .Hebrew v1_222 = 2941 := ⟨rfl, rfl⟩

/-- 2 Kings 22:12 (Pym 75, 5147). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Kaf, .Bet, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Pe, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .He],
    [.Ayin, .Bet, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 75 ∧ verseTotal .Hebrew v1_223 = 5147 := ⟨rfl, rfl⟩

/-- 2 Kings 22:13 (Pym 128, 7644). -/
def v1_224 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Dalet, .Yod],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Het, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Alef],
    [.Nun, .Tsadi, .Tav, .He],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Kaf, .Tav, .Vav, .Bet],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 128 ∧ verseTotal .Hebrew v1_224 = 7644 := ⟨rfl, rfl⟩

/-- 2 Kings 22:14 (Pym 104, 6311). -/
def v1_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Vav, .Ayin, .Kaf, .Bet, .Vav, .Resh],
    [.Vav, .Shin, .Pe, .NunFinal],
    [.Vav, .Ayin, .Shin, .Yod, .He],
    [.Alef, .Lamed],
    [.Het, .Lamed, .Dalet, .He],
    [.He, .Nun, .Bet, .Yod, .Alef, .He],
    [.Alef, .Shin, .Tav],
    [.Shin, .Lamed, .MemFinal],
    [.Bet, .NunFinal],
    [.Tav, .Qof, .Vav, .He],
    [.Bet, .NunFinal],
    [.Het, .Resh, .Het, .Samekh],
    [.Shin, .Mem, .Resh],
    [.He, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Alef],
    [.Yod, .Shin, .Bet, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Mem, .Shin, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .He]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 104 ∧ verseTotal .Hebrew v1_225 = 6311 := ⟨rfl, rfl⟩

/-- 2 Kings 22:15 (Pym 49, 3541). -/
def v1_226 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 49 ∧ verseTotal .Hebrew v1_226 = 3541 := ⟨rfl, rfl⟩

/-- 2 Kings 22:16 (Pym 64, 3342). -/
def v1_227 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 64 ∧ verseTotal .Hebrew v1_227 = 3342 := ⟨rfl, rfl⟩

/-- 2 Kings 22:17 (Pym 76, 4789). -/
def v1_228 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Qof, .Tet, .Resh, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Kaf, .Ayin, .Yod, .Samekh, .Nun, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Tsadi, .Tav, .He],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 76 ∧ verseTotal .Hebrew v1_228 = 4789 := ⟨rfl, rfl⟩

/-- 2 Kings 22:18 (Pym 71, 5092). -/
def v1_229 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 71 ∧ verseTotal .Hebrew v1_229 = 5092 := ⟨rfl, rfl⟩

/-- 2 Kings 22:19 (Pym 108, 7360). -/
def v1_230 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Resh, .KafFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Tav, .Kaf, .Nun, .Ayin],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Mem, .Ayin, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .Vav],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Lamed, .Qof, .Lamed, .Lamed, .He],
    [.Vav, .Tav, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Vav, .Tav, .Bet, .Kaf, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 108 ∧ verseTotal .Hebrew v1_230 = 7360 := ⟨rfl, rfl⟩

/-- 2 Kings 22:20 (Pym 93, 5801). -/
def v1_231 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Samekh, .Pe, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .Tav],
    [.Alef, .Lamed],
    [.Qof, .Bet, .Resh, .Tav, .Yod, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 93 ∧ verseTotal .Hebrew v1_231 = 5801 := ⟨rfl, rfl⟩

/-- 2 Kings 23:1 (Pym 37, 1498). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 37 ∧ verseTotal .Hebrew v1_232 = 1498 := ⟨rfl, rfl⟩

/-- 2 Kings 23:2 (Pym 116, 5882). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Samekh, .Pe, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 116 ∧ verseTotal .Hebrew v1_233 = 5882 := ⟨rfl, rfl⟩

/-- 2 Kings 23:3 (Pym 137, 10229). -/
def v1_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Mem, .Vav, .Dalet],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Dalet, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Bet, .Resh, .Yod, .Tav]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 137 ∧ verseTotal .Hebrew v1_234 = 10229 := ⟨rfl, rfl⟩

/-- 2 Kings 23:4 (Pym 142, 9496). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Kaf, .He, .Nun, .Yod],
    [.He, .Mem, .Shin, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Samekh, .PeFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Mem, .He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Ayin, .Shin, .Vav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Vav, .Lamed, .Alef, .Shin, .Resh, .He],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .Pe, .MemFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Shin, .Dalet, .Mem, .Vav, .Tav],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Pe, .Resh, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 142 ∧ verseTotal .Hebrew v1_235 = 9496 := ⟨rfl, rfl⟩

/-- 2 Kings 23:5 (Pym 102, 7327). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Kaf, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Bet, .Bet, .Mem, .Vav, .Tav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Samekh, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Lamed, .Shin, .Mem, .Shin],
    [.Vav, .Lamed, .Yod, .Resh, .Het],
    [.Vav, .Lamed, .Mem, .Zayin, .Lamed, .Vav, .Tav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 102 ∧ verseTotal .Hebrew v1_236 = 7327 := ⟨rfl, rfl⟩

/-- 2 Kings 23:6 (Pym 87, 6389). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Dalet, .Qof],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Pe, .Resh, .He],
    [.Ayin, .Lamed],
    [.Qof, .Bet, .Resh],
    [.Bet, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 87 ∧ verseTotal .Hebrew v1_237 = 6389 := ⟨rfl, rfl⟩

/-- 2 Kings 23:7 (Pym 50, 5563). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .TsadiFinal],
    [.Alef, .Tav],
    [.Bet, .Tav, .Yod],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Resh, .Gimel, .Vav, .Tav],
    [.Shin, .MemFinal],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Shin, .Resh, .He]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 50 ∧ verseTotal .Hebrew v1_238 = 5563 := ⟨rfl, rfl⟩

/-- 2 Kings 23:8 (Pym 120, 10826). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Tet, .Mem, .Alef],
    [.Alef, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Qof, .Tet, .Resh, .Vav],
    [.Shin, .Mem, .He],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Gimel, .Bet, .Ayin],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Nun, .Tav, .TsadiFinal],
    [.Alef, .Tav],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Shin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 120 ∧ verseTotal .Hebrew v1_239 = 10826 := ⟨rfl, rfl⟩

/-- 2 Kings 23:9 (Pym 55, 2564). -/
def v1_240 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Kaf, .He, .Nun, .Yod],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 55 ∧ verseTotal .Hebrew v1_240 = 2564 := ⟨rfl, rfl⟩

/-- 2 Kings 23:10 (Pym 54, 4812). -/
def v1_241 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Mem, .Alef],
    [.Alef, .Tav],
    [.He, .Tav, .Pe, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Yod],
    [.Bet, .Nun, .Yod],
    [.He, .Nun, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Lamed, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Vav],
    [.Bet, .Alef, .Shin],
    [.Lamed, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 54 ∧ verseTotal .Hebrew v1_241 = 4812 := ⟨rfl, rfl⟩

/-- 2 Kings 23:11 (Pym 89, 8936). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Alef, .Tav],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Shin, .Mem, .Shin],
    [.Mem, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Lamed, .Shin, .Kaf, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Samekh, .Resh, .Yod, .Samekh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Pe, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Resh, .Kaf, .Bet, .Vav, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 89 ∧ verseTotal .Hebrew v1_242 = 8936 := ⟨rfl, rfl⟩

/-- 2 Kings 23:12 (Pym 112, 9982). -/
def v1_243 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Gimel],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Alef, .Het, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Shin, .Tav, .Yod],
    [.Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .TsadiFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .He, .Shin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Pe, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 112 ∧ verseTotal .Hebrew v1_243 = 9982 := ⟨rfl, rfl⟩

/-- 2 Kings 23:13 (Pym 110, 9852). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Lamed, .He, .Resh],
    [.He, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Shin, .Tav, .Resh, .Tav],
    [.Shin, .Qof, .TsadiFinal],
    [.Tsadi, .Yod, .Dalet, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Mem, .Vav, .Shin],
    [.Shin, .Qof, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Lamed, .Mem, .Lamed, .Kaf, .MemFinal],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Tet, .Mem, .Alef],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 110 ∧ verseTotal .Hebrew v1_244 = 9852 := ⟨rfl, rfl⟩

/-- 2 Kings 23:14 (Pym 45, 4410). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Mem, .Qof, .Vav, .Mem, .MemFinal],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 45 ∧ verseTotal .Hebrew v1_245 = 4410 := ⟨rfl, rfl⟩

/-- 2 Kings 23:15 (Pym 103, 8449). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.He, .Bet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Mem, .He],
    [.Nun, .Tav, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Mem, .He],
    [.He, .Dalet, .Qof],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.Vav, .Shin, .Resh, .PeFinal],
    [.Alef, .Shin, .Resh, .He]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 103 ∧ verseTotal .Hebrew v1_246 = 8449 := ⟨rfl, rfl⟩

/-- 2 Kings 23:16 (Pym 115, 8234). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Bet, .He, .Resh],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Mem, .NunFinal],
    [.He, .Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Tet, .Mem, .Alef, .He, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 115 ∧ verseTotal .Hebrew v1_247 = 8234 := ⟨rfl, rfl⟩

/-- 2 Kings 23:17 (Pym 102, 6418). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Lamed, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Qof, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 102 ∧ verseTotal .Hebrew v1_248 = 6418 := ⟨rfl, rfl⟩

/-- 2 Kings 23:18 (Pym 61, 4392). -/
def v1_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Yod, .Het, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Nun, .Ayin],
    [.Ayin, .Tsadi, .Mem, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .Tet, .Vav],
    [.Ayin, .Tsadi, .Mem, .Tav, .Yod, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 61 ∧ verseTotal .Hebrew v1_249 = 4392 := ⟨rfl, rfl⟩

/-- 2 Kings 23:19 (Pym 86, 7381). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Tav, .Yod],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh],
    [.He, .Samekh, .Yod, .Resh],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Mem, .Ayin, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 86 ∧ verseTotal .Hebrew v1_250 = 7381 := ⟨rfl, rfl⟩

/-- 2 Kings 23:20 (Pym 62, 5138). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .He, .Nun, .Yod],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 62 ∧ verseTotal .Hebrew v1_251 = 5138 := ⟨rfl, rfl⟩

/-- 2 Kings 23:21 (Pym 54, 3252). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 54 ∧ verseTotal .Hebrew v1_252 = 3252 := ⟨rfl, rfl⟩

/-- 2 Kings 23:22 (Pym 64, 3946). -/
def v1_253 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Shin, .He],
    [.Kaf, .Pe, .Samekh, .Het],
    [.He, .Zayin, .He],
    [.Mem, .Yod, .Mem, .Yod],
    [.He, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .Tet, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 64 ∧ verseTotal .Hebrew v1_253 = 3946 := ⟨rfl, rfl⟩

/-- 2 Kings 23:23 (Pym 49, 3089). -/
def v1_254 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Nun, .Ayin, .Shin, .He],
    [.He, .Pe, .Samekh, .Het],
    [.He, .Zayin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 49 ∧ verseTotal .Hebrew v1_254 = 3089 := ⟨rfl, rfl⟩

/-- 2 Kings 23:24 (Pym 136, 10217). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Dalet, .Ayin, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Qof, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Resh, .Alef, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Ayin, .Resh],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef],
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 136 ∧ verseTotal .Hebrew v1_255 = 10217 := ⟨rfl, rfl⟩

/-- 2 Kings 23:25 (Pym 76, 3843). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Mem, .He, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Bet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Alef, .Dalet, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Qof, .MemFinal],
    [.Kaf, .Mem, .He, .Vav]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 76 ∧ verseTotal .Hebrew v1_256 = 3843 := ⟨rfl, rfl⟩

/-- 2 Kings 23:26 (Pym 61, 3074). -/
def v1_257 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Het, .Resh, .He],
    [.Alef, .Pe, .Vav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Ayin, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Ayin, .Yod, .Samekh, .Vav],
    [.Mem, .Nun, .Shin, .He]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 61 ∧ verseTotal .Hebrew v1_257 = 3074 := ⟨rfl, rfl⟩

/-- 2 Kings 23:27 (Pym 100, 9866). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Samekh, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Alef, .Samekh, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 100 ∧ verseTotal .Hebrew v1_258 = 9866 := ⟨rfl, rfl⟩

/-- 2 Kings 23:28 (Pym 58, 3576). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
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
theorem v1_259_pair : verseCount .Hebrew v1_259 = 58 ∧ verseTotal .Hebrew v1_259 = 3576 := ⟨rfl, rfl⟩

/-- 2 Kings 23:29 (Pym 80, 5601). -/
def v1_260 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Ayin, .Lamed, .He],
    [.Pe, .Resh, .Ayin, .He],
    [.Nun, .Kaf, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Nun, .He, .Resh],
    [.Pe, .Resh, .Tav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Bet, .Mem, .Gimel, .Dalet, .Vav],
    [.Kaf, .Resh, .Alef, .Tav, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 80 ∧ verseTotal .Hebrew v1_260 = 5601 := ⟨rfl, rfl⟩

/-- 2 Kings 23:30 (Pym 96, 6014). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Bet, .He, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Mem, .Tav],
    [.Mem, .Mem, .Gimel, .Dalet, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Qof, .Bet, .Resh, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Vav, .Yod, .Mem, .Shin, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 96 ∧ verseTotal .Hebrew v1_261 = 6014 := ⟨rfl, rfl⟩

/-- 2 Kings 23:31 (Pym 69, 4765). -/
def v1_262 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Shin, .Nun, .He],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Het, .Mem, .Vav, .Tet, .Lamed],
    [.Bet, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Lamed, .Bet, .Nun, .He]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 69 ∧ verseTotal .Hebrew v1_262 = 4765 := ⟨rfl, rfl⟩

/-- 2 Kings 23:32 (Pym 30, 2195). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 30 ∧ verseTotal .Hebrew v1_263 = 2195 := ⟨rfl, rfl⟩

/-- 2 Kings 23:33 (Pym 66, 4366). -/
def v1_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Pe, .Resh, .Ayin, .He],
    [.Nun, .Kaf, .He],
    [.Bet, .Resh, .Bet, .Lamed, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Tav],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Nun, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Alef, .He],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 66 ∧ verseTotal .Hebrew v1_264 = 4366 := ⟨rfl, rfl⟩

/-- 2 Kings 23:34 (Pym 84, 5454). -/
def v1_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Nun, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Tav, .Het, .Tav],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .Alef, .Het, .Zayin],
    [.Lamed, .Qof, .Het],
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .MemFinal]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 84 ∧ verseTotal .Hebrew v1_265 = 5454 := ⟨rfl, rfl⟩

/-- 2 Kings 23:35 (Pym 98, 8295). -/
def v1_266 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Zayin, .He, .Bet],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Alef, .KafFinal],
    [.He, .Ayin, .Resh, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Ayin, .Resh, .Kaf, .Vav],
    [.Nun, .Gimel, .Shin],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Tav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Nun, .Kaf, .He]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 98 ∧ verseTotal .Hebrew v1_266 = 8295 := ⟨rfl, rfl⟩

/-- 2 Kings 23:36 (Pym 70, 4946). -/
def v1_267 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Zayin, .Bet, .Yod, .Dalet, .He],
    [.Bet, .Tav],
    [.Pe, .Dalet, .Yod, .He],
    [.Mem, .NunFinal],
    [.Resh, .Vav, .Mem, .He]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 70 ∧ verseTotal .Hebrew v1_267 = 4946 := ⟨rfl, rfl⟩

/-- 2 Kings 23:37 (Pym 30, 2195). -/
def v1_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 30 ∧ verseTotal .Hebrew v1_268 = 2195 := ⟨rfl, rfl⟩

/-- 2 Kings 24:1 (Pym 56, 2654). -/
def v1_269 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Ayin, .Lamed, .He],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Ayin, .Bet, .Dalet],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Mem, .Resh, .Dalet],
    [.Bet, .Vav]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 56 ∧ verseTotal .Hebrew v1_269 = 2654 := ⟨rfl, rfl⟩

/-- 2 Kings 24:2 (Pym 109, 4679). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .He, .Alef, .Bet, .Yod, .Dalet, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 109 ∧ verseTotal .Hebrew v1_270 = 4679 := ⟨rfl, rfl⟩

/-- 2 Kings 24:3 (Pym 50, 3041). -/
def v1_271 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .He, .Samekh, .Yod, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Bet, .Het, .Tet, .Alef, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 50 ∧ verseTotal .Hebrew v1_271 = 3041 := ⟨rfl, rfl⟩

/-- 2 Kings 24:4 (Pym 47, 2636). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Dalet, .MemFinal],
    [.He, .Nun, .Qof, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .KafFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Samekh, .Lamed, .Het]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 47 ∧ verseTotal .Hebrew v1_272 = 2636 := ⟨rfl, rfl⟩

/-- 2 Kings 24:5 (Pym 59, 3425). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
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
theorem v1_273_pair : verseCount .Hebrew v1_273 = 59 ∧ verseTotal .Hebrew v1_273 = 3425 := ⟨rfl, rfl⟩

/-- 2 Kings 24:6 (Pym 39, 2147). -/
def v1_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 39 ∧ verseTotal .Hebrew v1_274 = 2147 := ⟨rfl, rfl⟩

/-- 2 Kings 24:7 (Pym 73, 4880). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Mem, .Alef, .Resh, .Tsadi, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Qof, .Het],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Mem, .Nun, .Het, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Nun, .He, .Resh],
    [.Pe, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 73 ∧ verseTotal .Hebrew v1_275 = 4880 := ⟨rfl, rfl⟩

/-- 2 Kings 24:8 (Pym 70, 5978). -/
def v1_276 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Yod, .He, .Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Nun, .Het, .Shin, .Tav, .Alef],
    [.Bet, .Tav],
    [.Alef, .Lamed, .Nun, .Tav, .NunFinal],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 70 ∧ verseTotal .Hebrew v1_276 = 5978 := ⟨rfl, rfl⟩

/-- 2 Kings 24:9 (Pym 29, 1794). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 29 ∧ verseTotal .Hebrew v1_277 = 1794 := ⟨rfl, rfl⟩

/-- 2 Kings 24:10 (Pym 47, 2843). -/
def v1_278 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Tav, .Bet, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 47 ∧ verseTotal .Hebrew v1_278 = 2843 := ⟨rfl, rfl⟩

/-- 2 Kings 24:11 (Pym 39, 1504). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 39 ∧ verseTotal .Hebrew v1_279 = 1504 := ⟨rfl, rfl⟩

/-- 2 Kings 24:12 (Pym 78, 3527). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .He, .Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Mem, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Vav, .Samekh, .Resh, .Yod, .Samekh, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Mem, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 78 ∧ verseTotal .Hebrew v1_280 = 3527 := ⟨rfl, rfl⟩

/-- 2 Kings 24:13 (Pym 93, 6855). -/
def v1_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Qof, .Tsadi, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 93 ∧ verseTotal .Hebrew v1_281 = 6855 := ⟨rfl, rfl⟩

/-- 2 Kings 24:14 (Pym 84, 6357). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Lamed, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Gimel, .Vav, .Lamed, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Het, .Resh, .Shin],
    [.Vav, .He, .Mem, .Samekh, .Gimel, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Zayin, .Vav, .Lamed, .Tav],
    [.Dalet, .Lamed, .Tav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 84 ∧ verseTotal .Hebrew v1_282 = 6357 := ⟨rfl, rfl⟩

/-- 2 Kings 24:15 (Pym 76, 4288). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Bet, .Bet, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Samekh, .Resh, .Yod, .Samekh, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Vav, .Lamed, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Vav, .Lamed, .Yod, .KafFinal],
    [.Gimel, .Vav, .Lamed, .He],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 76 ∧ verseTotal .Hebrew v1_283 = 4288 := ⟨rfl, rfl⟩

/-- 2 Kings 24:16 (Pym 73, 3843). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Resh, .Shin],
    [.Vav, .He, .Mem, .Samekh, .Gimel, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.He, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Gimel, .Vav, .Lamed, .He],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 73 ∧ verseTotal .Hebrew v1_284 = 3843 := ⟨rfl, rfl⟩

/-- 2 Kings 24:17 (Pym 41, 3014). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Dalet, .Dalet, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 41 ∧ verseTotal .Hebrew v1_285 = 3014 := ⟨rfl, rfl⟩

/-- 2 Kings 24:18 (Pym 70, 5068). -/
def v1_286 : VerseOf .Hebrew := [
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
theorem v1_286_pair : verseCount .Hebrew v1_286 = 70 ∧ verseTotal .Hebrew v1_286 = 5068 := ⟨rfl, rfl⟩

/-- 2 Kings 24:19 (Pym 32, 1956). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 32 ∧ verseTotal .Hebrew v1_287 = 1956 := ⟨rfl, rfl⟩

/-- 2 Kings 24:20 (Pym 63, 3046). -/
def v1_288 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.He, .Shin, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Resh, .Dalet],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 63 ∧ verseTotal .Hebrew v1_288 = 3046 := ⟨rfl, rfl⟩

/-- 2 Kings 25:1 (Pym 97, 5851). -/
def v1_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Alef],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Het, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Dalet, .Yod, .Qof],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 97 ∧ verseTotal .Hebrew v1_289 = 5851 := ⟨rfl, rfl⟩

/-- 2 Kings 25:2 (Pym 36, 3151). -/
def v1_290 : VerseOf .Hebrew := [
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
theorem v1_290_pair : verseCount .Hebrew v1_290 = 36 ∧ verseTotal .Hebrew v1_290 = 3151 := ⟨rfl, rfl⟩

/-- 2 Kings 25:3 (Pym 38, 2380). -/
def v1_291 : VerseOf .Hebrew := [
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
theorem v1_291_pair : verseCount .Hebrew v1_291 = 38 ∧ verseTotal .Hebrew v1_291 = 2380 := ⟨rfl, rfl⟩

/-- 2 Kings 25:4 (Pym 81, 5007). -/
def v1_292 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Qof, .Ayin],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Lamed, .Yod, .Lamed, .He],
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
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Ayin, .Resh, .Bet, .He]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 81 ∧ verseTotal .Hebrew v1_292 = 5007 := ⟨rfl, rfl⟩

/-- 2 Kings 25:5 (Pym 55, 3160). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Gimel, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Het, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Nun, .Pe, .Tsadi, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 55 ∧ verseTotal .Hebrew v1_293 = 3160 := ⟨rfl, rfl⟩

/-- 2 Kings 25:6 (Pym 46, 3683). -/
def v1_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Resh, .Bet, .Lamed, .Tav, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 46 ∧ verseTotal .Hebrew v1_294 = 3683 := ⟨rfl, rfl⟩

/-- 2 Kings 25:7 (Pym 61, 3383). -/
def v1_295 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Shin, .Het, .Tet, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Bet, .Nun, .Het, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 61 ∧ verseTotal .Hebrew v1_295 = 3383 := ⟨rfl, rfl⟩

/-- 2 Kings 25:8 (Pym 86, 5921). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Dalet, .Shin],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Bet, .Shin, .Bet, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .Alef],
    [.Shin, .Nun, .Tav],
    [.Tav, .Shin, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Nun, .Bet, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Alef],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Ayin, .Bet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 86 ∧ verseTotal .Hebrew v1_296 = 5921 := ⟨rfl, rfl⟩

/-- 2 Kings 25:9 (Pym 56, 5599). -/
def v1_297 : VerseOf .Hebrew := [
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
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 56 ∧ verseTotal .Hebrew v1_297 = 5599 := ⟨rfl, rfl⟩

/-- 2 Kings 25:10 (Pym 41, 3311). -/
def v1_298 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Nun, .Tav, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 41 ∧ verseTotal .Hebrew v1_298 = 3311 := ⟨rfl, rfl⟩

/-- 2 Kings 25:11 (Pym 75, 5295). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Gimel, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 75 ∧ verseTotal .Hebrew v1_299 = 5295 := ⟨rfl, rfl⟩

/-- 2 Kings 25:12 (Pym 34, 2004). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Dalet, .Lamed, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Yod, .Gimel, .Bet, .Yod, .MemFinal]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 34 ∧ verseTotal .Hebrew v1_300 = 2004 := ⟨rfl, rfl⟩

/-- 2 Kings 25:13 (Pym 78, 7771). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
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
    [.Nun, .Het, .Shin, .Tav, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 78 ∧ verseTotal .Hebrew v1_301 = 7771 := ⟨rfl, rfl⟩

/-- 2 Kings 25:14 (Pym 61, 6530). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Yod, .Resh, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Pe, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh, .Tav, .Vav],
    [.Bet, .MemFinal],
    [.Lamed, .Qof, .Het, .Vav]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 61 ∧ verseTotal .Hebrew v1_302 = 6530 := ⟨rfl, rfl⟩

/-- 2 Kings 25:15 (Pym 48, 4196). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Het, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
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
theorem v1_303_pair : verseCount .Hebrew v1_303 = 48 ∧ verseTotal .Hebrew v1_303 = 4196 := ⟨rfl, rfl⟩

/-- 2 Kings 25:16 (Pym 68, 4399). -/
def v1_304 : VerseOf .Hebrew := [
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Nun, .Het, .Shin, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 68 ∧ verseTotal .Hebrew v1_304 = 4399 := ⟨rfl, rfl⟩

/-- 2 Kings 25:17 (Pym 103, 9558). -/
def v1_305 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Dalet],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Kaf, .Tav, .Resh, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Qof, .Vav, .Mem, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.Shin, .Lamed, .Shin],
    [.Alef, .Mem, .He],
    [.Vav, .Shin, .Bet, .Kaf, .He],
    [.Vav, .Resh, .Mem, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.He, .Kaf, .Lamed],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Kaf, .Alef, .Lamed, .He],
    [.Lamed, .Ayin, .Mem, .Vav, .Dalet],
    [.He, .Shin, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.He, .Shin, .Bet, .Kaf, .He]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 103 ∧ verseTotal .Hebrew v1_305 = 9558 := ⟨rfl, rfl⟩

/-- 2 Kings 25:18 (Pym 54, 5142). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod, .He],
    [.Kaf, .He, .NunFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Pe, .Nun, .Yod, .He, .Vav],
    [.Kaf, .He, .NunFinal],
    [.Mem, .Shin, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Samekh, .PeFinal]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 54 ∧ verseTotal .Hebrew v1_306 = 5142 := ⟨rfl, rfl⟩

/-- 2 Kings 25:19 (Pym 124, 8600). -/
def v1_307 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Qof, .Het],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Alef, .Het, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Pe, .Qof, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Resh, .Alef, .Yod],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh],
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
    [.Bet, .Ayin, .Yod, .Resh]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 124 ∧ verseTotal .Hebrew v1_307 = 8600 := ⟨rfl, rfl⟩

/-- 2 Kings 25:20 (Pym 42, 2524). -/
def v1_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Resh, .Bet, .Lamed, .Tav, .He]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 42 ∧ verseTotal .Hebrew v1_308 = 2524 := ⟨rfl, rfl⟩

/-- 2 Kings 25:21 (Pym 47, 2757). -/
def v1_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .MemFinal],
    [.Bet, .Resh, .Bet, .Lamed, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Tav],
    [.Vav, .Yod, .Gimel, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Vav]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 47 ∧ verseTotal .Hebrew v1_309 = 2757 := ⟨rfl, rfl⟩

/-- 2 Kings 25:22 (Pym 71, 4071). -/
def v1_310 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 71 ∧ verseTotal .Hebrew v1_310 = 4071 := ⟨rfl, rfl⟩

/-- 2 Kings 25:23 (Pym 135, 7396). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Shin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Tav, .Nun, .Het, .Mem, .Tav],
    [.He, .Nun, .Tet, .Pe, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Zayin, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.He, .Mem, .Ayin, .Kaf, .Tav, .Yod],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 135 ∧ verseTotal .Hebrew v1_311 = 7396 := ⟨rfl, rfl⟩

/-- 2 Kings 25:24 (Pym 75, 3779). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .He, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Lamed, .Alef, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Tet, .Bet],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 75 ∧ verseTotal .Hebrew v1_312 = 3779 := ⟨rfl, rfl⟩

/-- 2 Kings 25:25 (Pym 109, 7454). -/
def v1_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Vav, .Ayin, .Shin, .Resh, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 109 ∧ verseTotal .Hebrew v1_313 = 7454 := ⟨rfl, rfl⟩

/-- 2 Kings 25:26 (Pym 56, 2474). -/
def v1_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 56 ∧ verseTotal .Hebrew v1_314 = 2474 := ⟨rfl, rfl⟩

/-- 2 Kings 25:27 (Pym 115, 8047). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .He],
    [.Lamed, .Gimel, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Het, .Dalet, .Shin],
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Nun, .Shin, .Alef],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Mem, .Resh, .Dalet, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Shin, .Nun, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Yod, .He, .Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Kaf, .Lamed, .Alef]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 115 ∧ verseTotal .Hebrew v1_315 = 8047 := ⟨rfl, rfl⟩

/-- 2 Kings 25:28 (Pym 44, 3310). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Tet, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Bet, .Bet, .Lamed]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 44 ∧ verseTotal .Hebrew v1_316 = 3310 := ⟨rfl, rfl⟩

/-- 2 Kings 25:29 (Pym 39, 1743). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Alef],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Kaf, .Lamed, .Alef, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 39 ∧ verseTotal .Hebrew v1_317 = 1743 := ⟨rfl, rfl⟩

/-- 2 Kings 25:30 (Pym 46, 3221). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Het, .Tav, .Vav],
    [.Alef, .Resh, .Het, .Tav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Nun, .Tav, .Nun, .He],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Vav]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 46 ∧ verseTotal .Hebrew v1_318 = 3221 := ⟨rfl, rfl⟩
