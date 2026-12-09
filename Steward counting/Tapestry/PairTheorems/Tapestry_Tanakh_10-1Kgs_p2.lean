/-!
# The Tapestry — Tanakh 10-1Kgs, part 2 of 3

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


/-- 1 Kings 11:10 (Pym 57, 3574). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 57 ∧ verseTotal .Hebrew v1_0 = 3574 := ⟨rfl, rfl⟩

/-- 1 Kings 11:11 (Pym 90, 7996). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Vav, .Het, .Qof, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Qof, .Resh, .Ayin],
    [.Alef, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 90 ∧ verseTotal .Hebrew v1_1 = 7996 := ⟨rfl, rfl⟩

/-- 1 Kings 11:12 (Pym 37, 1349). -/
def v1_2 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Yod, .Mem, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Shin, .Nun, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Mem, .Yod, .Dalet],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Qof, .Resh, .Ayin, .Nun, .He]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 37 ∧ verseTotal .Hebrew v1_2 = 1349 := ⟨rfl, rfl⟩

/-- 1 Kings 11:13 (Pym 61, 4363). -/
def v1_3 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Alef],
    [.Alef, .Qof, .Resh, .Ayin],
    [.Shin, .Bet, .Tet],
    [.Alef, .Het, .Dalet],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Bet, .Nun, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 61 ∧ verseTotal .Hebrew v1_3 = 4363 := ⟨rfl, rfl⟩

/-- 1 Kings 11:14 (Pym 42, 1897). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Tet, .NunFinal],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Dalet],
    [.He, .Alef, .Dalet, .Mem, .Yod],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Vav, .Alef],
    [.Bet, .Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 42 ∧ verseTotal .Hebrew v1_4 = 1897 := ⟨rfl, rfl⟩

/-- 1 Kings 11:15 (Pym 58, 3267). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Shin, .Resh],
    [.He, .Tsadi, .Bet, .Alef],
    [.Lamed, .Qof, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 58 ∧ verseTotal .Hebrew v1_5 = 3267 := ⟨rfl, rfl⟩

/-- 1 Kings 11:16 (Pym 44, 3699). -/
def v1_6 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Shin, .Tav],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Kaf, .Resh, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 44 ∧ verseTotal .Hebrew v1_6 = 3699 := ⟨rfl, rfl⟩

/-- 1 Kings 11:17 (Pym 54, 2228). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Alef, .Dalet, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Dalet, .Mem, .Yod, .Yod, .MemFinal],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Dalet, .Dalet],
    [.Nun, .Ayin, .Resh],
    [.Qof, .Tet, .NunFinal]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 54 ∧ verseTotal .Hebrew v1_7 = 2228 := ⟨rfl, rfl⟩

/-- 1 Kings 11:18 (Pym 88, 5083). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Mem, .Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Pe, .Alef, .Resh, .NunFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Mem, .MemFinal],
    [.Mem, .Pe, .Alef, .Resh, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 88 ∧ verseTotal .Hebrew v1_8 = 5083 := ⟨rfl, rfl⟩

/-- 1 Kings 11:19 (Pym 57, 4339). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.He, .Dalet, .Dalet],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Het, .Vav, .Tav],
    [.Tav, .Het, .Pe, .Nun, .Yod, .Samekh],
    [.He, .Gimel, .Bet, .Yod, .Resh, .He]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 57 ∧ verseTotal .Hebrew v1_9 = 4339 := ⟨rfl, rfl⟩

/-- 1 Kings 11:20 (Pym 74, 6794). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Het, .Vav, .Tav],
    [.Tav, .Het, .Pe, .Nun, .Yod, .Samekh],
    [.Alef, .Tav],
    [.Gimel, .Nun, .Bet, .Tav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Tav, .Gimel, .Mem, .Lamed, .He, .Vav],
    [.Tav, .Het, .Pe, .Nun, .Samekh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Nun, .Bet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 74 ∧ verseTotal .Hebrew v1_10 = 6794 := ⟨rfl, rfl⟩

/-- 1 Kings 11:21 (Pym 72, 4242). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .He, .Dalet, .Dalet],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Kaf, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Mem, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Shin, .Resh],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Dalet, .Dalet],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Vav, .Alef, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Yod]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 72 ∧ verseTotal .Hebrew v1_11 = 4242 := ⟨rfl, rfl⟩

/-- 1 Kings 11:22 (Pym 60, 4316). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Pe, .Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Het, .Samekh, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Vav, .He, .Nun, .KafFinal],
    [.Mem, .Bet, .Qof, .Shin],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .Yod]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 60 ∧ verseTotal .Hebrew v1_12 = 4316 := ⟨rfl, rfl⟩

/-- 1 Kings 11:23 (Pym 54, 3174). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Shin, .Tet, .NunFinal],
    [.Alef, .Tav],
    [.Resh, .Zayin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Dalet, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Het],
    [.Mem, .Alef, .Tav],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Bet, .He],
    [.Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 54 ∧ verseTotal .Hebrew v1_13 = 3174 := ⟨rfl, rfl⟩

/-- 1 Kings 11:24 (Pym 61, 3343). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Resh],
    [.Gimel, .Dalet, .Vav, .Dalet],
    [.Bet, .He, .Resh, .Gimel],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .Kaf, .Vav],
    [.Bet, .Dalet, .Mem, .Shin, .Qof]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 61 ∧ verseTotal .Hebrew v1_14 = 3343 := ⟨rfl, rfl⟩

/-- 1 Kings 11:25 (Pym 55, 3843). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Tet, .NunFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Dalet],
    [.Vav, .Yod, .Qof, .TsadiFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 55 ∧ verseTotal .Hebrew v1_15 = 3843 := ⟨rfl, rfl⟩

/-- 1 Kings 11:26 (Pym 60, 3565). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Alef, .Pe, .Resh, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Resh, .Dalet, .He],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Tsadi, .Resh, .Vav, .Ayin, .He],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Yod, .Dalet],
    [.Bet, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 60 ∧ verseTotal .Hebrew v1_16 = 3565 := ⟨rfl, rfl⟩

/-- 1 Kings 11:27 (Pym 52, 3353). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .Dalet],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Vav, .Alef],
    [.Samekh, .Gimel, .Resh],
    [.Alef, .Tav],
    [.Pe, .Resh, .TsadiFinal],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 52 ∧ verseTotal .Hebrew v1_17 = 3353 := ⟨rfl, rfl⟩

/-- 1 Kings 11:28 (Pym 65, 4081). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Vav, .Yod, .Resh, .Alef],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Samekh, .Bet, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 65 ∧ verseTotal .Hebrew v1_18 = 4081 := ⟨rfl, rfl⟩

/-- 1 Kings 11:29 (Pym 86, 4891). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav, .Vav],
    [.Alef, .Het, .Yod, .He],
    [.He, .Shin, .Yod, .Lamed, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Tav, .Kaf, .Samekh, .He],
    [.Bet, .Shin, .Lamed, .Mem, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Vav, .Shin, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Dalet, .MemFinal],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 86 ∧ verseTotal .Hebrew v1_19 = 4891 := ⟨rfl, rfl⟩

/-- 1 Kings 11:30 (Pym 44, 3917). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Shin],
    [.Alef, .Het, .Yod, .He],
    [.Bet, .Shin, .Lamed, .Mem, .He],
    [.He, .Het, .Dalet, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Ayin, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Qof, .Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 44 ∧ verseTotal .Hebrew v1_20 = 3917 := ⟨rfl, rfl⟩

/-- 1 Kings 11:31 (Pym 85, 6384). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Qof, .Resh, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Mem, .Yod, .Dalet],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.He, .Shin, .Bet, .Tet, .Yod, .MemFinal]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 85 ∧ verseTotal .Hebrew v1_21 = 6384 := ⟨rfl, rfl⟩

/-- 1 Kings 11:32 (Pym 63, 3843). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Tet],
    [.He, .Alef, .Het, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Bet, .He],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 63 ∧ verseTotal .Hebrew v1_22 = 3843 := ⟨rfl, rfl⟩

/-- 1 Kings 11:33 (Pym 109, 6912). -/
def v1_23 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Ayin, .Shin, .Tav, .Resh, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Dalet, .Nun, .Yod, .NunFinal],
    [.Lamed, .Kaf, .Mem, .Vav, .Shin],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Lamed, .Mem, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Het, .Qof, .Tav, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Kaf, .Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 109 ∧ verseTotal .Hebrew v1_23 = 6912 := ⟨rfl, rfl⟩

/-- 1 Kings 11:34 (Pym 78, 6018). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Alef, .Shin, .Tav, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Het, .Qof, .Tav, .Yod]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 78 ∧ verseTotal .Hebrew v1_24 = 6018 := ⟨rfl, rfl⟩

/-- 1 Kings 11:35 (Pym 38, 3430). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Mem, .Yod, .Dalet],
    [.Bet, .Nun, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Resh, .Tav],
    [.He, .Shin, .Bet, .Tet, .Yod, .MemFinal]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 38 ∧ verseTotal .Hebrew v1_25 = 3430 := ⟨rfl, rfl⟩

/-- 1 Kings 11:36 (Pym 75, 5305). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Vav],
    [.Alef, .Tav, .NunFinal],
    [.Shin, .Bet, .Tet],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Yod, .Vav, .Tav],
    [.Nun, .Yod, .Resh],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 75 ∧ verseTotal .Hebrew v1_26 = 5305 := ⟨rfl, rfl⟩

/-- 1 Kings 11:37 (Pym 41, 3609). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .KafFinal],
    [.Alef, .Qof, .Het],
    [.Vav, .Mem, .Lamed, .Kaf, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Vav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 41 ∧ verseTotal .Hebrew v1_27 = 3609 := ⟨rfl, rfl⟩

/-- 1 Kings 11:38 (Pym 126, 11281). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Vav, .KafFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Shin, .Mem, .Vav, .Resh],
    [.Het, .Qof, .Vav, .Tav, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Nun, .Alef, .Mem, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 126 ∧ verseTotal .Hebrew v1_28 = 11281 := ⟨rfl, rfl⟩

/-- 1 Kings 11:39 (Pym 31, 1629). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Nun, .He],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.Alef, .KafFinal],
    [.Lamed, .Alef],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 31 ∧ verseTotal .Hebrew v1_29 = 1629 := ⟨rfl, rfl⟩

/-- 1 Kings 11:40 (Pym 73, 5604). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Yod, .Shin, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Vav, .Tav],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 73 ∧ verseTotal .Hebrew v1_30 = 5604 := ⟨rfl, rfl⟩

/-- 1 Kings 11:41 (Pym 51, 4209). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Het, .Kaf, .Mem, .Tav, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 51 ∧ verseTotal .Hebrew v1_31 = 4209 := ⟨rfl, rfl⟩

/-- 1 Kings 11:42 (Pym 41, 3034). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 41 ∧ verseTotal .Hebrew v1_32 = 3034 := ⟨rfl, rfl⟩

/-- 1 Kings 11:43 (Pym 50, 3183). -/
def v1_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 50 ∧ verseTotal .Hebrew v1_33 = 3183 := ⟨rfl, rfl⟩

/-- 1 Kings 12:1 (Pym 35, 2272). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Shin, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .Alef],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 35 ∧ verseTotal .Hebrew v1_34 = 2272 := ⟨rfl, rfl⟩

/-- 1 Kings 12:2 (Pym 66, 3815). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Het],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 66 ∧ verseTotal .Hebrew v1_35 = 3815 := ⟨rfl, rfl⟩

/-- 1 Kings 12:3 (Pym 52, 2648). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 52 ∧ verseTotal .Hebrew v1_36 = 2648 := ⟨rfl, rfl⟩

/-- 1 Kings 12:4 (Pym 63, 4483). -/
def v1_37 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Qof, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.Ayin, .Tav, .He],
    [.He, .Qof, .Lamed],
    [.Mem, .Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Qof, .Shin, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .Vav],
    [.He, .Kaf, .Bet, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 63 ∧ verseTotal .Hebrew v1_37 = 4483 := ⟨rfl, rfl⟩

/-- 1 Kings 12:5 (Pym 39, 1756). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .Lamed, .Shin, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 39 ∧ verseTotal .Hebrew v1_38 = 1756 := ⟨rfl, rfl⟩

/-- 1 Kings 12:6 (Pym 85, 5367). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .He, .Yod, .Tav, .Vav],
    [.Het, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 85 ∧ verseTotal .Hebrew v1_39 = 5367 := ⟨rfl, rfl⟩

/-- 1 Kings 12:7 (Pym 82, 3772). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Vav, .Ayin, .Nun, .Yod, .Tav, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 82 ∧ verseTotal .Hebrew v1_40 = 3772 := ⟨rfl, rfl⟩

/-- 1 Kings 12:8 (Pym 61, 4429). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Tav],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Tsadi, .He, .Vav],
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 61 ∧ verseTotal .Hebrew v1_41 = 4429 := ⟨rfl, rfl⟩

/-- 1 Kings 12:9 (Pym 74, 4757). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .Bet],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Qof, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 74 ∧ verseTotal .Hebrew v1_42 = 4757 := ⟨rfl, rfl⟩

/-- 1 Kings 12:10 (Pym 111, 6364). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Kaf, .Bet, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.He, .Qof, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .He],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Qof, .Tet, .Nun, .Yod],
    [.Ayin, .Bet, .He],
    [.Mem, .Mem, .Tav, .Nun, .Yod],
    [.Alef, .Bet, .Yod]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 111 ∧ verseTotal .Hebrew v1_43 = 6364 := ⟨rfl, rfl⟩

/-- 1 Kings 12:11 (Pym 72, 3793). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Bet, .Yod],
    [.He, .Ayin, .Mem, .Yod, .Samekh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Bet, .Dalet],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Yod, .Samekh, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Shin, .Vav, .Tet, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Yod, .Samekh, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Qof, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 72 ∧ verseTotal .Hebrew v1_44 = 3793 := ⟨rfl, rfl⟩

/-- 1 Kings 12:12 (Pym 64, 3742). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 64 ∧ verseTotal .Hebrew v1_45 = 3742 := ⟨rfl, rfl⟩

/-- 1 Kings 12:13 (Pym 40, 3102). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Qof, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Tav],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Tsadi, .He, .Vav]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 40 ∧ verseTotal .Hebrew v1_46 = 3102 := ⟨rfl, rfl⟩

/-- 1 Kings 12:14 (Pym 87, 4685). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Ayin, .Tsadi, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.He, .Kaf, .Bet, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Yod, .Samekh, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Shin, .Vav, .Tet, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Yod, .Samekh, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Qof, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 87 ∧ verseTotal .Hebrew v1_47 = 4685 := ⟨rfl, rfl⟩

/-- 1 Kings 12:15 (Pym 80, 3983). -/
def v1_48 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Samekh, .Bet, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Het, .Yod, .He],
    [.He, .Shin, .Yod, .Lamed, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 80 ∧ verseTotal .Hebrew v1_48 = 3983 := ⟨rfl, rfl⟩

/-- 1 Kings 12:16 (Pym 112, 6114). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Lamed, .Nun, .Vav],
    [.Het, .Lamed, .Qof],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Het, .Lamed, .He],
    [.Bet, .Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 112 ∧ verseTotal .Hebrew v1_49 = 6114 := ⟨rfl, rfl⟩

/-- 1 Kings 12:17 (Pym 39, 1869). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 39 ∧ verseTotal .Hebrew v1_50 = 1869 := ⟨rfl, rfl⟩

/-- 1 Kings 12:18 (Pym 86, 5988). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Resh, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Samekh],
    [.Vav, .Yod, .Resh, .Gimel, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Vav],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.He, .Tav, .Alef, .Mem, .TsadiFinal],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 86 ∧ verseTotal .Hebrew v1_51 = 5988 := ⟨rfl, rfl⟩

/-- 1 Kings 12:19 (Pym 27, 1593). -/
def v1_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Shin, .Ayin, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 27 ∧ verseTotal .Hebrew v1_52 = 1593 := ⟨rfl, rfl⟩

/-- 1 Kings 12:20 (Pym 96, 5663). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Shin, .Bet],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Zayin, .Vav, .Lamed, .Tav, .Yod],
    [.Shin, .Bet, .Tet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 96 ∧ verseTotal .Hebrew v1_53 = 5663 := ⟨rfl, rfl⟩

/-- 1 Kings 12:21 (Pym 108, 6969). -/
def v1_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Qof, .He, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tet],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Bet, .Het, .Vav, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Lamed, .Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 108 ∧ verseTotal .Hebrew v1_54 = 6969 := ⟨rfl, rfl⟩

/-- 1 Kings 12:22 (Pym 33, 1457). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 33 ∧ verseTotal .Hebrew v1_55 = 1457 := ⟨rfl, rfl⟩

/-- 1 Kings 12:23 (Pym 55, 2838). -/
def v1_56 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 55 ∧ verseTotal .Hebrew v1_56 = 2838 := ⟨rfl, rfl⟩

/-- 1 Kings 12:24 (Pym 100, 6165). -/
def v1_57 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Lamed, .Het, .Mem, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Alef, .Tav, .Yod],
    [.Nun, .He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 100 ∧ verseTotal .Hebrew v1_57 = 6165 := ⟨rfl, rfl⟩

/-- 1 Kings 12:25 (Pym 46, 3137). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Vav, .Alef, .Lamed]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 46 ∧ verseTotal .Hebrew v1_58 = 3137 := ⟨rfl, rfl⟩

/-- 1 Kings 12:26 (Pym 34, 2398). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Ayin, .Tav, .He],
    [.Tav, .Shin, .Vav, .Bet],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 34 ∧ verseTotal .Hebrew v1_59 = 2398 := ⟨rfl, rfl⟩

/-- 1 Kings 12:27 (Pym 96, 4332). -/
def v1_60 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Ayin, .Lamed, .He],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .Bet],
    [.Lamed, .Bet],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .He, .Resh, .Gimel, .Nun, .Yod],
    [.Vav, .Shin, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 96 ∧ verseTotal .Hebrew v1_60 = 4332 := ⟨rfl, rfl⟩

/-- 1 Kings 12:28 (Pym 78, 4917). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Gimel, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Resh, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Vav, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 78 ∧ verseTotal .Hebrew v1_61 = 4917 := ⟨rfl, rfl⟩

/-- 1 Kings 12:29 (Pym 29, 2201). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Dalet, .NunFinal]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 29 ∧ verseTotal .Hebrew v1_62 = 2201 := ⟨rfl, rfl⟩

/-- 1 Kings 12:30 (Pym 36, 1210). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Het, .Dalet],
    [.Ayin, .Dalet],
    [.Dalet, .NunFinal]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 36 ∧ verseTotal .Hebrew v1_63 = 1210 := ⟨rfl, rfl⟩

/-- 1 Kings 12:31 (Pym 45, 3610). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Bet, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .Vav, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Mem, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 45 ∧ verseTotal .Hebrew v1_64 = 3610 := ⟨rfl, rfl⟩

/-- 1 Kings 12:32 (Pym 115, 8004). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Het, .Gimel],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Kaf, .Het, .Gimel],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Lamed, .Ayin, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .He, .Nun, .Yod],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 115 ∧ verseTotal .Hebrew v1_65 = 8004 := ⟨rfl, rfl⟩

/-- 1 Kings 12:33 (Pym 90, 5869). -/
def v1_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Bet, .Het, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Dalet, .Alef],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Het, .Gimel],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 90 ∧ verseTotal .Hebrew v1_66 = 5869 := ⟨rfl, rfl⟩

/-- 1 Kings 13:1 (Pym 57, 2202). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 57 ∧ verseTotal .Hebrew v1_67 = 2202 := ⟨rfl, rfl⟩

/-- 1 Kings 13:2 (Pym 115, 5721). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Zayin, .Bet, .Het],
    [.Mem, .Zayin, .Bet, .Het],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Shin, .Mem, .Vav],
    [.Vav, .Zayin, .Bet, .Het],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .He, .Nun, .Yod],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.He, .Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Shin, .Resh, .Pe, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 115 ∧ verseTotal .Hebrew v1_68 = 5721 := ⟨rfl, rfl⟩

/-- 1 Kings 13:3 (Pym 65, 4628). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Vav, .Pe, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.He, .Mem, .Vav, .Pe, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Nun, .Qof, .Resh, .Ayin],
    [.Vav, .Nun, .Shin, .Pe, .KafFinal],
    [.He, .Dalet, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 65 ∧ verseTotal .Hebrew v1_69 = 4628 := ⟨rfl, rfl⟩

/-- 1 Kings 13:4 (Pym 111, 7524). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tav, .Pe, .Shin, .He, .Vav],
    [.Vav, .Tav, .Yod, .Bet, .Shin],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed],
    [.Lamed, .He, .Shin, .Yod, .Bet, .He],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 111 ∧ verseTotal .Hebrew v1_70 = 7524 := ⟨rfl, rfl⟩

/-- 1 Kings 13:5 (Pym 54, 3598). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Zayin, .Bet, .Het],
    [.Nun, .Qof, .Resh, .Ayin],
    [.Vav, .Yod, .Shin, .Pe, .KafFinal],
    [.He, .Dalet, .Shin, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Mem, .Vav, .Pe, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 54 ∧ verseTotal .Hebrew v1_71 = 3598 := ⟨rfl, rfl⟩

/-- 1 Kings 13:6 (Pym 109, 5939). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Lamed],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet, .Yod],
    [.Vav, .Tav, .Shin, .Bet],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Het, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Shin, .Bet],
    [.Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Kaf, .Bet, .Resh, .Alef, .Shin, .Nun, .He]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 109 ∧ verseTotal .Hebrew v1_72 = 5939 := ⟨rfl, rfl⟩

/-- 1 Kings 13:7 (Pym 46, 3088). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .He],
    [.Alef, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Samekh, .Ayin, .Dalet, .He],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Tav, .Tav]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 46 ∧ verseTotal .Hebrew v1_73 = 3088 := ⟨rfl, rfl⟩

/-- 1 Kings 13:8 (Pym 71, 4026). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Het, .Tsadi, .Yod],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Alef],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Tav, .He],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 71 ∧ verseTotal .Hebrew v1_74 = 4026 := ⟨rfl, rfl⟩

/-- 1 Kings 13:9 (Pym 59, 4836). -/
def v1_75 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Yod],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Tav, .He],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Bet],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Tav]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 59 ∧ verseTotal .Hebrew v1_75 = 4836 := ⟨rfl, rfl⟩

/-- 1 Kings 13:10 (Pym 34, 2051). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Het, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Bet, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 34 ∧ verseTotal .Hebrew v1_76 = 2051 := ⟨rfl, rfl⟩

/-- 1 Kings 13:11 (Pym 102, 6111). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Zayin, .Qof, .NunFinal],
    [.Yod, .Shin, .Bet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .Vav, .MemFinal],
    [.Lamed, .Alef, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 102 ∧ verseTotal .Hebrew v1_77 = 6111 := ⟨rfl, rfl⟩

/-- 1 Kings 13:12 (Pym 66, 3116). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.He, .Dalet, .Resh, .KafFinal],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 66 ∧ verseTotal .Hebrew v1_78 = 3116 := ⟨rfl, rfl⟩

/-- 1 Kings 13:13 (Pym 44, 1952). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Het, .Bet, .Shin, .Vav],
    [.Lamed, .Yod],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Yod, .Het, .Bet, .Shin, .Vav],
    [.Lamed, .Vav],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Yod, .Resh, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 44 ∧ verseTotal .Hebrew v1_79 = 1952 := ⟨rfl, rfl⟩

/-- 1 Kings 13:14 (Pym 76, 4415). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.Yod, .Shin, .Bet],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Alef, .Tav, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Tav],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 76 ∧ verseTotal .Hebrew v1_80 = 4415 := ⟨rfl, rfl⟩

/-- 1 Kings 13:15 (Pym 26, 1322). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 26 ∧ verseTotal .Hebrew v1_81 = 1322 := ⟨rfl, rfl⟩

/-- 1 Kings 13:16 (Pym 56, 3195). -/
def v1_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Tav, .He],
    [.Alef, .Tav, .KafFinal],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 56 ∧ verseTotal .Hebrew v1_82 = 3195 := ⟨rfl, rfl⟩

/-- 1 Kings 13:17 (Pym 60, 5051). -/
def v1_83 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Tav, .He],
    [.Shin, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Bet],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Tav],
    [.Bet, .He]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 60 ∧ verseTotal .Hebrew v1_83 = 5051 := ⟨rfl, rfl⟩

/-- 1 Kings 13:18 (Pym 77, 3912). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Bet, .Yod, .Alef],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Shin, .Bet, .He, .Vav],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .Het, .Shin],
    [.Lamed, .Vav]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 77 ∧ verseTotal .Hebrew v1_84 = 3912 := ⟨rfl, rfl⟩

/-- 1 Kings 13:19 (Pym 27, 2096). -/
def v1_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Tav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 27 ∧ verseTotal .Hebrew v1_85 = 2096 := ⟨rfl, rfl⟩

/-- 1 Kings 13:20 (Pym 44, 2048). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Yod, .Bet, .Vav]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 44 ∧ verseTotal .Hebrew v1_86 = 2048 := ⟨rfl, rfl⟩

/-- 1 Kings 13:21 (Pym 84, 5046). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Yod, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 84 ∧ verseTotal .Hebrew v1_87 = 5046 := ⟨rfl, rfl⟩

/-- 1 Kings 13:22 (Pym 73, 6890). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Bet],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Tav, .Shin, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Nun, .Bet, .Lamed, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Qof, .Bet, .Resh],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 73 ∧ verseTotal .Hebrew v1_88 = 6890 := ⟨rfl, rfl⟩

/-- 1 Kings 13:23 (Pym 50, 3260). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Shin, .Tav, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Het, .Bet, .Shin],
    [.Lamed, .Vav],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Lamed, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Yod, .Bet, .Vav]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 50 ∧ verseTotal .Hebrew v1_89 = 3260 := ⟨rfl, rfl⟩

/-- 1 Kings 13:24 (Pym 74, 4127). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.Alef, .Resh, .Yod, .He],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Nun, .Bet, .Lamed, .Tav, .Vav],
    [.Mem, .Shin, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .He, .Het, .Mem, .Vav, .Resh],
    [.Ayin, .Mem, .Dalet],
    [.Alef, .Tsadi, .Lamed, .He],
    [.Vav, .He, .Alef, .Resh, .Yod, .He],
    [.Ayin, .Mem, .Dalet],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Nun, .Bet, .Lamed, .He]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 74 ∧ verseTotal .Hebrew v1_90 = 4127 := ⟨rfl, rfl⟩

/-- 1 Kings 13:25 (Pym 86, 5061). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Lamed, .He],
    [.Mem, .Shin, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Ayin, .Mem, .Dalet],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Nun, .Bet, .Lamed, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.He, .Zayin, .Qof, .NunFinal],
    [.Yod, .Shin, .Bet],
    [.Bet, .He]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 86 ∧ verseTotal .Hebrew v1_91 = 5061 := ⟨rfl, rfl⟩

/-- 1 Kings 13:26 (Pym 99, 6311). -/
def v1_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Yod, .Bet, .Vav],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Mem, .Resh, .He],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Resh, .Yod, .He],
    [.Vav, .Yod, .Shin, .Bet, .Resh, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tav, .He, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 99 ∧ verseTotal .Hebrew v1_92 = 6311 := ⟨rfl, rfl⟩

/-- 1 Kings 13:27 (Pym 34, 1940). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Bet, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Yod, .Het, .Bet, .Shin, .Vav]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 34 ∧ verseTotal .Hebrew v1_93 = 1940 := ⟨rfl, rfl⟩

/-- 1 Kings 13:28 (Pym 79, 4977). -/
def v1_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav, .Vav],
    [.Mem, .Shin, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Het, .Mem, .Vav, .Resh],
    [.Vav, .He, .Alef, .Resh, .Yod, .He],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Nun, .Bet, .Lamed, .He],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Het, .Mem, .Vav, .Resh]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 79 ∧ verseTotal .Hebrew v1_94 = 4977 := ⟨rfl, rfl⟩

/-- 1 Kings 13:29 (Pym 72, 3462). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Het, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Yod, .Bet, .He, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.He, .Zayin, .Qof, .NunFinal],
    [.Lamed, .Samekh, .Pe, .Dalet],
    [.Vav, .Lamed, .Qof, .Bet, .Resh, .Vav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 72 ∧ verseTotal .Hebrew v1_95 = 3462 := ⟨rfl, rfl⟩

/-- 1 Kings 13:30 (Pym 32, 1595). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav, .Vav],
    [.Bet, .Qof, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Vav, .Yod],
    [.Alef, .Het, .Yod]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 32 ∧ verseTotal .Hebrew v1_96 = 1595 := ⟨rfl, rfl⟩

/-- 1 Kings 13:31 (Pym 87, 6559). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Mem, .Vav, .Tav, .Yod],
    [.Vav, .Qof, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Bet, .Qof, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Qof, .Bet, .Vav, .Resh],
    [.Bet, .Vav],
    [.Alef, .Tsadi, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Tav, .Yod, .Vav],
    [.He, .Nun, .Yod, .Het, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Tav, .Yod]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 87 ∧ verseTotal .Hebrew v1_97 = 6559 := ⟨rfl, rfl⟩

/-- 1 Kings 13:32 (Pym 68, 4835). -/
def v1_98 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Yod, .He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Tav, .Yod],
    [.He, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 68 ∧ verseTotal .Hebrew v1_98 = 4835 := ⟨rfl, rfl⟩

/-- 1 Kings 13:33 (Pym 77, 4879). -/
def v1_99 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Shin, .Bet],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Qof, .Tsadi, .Vav, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .He, .Nun, .Yod],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Het, .Pe, .TsadiFinal],
    [.Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Nun, .Yod],
    [.Bet, .Mem, .Vav, .Tav]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 77 ∧ verseTotal .Hebrew v1_99 = 4879 := ⟨rfl, rfl⟩

/-- 1 Kings 13:34 (Pym 49, 2251). -/
def v1_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Lamed, .He, .Kaf, .Het, .Yod, .Dalet],
    [.Vav, .Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 49 ∧ verseTotal .Hebrew v1_100 = 2251 := ⟨rfl, rfl⟩

/-- 1 Kings 14:1 (Pym 21, 928). -/
def v1_101 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Het, .Lamed, .He],
    [.Alef, .Bet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 21 ∧ verseTotal .Hebrew v1_101 = 928 := ⟨rfl, rfl⟩

/-- 1 Kings 14:2 (Pym 91, 6253). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Shin, .Tav, .Vav],
    [.Qof, .Vav, .Mem, .Yod],
    [.Nun, .Alef],
    [.Vav, .He, .Shin, .Tav, .Nun, .Yod, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Yod],
    [.Alef, .Shin, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Shin, .Lamed, .He],
    [.He, .Nun, .He],
    [.Shin, .MemFinal],
    [.Alef, .Het, .Yod, .He],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.He, .Vav, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 91 ∧ verseTotal .Hebrew v1_102 = 6253 := ⟨rfl, rfl⟩

/-- 1 Kings 14:3 (Pym 57, 2929). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Nun, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Qof, .Bet, .Qof],
    [.Dalet, .Bet, .Shin],
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal],
    [.Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Nun, .Ayin, .Resh]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 57 ∧ verseTotal .Hebrew v1_103 = 2929 := ⟨rfl, rfl⟩

/-- 1 Kings 14:4 (Pym 67, 5495). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Shin],
    [.Kaf, .NunFinal],
    [.Alef, .Shin, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Shin, .Lamed, .He],
    [.Vav, .Tav, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Yod, .He],
    [.Vav, .Alef, .Het, .Yod, .He, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Qof, .Mem, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Mem, .Shin, .Yod, .Bet, .Vav]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 67 ∧ verseTotal .Hebrew v1_104 = 5495 := ⟨rfl, rfl⟩

/-- 1 Kings 14:5 (Pym 86, 4026). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .He, .Vav],
    [.He, .Nun, .He],
    [.Alef, .Shin, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .Alef, .He],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .He],
    [.Kaf, .Yod],
    [.Het, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Kaf, .Zayin, .He],
    [.Vav, .Kaf, .Zayin, .He],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Alef, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Tav, .Nun, .Kaf, .Resh, .He]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 86 ∧ verseTotal .Hebrew v1_105 = 4026 := ⟨rfl, rfl⟩

/-- 1 Kings 14:6 (Pym 75, 5167). -/
def v1_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Het, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .He],
    [.Bet, .Alef, .He],
    [.Bet, .Pe, .Tav, .Het],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Alef, .Yod],
    [.Alef, .Shin, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Alef, .Tav],
    [.Mem, .Tav, .Nun, .Kaf, .Resh, .He],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Vav, .Het],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Qof, .Shin, .He]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 75 ∧ verseTotal .Hebrew v1_106 = 5167 := ⟨rfl, rfl⟩

/-- 1 Kings 14:7 (Pym 70, 4744). -/
def v1_107 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Yod, .Mem, .Tav, .Yod, .KafFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav, .Nun, .KafFinal],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 70 ∧ verseTotal .Hebrew v1_107 = 4744 := ⟨rfl, rfl⟩

/-- 1 Kings 14:8 (Pym 87, 6701). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .Yod, .Tav],
    [.Kaf, .Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Resh, .Qof],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 87 ∧ verseTotal .Hebrew v1_108 = 6701 := ⟨rfl, rfl⟩

/-- 1 Kings 14:9 (Pym 74, 6123). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Ayin],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Samekh, .Kaf, .Vav, .Tav],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .Yod],
    [.He, .Shin, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Gimel, .Vav, .KafFinal]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 74 ∧ verseTotal .Hebrew v1_109 = 6123 := ⟨rfl, rfl⟩

/-- 1 Kings 14:10 (Pym 95, 7445). -/
def v1_110 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Mem, .Shin, .Tav, .Yod, .NunFinal],
    [.Bet, .Qof, .Yod, .Resh],
    [.Ayin, .Tsadi, .Vav, .Resh],
    [.Vav, .Ayin, .Zayin, .Vav, .Bet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Ayin, .Resh, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Bet, .Ayin, .Resh],
    [.He, .Gimel, .Lamed, .Lamed],
    [.Ayin, .Dalet],
    [.Tav, .Mem, .Vav]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 95 ∧ verseTotal .Hebrew v1_110 = 7445 := ⟨rfl, rfl⟩

/-- 1 Kings 14:11 (Pym 54, 2895). -/
def v1_111 : VerseOf .Hebrew := [
    [.He, .Mem, .Tav],
    [.Lamed, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Tav],
    [.Bet, .Shin, .Dalet, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 54 ∧ verseTotal .Hebrew v1_111 = 2895 := ⟨rfl, rfl⟩

/-- 1 Kings 14:12 (Pym 36, 2143). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Qof, .Vav, .Mem, .Yod],
    [.Lamed, .Kaf, .Yod],
    [.Lamed, .Bet, .Yod, .Tav, .KafFinal],
    [.Bet, .Bet, .Alef, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.He, .Ayin, .Yod, .Resh, .He],
    [.Vav, .Mem, .Tav],
    [.He, .Yod, .Lamed, .Dalet]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 36 ∧ verseTotal .Hebrew v1_112 = 2143 := ⟨rfl, rfl⟩

/-- 1 Kings 14:13 (Pym 83, 4208). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Pe, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Yod, .Bet, .Alef],
    [.Lamed, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Qof, .Bet, .Resh],
    [.Yod, .Ayin, .NunFinal],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Tet, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 83 ∧ verseTotal .Hebrew v1_113 = 4208 := ⟨rfl, rfl⟩

/-- 1 Kings 14:14 (Pym 53, 3872). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Zayin, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Mem, .He],
    [.Gimel, .MemFinal],
    [.Ayin, .Tav, .He]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 53 ∧ verseTotal .Hebrew v1_114 = 3872 := ⟨rfl, rfl⟩

/-- 1 Kings 14:15 (Pym 115, 9166). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Nun, .Vav, .Dalet],
    [.He, .Qof, .Nun, .He],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .Shin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.He, .Tet, .Vav, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Zayin, .Resh, .MemFinal],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Nun, .He, .Resh],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh, .Yod, .He, .MemFinal],
    [.Mem, .Kaf, .Ayin, .Yod, .Samekh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 115 ∧ verseTotal .Hebrew v1_115 = 9166 := ⟨rfl, rfl⟩

/-- 1 Kings 14:16 (Pym 47, 4220). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Gimel, .Lamed, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 47 ∧ verseTotal .Hebrew v1_116 = 4220 := ⟨rfl, rfl⟩

/-- 1 Kings 14:17 (Pym 45, 4883). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Alef, .Shin, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Bet, .Alef],
    [.Tav, .Resh, .Tsadi, .Tav, .He],
    [.He, .Yod, .Alef],
    [.Bet, .Alef, .He],
    [.Bet, .Samekh, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Mem, .Tav]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 45 ∧ verseTotal .Hebrew v1_117 = 4883 := ⟨rfl, rfl⟩

/-- 1 Kings 14:18 (Pym 55, 2679). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Het, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 55 ∧ verseTotal .Hebrew v1_118 = 2679 := ⟨rfl, rfl⟩

/-- 1 Kings 14:19 (Pym 60, 4385). -/
def v1_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 60 ∧ verseTotal .Hebrew v1_119 = 4385 := ⟨rfl, rfl⟩

/-- 1 Kings 14:20 (Pym 58, 4666). -/
def v1_120 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Nun, .Dalet, .Bet],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 58 ∧ verseTotal .Hebrew v1_120 = 4666 := ⟨rfl, rfl⟩

/-- 1 Kings 14:21 (Pym 120, 8994). -/
def v1_121 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Shin, .Nun, .He],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Nun, .Ayin, .Mem, .He],
    [.He, .Ayin, .Mem, .Nun, .Yod, .Tav]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 120 ∧ verseTotal .Hebrew v1_121 = 8994 := ⟨rfl, rfl⟩

/-- 1 Kings 14:22 (Pym 56, 3834). -/
def v1_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Nun, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 56 ∧ verseTotal .Hebrew v1_122 = 3834 := ⟨rfl, rfl⟩

/-- 1 Kings 14:23 (Pym 53, 3430). -/
def v1_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Mem, .Vav, .Tav],
    [.Vav, .Mem, .Tsadi, .Bet, .Vav, .Tav],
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
theorem v1_123_pair : verseCount .Hebrew v1_123 = 53 ∧ verseTotal .Hebrew v1_123 = 3430 := ⟨rfl, rfl⟩

/-- 1 Kings 14:24 (Pym 54, 3990). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 54 ∧ verseTotal .Hebrew v1_124 = 3990 := ⟨rfl, rfl⟩

/-- 1 Kings 14:25 (Pym 47, 3568). -/
def v1_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Shin, .Vav, .Shin, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 47 ∧ verseTotal .Hebrew v1_125 = 3568 := ⟨rfl, rfl⟩

/-- 1 Kings 14:26 (Pym 69, 5825). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.Lamed, .Qof, .Het],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Gimel, .Nun, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 69 ∧ verseTotal .Hebrew v1_126 = 5825 := ⟨rfl, rfl⟩

/-- 1 Kings 14:27 (Pym 59, 5274). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Tav, .Het, .Tav, .MemFinal],
    [.Mem, .Gimel, .Nun, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .He, .Pe, .Qof, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 59 ∧ verseTotal .Hebrew v1_127 = 5274 := ⟨rfl, rfl⟩

/-- 1 Kings 14:28 (Pym 46, 2469). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Bet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Alef, .Vav, .MemFinal],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Alef],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 46 ∧ verseTotal .Hebrew v1_128 = 2469 := ⟨rfl, rfl⟩

/-- 1 Kings 14:29 (Pym 58, 3569). -/
def v1_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Lamed, .Alef],
    [.He, .Mem, .He],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 58 ∧ verseTotal .Hebrew v1_129 = 3569 := ⟨rfl, rfl⟩

/-- 1 Kings 14:30 (Pym 34, 1476). -/
def v1_130 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 34 ∧ verseTotal .Hebrew v1_130 = 1476 := ⟨rfl, rfl⟩

/-- 1 Kings 14:31 (Pym 69, 4504). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Nun, .Ayin, .Mem, .He],
    [.He, .Ayin, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 69 ∧ verseTotal .Hebrew v1_131 = 4504 := ⟨rfl, rfl⟩

/-- 1 Kings 15:1 (Pym 41, 2556). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 41 ∧ verseTotal .Hebrew v1_132 = 2556 := ⟨rfl, rfl⟩

/-- 1 Kings 15:2 (Pym 36, 3027). -/
def v1_133 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Mem, .Ayin, .Kaf, .He],
    [.Bet, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 36 ∧ verseTotal .Hebrew v1_133 = 3027 := ⟨rfl, rfl⟩

/-- 1 Kings 15:3 (Pym 62, 2355). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Shin, .Lamed, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Kaf, .Lamed, .Bet, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 62 ∧ verseTotal .Hebrew v1_134 = 2355 := ⟨rfl, rfl⟩

/-- 1 Kings 15:4 (Pym 63, 3717). -/
def v1_135 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Nun, .Yod, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Lamed, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 63 ∧ verseTotal .Hebrew v1_135 = 3717 := ⟨rfl, rfl⟩

/-- 1 Kings 15:5 (Pym 63, 4266). -/
def v1_136 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Samekh, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav],
    [.Resh, .Qof],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 63 ∧ verseTotal .Hebrew v1_136 = 4266 := ⟨rfl, rfl⟩

/-- 1 Kings 15:6 (Pym 36, 1465). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Resh, .Het, .Bet, .Ayin, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 36 ∧ verseTotal .Hebrew v1_137 = 1465 := ⟨rfl, rfl⟩

/-- 1 Kings 15:7 (Pym 83, 4357). -/
def v1_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Bet, .Yod, .MemFinal],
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
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Bet, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 83 ∧ verseTotal .Hebrew v1_138 = 4357 := ⟨rfl, rfl⟩

/-- 1 Kings 15:8 (Pym 48, 2997). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Bet, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 48 ∧ verseTotal .Hebrew v1_139 = 2997 := ⟨rfl, rfl⟩

/-- 1 Kings 15:9 (Pym 38, 2633). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 38 ∧ verseTotal .Hebrew v1_140 = 2633 := ⟨rfl, rfl⟩

/-- 1 Kings 15:10 (Pym 43, 3096). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Mem, .Ayin, .Kaf, .He],
    [.Bet, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 43 ∧ verseTotal .Hebrew v1_141 = 3096 := ⟨rfl, rfl⟩

/-- 1 Kings 15:11 (Pym 28, 1184). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Samekh, .Alef],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 28 ∧ verseTotal .Hebrew v1_142 = 1184 := ⟨rfl, rfl⟩

/-- 1 Kings 15:12 (Pym 42, 3274). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .Vav]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 42 ∧ verseTotal .Hebrew v1_143 = 3274 := ⟨rfl, rfl⟩

/-- 1 Kings 15:13 (Pym 70, 6415). -/
def v1_144 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Kaf, .He],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Samekh, .Resh, .He],
    [.Mem, .Gimel, .Bet, .Yod, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Mem, .Pe, .Lamed, .Tsadi, .Tav],
    [.Lamed, .Alef, .Shin, .Resh, .He],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Tav],
    [.Mem, .Pe, .Lamed, .Tsadi, .Tav, .He],
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Bet, .Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 70 ∧ verseTotal .Hebrew v1_144 = 6415 := ⟨rfl, rfl⟩

/-- 1 Kings 15:14 (Pym 37, 1794). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Mem, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Samekh, .Resh, .Vav],
    [.Resh, .Qof],
    [.Lamed, .Bet, .Bet],
    [.Alef, .Samekh, .Alef],
    [.He, .Yod, .He],
    [.Shin, .Lamed, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 37 ∧ verseTotal .Hebrew v1_145 = 1794 := ⟨rfl, rfl⟩

/-- 1 Kings 15:15 (Pym 38, 1993). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Qof, .Dalet, .Shin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 38 ∧ verseTotal .Hebrew v1_146 = 1993 := ⟨rfl, rfl⟩

/-- 1 Kings 15:16 (Pym 39, 1900). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Samekh, .Alef],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .He, .MemFinal]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 39 ∧ verseTotal .Hebrew v1_147 = 1900 := ⟨rfl, rfl⟩

/-- 1 Kings 15:17 (Pym 58, 3563). -/
def v1_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Resh, .Mem, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Tav, .Tav],
    [.Yod, .Tsadi, .Alef],
    [.Vav, .Bet, .Alef],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 58 ∧ verseTotal .Hebrew v1_148 = 3563 := ⟨rfl, rfl⟩

/-- 1 Kings 15:18 (Pym 122, 7405). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Zayin, .He, .Bet],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Bet, .NunFinal],
    [.Tet, .Bet, .Resh, .Mem, .NunFinal],
    [.Bet, .NunFinal],
    [.Het, .Zayin, .Yod, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .Dalet, .Mem, .Shin, .Qof],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 122 ∧ verseTotal .Hebrew v1_149 = 7405 := ⟨rfl, rfl⟩

/-- 1 Kings 15:19 (Pym 83, 5347). -/
def v1_150 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Bet, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Shin, .Het, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Lamed, .KafFinal],
    [.He, .Pe, .Resh, .He],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .He],
    [.Mem, .Ayin, .Lamed, .Yod]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 83 ∧ verseTotal .Hebrew v1_150 = 5347 := ⟨rfl, rfl⟩

/-- 1 Kings 15:20 (Pym 99, 7670). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Ayin, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Pe, .Tav, .Lamed, .Yod]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 99 ∧ verseTotal .Hebrew v1_151 = 7670 := ⟨rfl, rfl⟩

/-- 1 Kings 15:21 (Pym 37, 3056). -/
def v1_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Vav, .Yod, .Het, .Dalet, .Lamed],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Resh, .Mem, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Tav, .Resh, .Tsadi, .He]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 37 ∧ verseTotal .Hebrew v1_152 = 3056 := ⟨rfl, rfl⟩

/-- 1 Kings 15:22 (Pym 91, 5362). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.He, .Shin, .Mem, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Yod, .NunFinal],
    [.Nun, .Qof, .Yod],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Yod],
    [.He, .Resh, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Bet, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Ayin],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 91 ∧ verseTotal .Hebrew v1_153 = 5362 := ⟨rfl, rfl⟩

/-- 1 Kings 15:23 (Pym 99, 6979). -/
def v1_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Samekh, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.He, .Lamed, .Alef],
    [.He, .Mem, .He],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Resh, .Qof],
    [.Lamed, .Ayin, .Tav],
    [.Zayin, .Qof, .Nun, .Tav, .Vav],
    [.Het, .Lamed, .He],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 99 ∧ verseTotal .Hebrew v1_154 = 6979 := ⟨rfl, rfl⟩

/-- 1 Kings 15:24 (Pym 57, 3489). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Samekh, .Alef],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 57 ∧ verseTotal .Hebrew v1_155 = 3489 := ⟨rfl, rfl⟩

/-- 1 Kings 15:25 (Pym 58, 4428). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 58 ∧ verseTotal .Hebrew v1_156 = 4428 := ⟨rfl, rfl⟩

/-- 1 Kings 15:26 (Pym 50, 3048). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Bet, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 50 ∧ verseTotal .Hebrew v1_157 = 3048 := ⟨rfl, rfl⟩

/-- 1 Kings 15:27 (Pym 76, 6287). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Bet, .Gimel, .Bet, .Tav, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Nun, .Dalet, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Tav, .Vav, .NunFinal]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 76 ∧ verseTotal .Hebrew v1_158 = 6287 := ⟨rfl, rfl⟩

/-- 1 Kings 15:28 (Pym 39, 3364). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav, .He, .Vav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 39 ∧ verseTotal .Hebrew v1_159 = 3364 := ⟨rfl, rfl⟩

/-- 1 Kings 15:29 (Pym 81, 4621). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Mem, .Lamed, .Kaf, .Vav],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Mem, .He],
    [.Lamed, .Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Dalet, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Het, .Yod, .He],
    [.He, .Shin, .Yod, .Lamed, .Nun, .Yod]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 81 ∧ verseTotal .Hebrew v1_160 = 4621 := ⟨rfl, rfl⟩

/-- 1 Kings 15:30 (Pym 62, 4685). -/
def v1_161 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Kaf, .Ayin, .Samekh, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Ayin, .Yod, .Samekh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 62 ∧ verseTotal .Hebrew v1_161 = 4685 := ⟨rfl, rfl⟩

/-- 1 Kings 15:31 (Pym 55, 3811). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Dalet, .Bet],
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
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 55 ∧ verseTotal .Hebrew v1_162 = 3811 := ⟨rfl, rfl⟩

/-- 1 Kings 15:32 (Pym 39, 1900). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Samekh, .Alef],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .He, .MemFinal]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 39 ∧ verseTotal .Hebrew v1_163 = 1900 := ⟨rfl, rfl⟩

/-- 1 Kings 15:33 (Pym 59, 4775). -/
def v1_164 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tav, .Resh, .Tsadi, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Shin, .Nun, .He]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 59 ∧ verseTotal .Hebrew v1_164 = 4775 := ⟨rfl, rfl⟩

/-- 1 Kings 15:34 (Pym 51, 3351). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Bet, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 51 ∧ verseTotal .Hebrew v1_165 = 3351 := ⟨rfl, rfl⟩

/-- 1 Kings 16:1 (Pym 33, 1230). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Het, .Nun, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 33 ∧ verseTotal .Hebrew v1_166 = 1230 := ⟨rfl, rfl⟩

/-- 1 Kings 16:2 (Pym 80, 6271). -/
def v1_167 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Yod, .Mem, .Tav, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Pe, .Resh],
    [.Vav, .Alef, .Tav, .Nun, .KafFinal],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Tav, .Het, .Tet, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Nun, .Yod],
    [.Bet, .Het, .Tet, .Alef, .Tav, .MemFinal]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 80 ∧ verseTotal .Hebrew v1_167 = 6271 := ⟨rfl, rfl⟩

/-- 1 Kings 16:3 (Pym 51, 4238). -/
def v1_168 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Kaf, .Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 51 ∧ verseTotal .Hebrew v1_168 = 4238 := ⟨rfl, rfl⟩

/-- 1 Kings 16:4 (Pym 46, 2720). -/
def v1_169 : VerseOf .Hebrew := [
    [.He, .Mem, .Tav],
    [.Lamed, .Bet, .Ayin, .Shin, .Alef],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Tav],
    [.Lamed, .Vav],
    [.Bet, .Shin, .Dalet, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 46 ∧ verseTotal .Hebrew v1_169 = 2720 := ⟨rfl, rfl⟩

/-- 1 Kings 16:5 (Pym 61, 4701). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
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
theorem v1_170_pair : verseCount .Hebrew v1_170 = 61 ∧ verseTotal .Hebrew v1_170 = 4701 := ⟨rfl, rfl⟩

/-- 1 Kings 16:6 (Pym 42, 3279). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Tav, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 42 ∧ verseTotal .Hebrew v1_171 = 3279 := ⟨rfl, rfl⟩

/-- 1 Kings 16:7 (Pym 110, 5813). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Het, .Nun, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Vav],
    [.Bet, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Kaf, .Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 110 ∧ verseTotal .Hebrew v1_172 = 5813 := ⟨rfl, rfl⟩

/-- 1 Kings 16:8 (Pym 56, 5234). -/
def v1_173 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Shin, .Nun, .He],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tav, .Resh, .Tsadi, .He],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 56 ∧ verseTotal .Hebrew v1_173 = 5234 := ⟨rfl, rfl⟩

/-- 1 Kings 16:9 (Pym 65, 6711). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Shin, .Resh],
    [.Mem, .Het, .Tsadi, .Yod, .Tav],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Tav, .Resh, .Tsadi, .He],
    [.Shin, .Tav, .He],
    [.Shin, .Kaf, .Vav, .Resh],
    [.Bet, .Yod, .Tav],
    [.Alef, .Resh, .Tsadi, .Alef],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Bet, .Tav, .Resh, .Tsadi, .He]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 65 ∧ verseTotal .Hebrew v1_174 = 6711 := ⟨rfl, rfl⟩

/-- 1 Kings 16:10 (Pym 55, 3692). -/
def v1_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Bet, .Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 55 ∧ verseTotal .Hebrew v1_175 = 3692 := ⟨rfl, rfl⟩

/-- 1 Kings 16:11 (Pym 63, 4348). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Kaf, .Shin, .Bet, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Shin, .Tav, .Yod, .NunFinal],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .Gimel, .Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Resh, .Ayin, .He, .Vav]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 63 ∧ verseTotal .Hebrew v1_176 = 4348 := ⟨rfl, rfl⟩

/-- 1 Kings 16:12 (Pym 52, 3322). -/
def v1_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Dalet],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .Alef],
    [.He, .Nun, .Bet, .Yod, .Alef]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 52 ∧ verseTotal .Hebrew v1_177 = 3322 := ⟨rfl, rfl⟩

/-- 1 Kings 16:13 (Pym 77, 4718). -/
def v1_178 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Vav, .Tav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Vav, .Het, .Tet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He, .Bet, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 77 ∧ verseTotal .Hebrew v1_178 = 4718 := ⟨rfl, rfl⟩

/-- 1 Kings 16:14 (Pym 56, 3797). -/
def v1_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Lamed, .He],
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
theorem v1_179_pair : verseCount .Hebrew v1_179 = 56 ∧ verseTotal .Hebrew v1_179 = 3797 := ⟨rfl, rfl⟩

/-- 1 Kings 16:15 (Pym 73, 6414). -/
def v1_180 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .He],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Tav, .Resh, .Tsadi, .He],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Het, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Tav, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 73 ∧ verseTotal .Hebrew v1_180 = 6414 := ⟨rfl, rfl⟩

/-- 1 Kings 16:16 (Pym 80, 5195). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Ayin, .MemFinal],
    [.He, .Het, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Shin, .Resh],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Mem, .Het, .Nun, .He]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 80 ∧ verseTotal .Hebrew v1_181 = 5195 := ⟨rfl, rfl⟩

/-- 1 Kings 16:17 (Pym 37, 2762). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Gimel, .Bet, .Tav, .Vav, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Tav, .Resh, .Tsadi, .He]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 37 ∧ verseTotal .Hebrew v1_182 = 2762 := ⟨rfl, rfl⟩

/-- 1 Kings 16:18 (Pym 66, 4567). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Mem, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Alef, .Shin],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 66 ∧ verseTotal .Hebrew v1_183 = 4567 := ⟨rfl, rfl⟩

/-- 1 Kings 16:19 (Pym 69, 5633). -/
def v1_184 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Vav, .Bet, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 69 ∧ verseTotal .Hebrew v1_184 = 5633 := ⟨rfl, rfl⟩

/-- 1 Kings 16:20 (Pym 58, 4793). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Vav, .Qof, .Shin, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Qof, .Shin, .Resh],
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
theorem v1_185_pair : verseCount .Hebrew v1_185 = 58 ∧ verseTotal .Hebrew v1_185 = 4793 := ⟨rfl, rfl⟩

/-- 1 Kings 16:21 (Pym 61, 3188). -/
def v1_186 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Het, .Lamed, .Qof],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Het, .Tsadi, .Yod],
    [.Het, .Tsadi, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Tav, .Bet, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.Gimel, .Yod, .Nun, .Tav],
    [.Lamed, .He, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Vav, .He, .Het, .Tsadi, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Ayin, .Mem, .Resh, .Yod]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 61 ∧ verseTotal .Hebrew v1_186 = 3188 := ⟨rfl, rfl⟩

/-- 1 Kings 16:22 (Pym 58, 4843). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Tav, .Bet, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.Gimel, .Yod, .Nun, .Tav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Tav, .Bet, .Nun, .Yod],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Resh, .Yod]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 58 ∧ verseTotal .Hebrew v1_187 = 4843 := ⟨rfl, rfl⟩

/-- 1 Kings 16:23 (Pym 67, 6932). -/
def v1_188 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Shin, .Nun, .He],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Tav, .Resh, .Tsadi, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 67 ∧ verseTotal .Hebrew v1_188 = 6932 := ⟨rfl, rfl⟩

/-- 1 Kings 16:24 (Pym 76, 7237). -/
def v1_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .NunFinal],
    [.Alef, .Tav],
    [.He, .He, .Resh],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Mem, .Alef, .Tav],
    [.Shin, .Mem, .Resh],
    [.Bet, .Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.He, .He, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Ayin, .Lamed],
    [.Shin, .MemFinal],
    [.Shin, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .He, .Resh],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 76 ∧ verseTotal .Hebrew v1_189 = 7237 := ⟨rfl, rfl⟩

/-- 1 Kings 16:25 (Pym 36, 2207). -/
def v1_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .He],
    [.Ayin, .Mem, .Resh, .Yod],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .Ayin],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 36 ∧ verseTotal .Hebrew v1_190 = 2207 := ⟨rfl, rfl⟩

/-- 1 Kings 16:26 (Pym 71, 3998). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Vav, .Bet, .Het, .Tet, .Alef, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He, .Bet, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 71 ∧ verseTotal .Hebrew v1_191 = 3998 := ⟨rfl, rfl⟩

/-- 1 Kings 16:27 (Pym 66, 5518). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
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
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 66 ∧ verseTotal .Hebrew v1_192 = 5518 := ⟨rfl, rfl⟩

/-- 1 Kings 16:28 (Pym 44, 3103). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 44 ∧ verseTotal .Hebrew v1_193 = 3103 := ⟨rfl, rfl⟩

/-- 1 Kings 16:29 (Pym 91, 6981). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Alef, .Samekh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 91 ∧ verseTotal .Hebrew v1_194 = 6981 := ⟨rfl, rfl⟩

/-- 1 Kings 16:30 (Pym 37, 1980). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Resh, .Yod],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 37 ∧ verseTotal .Hebrew v1_195 = 1980 := ⟨rfl, rfl⟩

/-- 1 Kings 16:31 (Pym 81, 5045). -/
def v1_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Nun, .Qof, .Lamed],
    [.Lamed, .Kaf, .Tav, .Vav],
    [.Bet, .Het, .Tet, .Alef, .Vav, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Bet, .Tav],
    [.Alef, .Tav, .Bet, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Yod, .Dalet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Vav]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 81 ∧ verseTotal .Hebrew v1_196 = 5045 := ⟨rfl, rfl⟩

/-- 1 Kings 16:32 (Pym 31, 2020). -/
def v1_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 31 ∧ verseTotal .Hebrew v1_197 = 2020 := ⟨rfl, rfl⟩

/-- 1 Kings 16:33 (Pym 73, 4928). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .He],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 73 ∧ verseTotal .Hebrew v1_198 = 4928 := ⟨rfl, rfl⟩

/-- 1 Kings 16:34 (Pym 87, 4607). -/
def v1_199 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Bet, .Nun, .He],
    [.Het, .Yod, .Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Yod, .Resh, .Yod, .Het, .He],
    [.Bet, .Alef, .Bet, .Yod, .Resh, .MemFinal],
    [.Bet, .Kaf, .Resh, .Vav],
    [.Yod, .Samekh, .Dalet, .He],
    [.Vav, .Bet, .Shin, .Gimel, .Yod, .Bet],
    [.Tsadi, .Ayin, .Yod, .Resh, .Vav],
    [.He, .Tsadi, .Yod, .Bet],
    [.Dalet, .Lamed, .Tav, .Yod, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 87 ∧ verseTotal .Hebrew v1_199 = 4607 := ⟨rfl, rfl⟩

/-- 1 Kings 17:1 (Pym 90, 4978). -/
def v1_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.He, .Tav, .Shin, .Bet, .Yod],
    [.Mem, .Tav, .Shin, .Bet, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Tet, .Lamed],
    [.Vav, .Mem, .Tet, .Resh],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Dalet, .Bet, .Resh, .Yod]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 90 ∧ verseTotal .Hebrew v1_200 = 4978 := ⟨rfl, rfl⟩

/-- 1 Kings 17:2 (Pym 19, 581). -/
def v1_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 19 ∧ verseTotal .Hebrew v1_201 = 581 := ⟨rfl, rfl⟩

/-- 1 Kings 17:3 (Pym 43, 3693). -/
def v1_202 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Mem, .Zayin, .He],
    [.Vav, .Pe, .Nun, .Yod, .Tav],
    [.Lamed, .KafFinal],
    [.Qof, .Dalet, .Mem, .He],
    [.Vav, .Nun, .Samekh, .Tav, .Resh, .Tav],
    [.Bet, .Nun, .Het, .Lamed],
    [.Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 43 ∧ verseTotal .Hebrew v1_202 = 3693 := ⟨rfl, rfl⟩

/-- 1 Kings 17:4 (Pym 35, 3004). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Mem, .He, .Nun, .Het, .Lamed],
    [.Tav, .Shin, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .Kaf, .Lamed, .Kaf, .Lamed, .KafFinal],
    [.Shin, .MemFinal]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 35 ∧ verseTotal .Hebrew v1_203 = 3004 := ⟨rfl, rfl⟩

/-- 1 Kings 17:5 (Pym 45, 2818). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Nun, .Het, .Lamed],
    [.Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 45 ∧ verseTotal .Hebrew v1_204 = 2818 := ⟨rfl, rfl⟩

/-- 1 Kings 17:6 (Pym 49, 3132). -/
def v1_205 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Bet, .Shin, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Vav, .Bet, .Shin, .Resh],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Vav, .Mem, .NunFinal],
    [.He, .Nun, .Het, .Lamed],
    [.Yod, .Shin, .Tav, .He]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 49 ∧ verseTotal .Hebrew v1_205 = 3132 := ⟨rfl, rfl⟩

/-- 1 Kings 17:7 (Pym 34, 1499). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .Bet, .Shin],
    [.He, .Nun, .Het, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Gimel, .Shin, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 34 ∧ verseTotal .Hebrew v1_206 = 1499 := ⟨rfl, rfl⟩

/-- 1 Kings 17:8 (Pym 19, 581). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 19 ∧ verseTotal .Hebrew v1_207 = 581 := ⟨rfl, rfl⟩

/-- 1 Kings 17:9 (Pym 50, 4218). -/
def v1_208 : VerseOf .Hebrew := [
    [.Qof, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Tsadi, .Resh, .Pe, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Shin, .MemFinal],
    [.He, .Nun, .He],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Shin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Lamed, .Kaf, .Lamed, .Kaf, .Lamed, .KafFinal]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 50 ∧ verseTotal .Hebrew v1_208 = 4218 := ⟨rfl, rfl⟩

/-- 1 Kings 17:10 (Pym 85, 5820). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Tsadi, .Resh, .Pe, .Tav, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Shin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Mem, .Qof, .Shin, .Shin, .Tav],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Het, .Yod],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Tav, .He]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 85 ∧ verseTotal .Hebrew v1_209 = 5820 := ⟨rfl, rfl⟩

/-- 1 Kings 17:11 (Pym 39, 2447). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Het, .Tav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Qof, .Het, .Yod],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Pe, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 39 ∧ verseTotal .Hebrew v1_210 = 2447 := ⟨rfl, rfl⟩

/-- 1 Kings 17:12 (Pym 103, 6633). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Lamed, .Yod],
    [.Mem, .Ayin, .Vav, .Gimel],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .PeFinal],
    [.Qof, .Mem, .Het],
    [.Bet, .Kaf, .Dalet],
    [.Vav, .Mem, .Ayin, .Tet],
    [.Shin, .Mem, .NunFinal],
    [.Bet, .Tsadi, .Pe, .Het, .Tav],
    [.Vav, .He, .Nun, .Nun, .Yod],
    [.Mem, .Qof, .Shin, .Shin, .Tav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Tav, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod, .He, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Vav, .Alef, .Kaf, .Lamed, .Nun, .He, .Vav],
    [.Vav, .Mem, .Tav, .Nun, .Vav]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 103 ∧ verseTotal .Hebrew v1_211 = 6633 := ⟨rfl, rfl⟩

/-- 1 Kings 17:13 (Pym 81, 5025). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Bet, .Alef, .Yod],
    [.Ayin, .Shin, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal],
    [.Alef, .KafFinal],
    [.Ayin, .Shin, .Yod],
    [.Lamed, .Yod],
    [.Mem, .Shin, .MemFinal],
    [.Ayin, .Gimel, .He],
    [.Qof, .Tet, .Nun, .He],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .KafFinal],
    [.Tav, .Ayin, .Shin, .Yod],
    [.Bet, .Alef, .Het, .Resh, .Nun, .He]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 81 ∧ verseTotal .Hebrew v1_212 = 5025 := ⟨rfl, rfl⟩

/-- 1 Kings 17:14 (Pym 72, 4894). -/
def v1_213 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Dalet],
    [.He, .Qof, .Mem, .Het],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Lamed, .He],
    [.Vav, .Tsadi, .Pe, .Het, .Tav],
    [.He, .Shin, .Mem, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Het, .Samekh, .Resh],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Tav, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 72 ∧ verseTotal .Hebrew v1_213 = 4894 := ⟨rfl, rfl⟩

/-- 1 Kings 17:15 (Pym 39, 2529). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Ayin, .Shin, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Yod, .Alef],
    [.Vav, .Bet, .Yod, .Tav, .He],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 39 ∧ verseTotal .Hebrew v1_214 = 2529 := ⟨rfl, rfl⟩

/-- 1 Kings 17:16 (Pym 48, 2968). -/
def v1_215 : VerseOf .Hebrew := [
    [.Kaf, .Dalet],
    [.He, .Qof, .Mem, .Het],
    [.Lamed, .Alef],
    [.Kaf, .Lamed, .Tav, .He],
    [.Vav, .Tsadi, .Pe, .Het, .Tav],
    [.He, .Shin, .Mem, .NunFinal],
    [.Lamed, .Alef],
    [.Het, .Samekh, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 48 ∧ verseTotal .Hebrew v1_215 = 2968 := ⟨rfl, rfl⟩

/-- 1 Kings 17:17 (Pym 66, 3782). -/
def v1_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Het, .Lamed, .He],
    [.Bet, .NunFinal],
    [.He, .Alef, .Shin, .He],
    [.Bet, .Ayin, .Lamed, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .He, .Yod],
    [.Het, .Lamed, .Yod, .Vav],
    [.Het, .Zayin, .Qof],
    [.Mem, .Alef, .Dalet],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Tav, .Resh, .He],
    [.Bet, .Vav],
    [.Nun, .Shin, .Mem, .He]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 66 ∧ verseTotal .Hebrew v1_216 = 3782 := ⟨rfl, rfl⟩

/-- 1 Kings 17:18 (Pym 57, 3480). -/
def v1_217 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Mem, .He],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .He, .Zayin, .Kaf, .Yod, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .Yod],
    [.Vav, .Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 57 ∧ verseTotal .Hebrew v1_217 = 3480 := ⟨rfl, rfl⟩

/-- 1 Kings 17:19 (Pym 67, 3921). -/
def v1_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Tav, .Nun, .Yod],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Vav, .Yod, .Qof, .Het, .He, .Vav],
    [.Mem, .Het, .Yod, .Qof, .He],
    [.Vav, .Yod, .Ayin, .Lamed, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .Lamed, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Bet, .He, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .Tav, .Vav]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 67 ∧ verseTotal .Hebrew v1_218 = 3921 := ⟨rfl, rfl⟩

/-- 1 Kings 17:20 (Pym 65, 4132). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Gimel, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Tav, .Gimel, .Vav, .Resh, .Resh],
    [.Ayin, .Mem, .He],
    [.He, .Resh, .Ayin, .Vav, .Tav],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Bet, .Nun, .He]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 65 ∧ verseTotal .Hebrew v1_219 = 4132 := ⟨rfl, rfl⟩

/-- 1 Kings 17:21 (Pym 65, 3843). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Mem, .Dalet, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Yod, .Lamed, .Dalet],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tav, .Shin, .Bet],
    [.Nun, .Alef],
    [.Nun, .Pe, .Shin],
    [.He, .Yod, .Lamed, .Dalet],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Bet, .Vav]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 65 ∧ verseTotal .Hebrew v1_220 = 3843 := ⟨rfl, rfl⟩

/-- 1 Kings 17:22 (Pym 39, 2271). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Tav, .Shin, .Bet],
    [.Nun, .Pe, .Shin],
    [.He, .Yod, .Lamed, .Dalet],
    [.Ayin, .Lamed],
    [.Qof, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Het, .Yod]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 39 ∧ verseTotal .Hebrew v1_221 = 2271 := ⟨rfl, rfl⟩

/-- 1 Kings 17:23 (Pym 61, 2653). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Yod, .Resh, .Dalet, .He, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Lamed, .Yod, .He],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Resh, .Alef, .Yod],
    [.Het, .Yod],
    [.Bet, .Nun, .KafFinal]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 61 ∧ verseTotal .Hebrew v1_222 = 2653 := ⟨rfl, rfl⟩

/-- 1 Kings 17:24 (Pym 54, 3646). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Ayin, .Tav, .He],
    [.Zayin, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Pe, .Yod, .KafFinal],
    [.Alef, .Mem, .Tav]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 54 ∧ verseTotal .Hebrew v1_223 = 3646 := ⟨rfl, rfl⟩

/-- 1 Kings 18:1 (Pym 75, 3717). -/
def v1_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.He, .Resh, .Alef, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Mem, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 75 ∧ verseTotal .Hebrew v1_224 = 3717 := ⟨rfl, rfl⟩

/-- 1 Kings 18:2 (Pym 35, 1799). -/
def v1_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Lamed, .He, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .He, .Resh, .Ayin, .Bet],
    [.Het, .Zayin, .Qof],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 35 ∧ verseTotal .Hebrew v1_225 = 1799 := ⟨rfl, rfl⟩

/-- 1 Kings 18:3 (Pym 48, 2281). -/
def v1_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.He, .Yod, .He],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 48 ∧ verseTotal .Hebrew v1_226 = 2281 := ⟨rfl, rfl⟩

/-- 1 Kings 18:4 (Pym 77, 3011). -/
def v1_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Ayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.Mem, .Alef, .He],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Bet, .Yod, .Alef, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Mem, .Ayin, .Resh, .He],
    [.Vav, .Kaf, .Lamed, .Kaf, .Lamed, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 77 ∧ verseTotal .Hebrew v1_227 = 3011 := ⟨rfl, rfl⟩

/-- 1 Kings 18:5 (Pym 86, 3177). -/
def v1_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.Lamed, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Vav, .Nun, .Het, .Yod, .He],
    [.Samekh, .Vav, .Samekh],
    [.Vav, .Pe, .Resh, .Dalet],
    [.Vav, .Lamed, .Vav, .Alef],
    [.Nun, .Kaf, .Resh, .Yod, .Tav],
    [.Mem, .He, .Bet, .He, .Mem, .He]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 86 ∧ verseTotal .Hebrew v1_228 = 3177 := ⟨rfl, rfl⟩

/-- 1 Kings 18:6 (Pym 60, 2028). -/
def v1_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Qof, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Bet, .He],
    [.Alef, .Het, .Alef, .Bet],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 60 ∧ verseTotal .Hebrew v1_229 = 2028 := ⟨rfl, rfl⟩

/-- 1 Kings 18:7 (Pym 65, 2625). -/
def v1_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Kaf, .Resh, .He, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Tav, .He],
    [.Zayin, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 65 ∧ verseTotal .Hebrew v1_230 = 2625 := ⟨rfl, rfl⟩

/-- 1 Kings 18:8 (Pym 29, 872). -/
def v1_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Nun, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 29 ∧ verseTotal .Hebrew v1_231 = 872 := ⟨rfl, rfl⟩

/-- 1 Kings 18:9 (Pym 40, 2736). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Het, .Alef, .Bet],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 40 ∧ verseTotal .Hebrew v1_232 = 2736 := ⟨rfl, rfl⟩

/-- 1 Kings 18:10 (Pym 82, 4254). -/
def v1_233 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .MemFinal],
    [.Lamed, .Bet, .Qof, .Shin, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Vav, .He, .Shin, .Bet, .Yod, .Ayin],
    [.Alef, .Tav],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef, .Kaf, .He]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 82 ∧ verseTotal .Hebrew v1_233 = 4254 := ⟨rfl, rfl⟩

/-- 1 Kings 18:11 (Pym 29, 1646). -/
def v1_234 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Tav, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 29 ∧ verseTotal .Hebrew v1_234 = 1646 := ⟨rfl, rfl⟩

/-- 1 Kings 18:12 (Pym 84, 3978). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed, .KafFinal],
    [.Mem, .Alef, .Tav, .KafFinal],
    [.Vav, .Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Alef, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Ayin],
    [.Vav, .Bet, .Alef, .Tav, .Yod],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Alef, .Het, .Alef, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef, .KafFinal],
    [.Vav, .He, .Resh, .Gimel, .Nun, .Yod],
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Nun, .Ayin, .Resh, .Yod]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 84 ∧ verseTotal .Hebrew v1_235 = 3978 := ⟨rfl, rfl⟩

/-- 1 Kings 18:13 (Pym 94, 4854). -/
def v1_236 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.He, .Gimel, .Dalet],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .He, .Resh, .Gimel],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Het, .Bet, .Alef],
    [.Mem, .Nun, .Bet, .Yod, .Alef, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .He],
    [.Alef, .Yod, .Shin],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Mem, .Ayin, .Resh, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Kaf, .Lamed, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 94 ∧ verseTotal .Hebrew v1_236 = 4854 := ⟨rfl, rfl⟩

/-- 1 Kings 18:14 (Pym 35, 1920). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Tav, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .He, .Resh, .Gimel, .Nun, .Yod]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 35 ∧ verseTotal .Hebrew v1_237 = 1920 := ⟨rfl, rfl⟩

/-- 1 Kings 18:15 (Pym 48, 2398). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Dalet, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 48 ∧ verseTotal .Hebrew v1_238 = 2398 := ⟨rfl, rfl⟩

/-- 1 Kings 18:16 (Pym 43, 1826). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 43 ∧ verseTotal .Hebrew v1_239 = 1826 := ⟨rfl, rfl⟩

/-- 1 Kings 18:17 (Pym 47, 2693). -/
def v1_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Alef, .Tav, .He],
    [.Zayin, .He],
    [.Ayin, .Kaf, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 47 ∧ verseTotal .Hebrew v1_240 = 2693 := ⟨rfl, rfl⟩

/-- 1 Kings 18:18 (Pym 64, 4794). -/
def v1_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Bet, .Ayin, .Zayin, .Bet, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 64 ∧ verseTotal .Hebrew v1_241 = 4794 := ⟨rfl, rfl⟩

/-- 1 Kings 18:19 (Pym 89, 6095). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Lamed, .Het],
    [.Qof, .Bet, .TsadiFinal],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.He, .Bet, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Bet, .Yod, .Alef, .Yod],
    [.He, .Alef, .Shin, .Resh, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Kaf, .Lamed, .Yod],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 89 ∧ verseTotal .Hebrew v1_242 = 6095 := ⟨rfl, rfl⟩

/-- 1 Kings 18:20 (Pym 43, 2279). -/
def v1_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .Kaf, .Resh, .Mem, .Lamed]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 43 ∧ verseTotal .Hebrew v1_243 = 2279 := ⟨rfl, rfl⟩

/-- 1 Kings 18:21 (Pym 95, 4827). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Pe, .Samekh, .Het, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Samekh, .Ayin, .Pe, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.He, .Bet, .Ayin, .Lamed],
    [.Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 95 ∧ verseTotal .Hebrew v1_244 = 4827 := ⟨rfl, rfl⟩

/-- 1 Kings 18:22 (Pym 64, 3368). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Vav, .Tav, .Resh, .Tav, .Yod],
    [.Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Vav, .Nun, .Bet, .Yod, .Alef, .Yod],
    [.He, .Bet, .Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 64 ∧ verseTotal .Hebrew v1_245 = 3368 := ⟨rfl, rfl⟩

/-- 1 Kings 18:23 (Pym 100, 6791). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Het, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.He, .Pe, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Yod, .Nun, .Tav, .Het, .He, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .MemFinal]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 100 ∧ verseTotal .Hebrew v1_246 = 6791 := ⟨rfl, rfl⟩

/-- 1 Kings 18:24 (Pym 81, 3883). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Nun, .He],
    [.Bet, .Alef, .Shin],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tet, .Vav, .Bet],
    [.He, .Dalet, .Bet, .Resh]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 81 ∧ verseTotal .Hebrew v1_247 = 3883 := ⟨rfl, rfl⟩

/-- 1 Kings 18:25 (Pym 77, 4649). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Lamed, .Nun, .Bet, .Yod, .Alef, .Yod],
    [.He, .Bet, .Ayin, .Lamed],
    [.Bet, .Het, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Pe, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Resh, .Alef, .Shin, .Nun, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Mem, .Vav]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 77 ∧ verseTotal .Hebrew v1_248 = 4649 := ⟨rfl, rfl⟩

/-- 1 Kings 18:26 (Pym 96, 5990). -/
def v1_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.He, .Bet, .Ayin, .Lamed],
    [.Mem, .He, .Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.He, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Bet, .Ayin, .Lamed],
    [.Ayin, .Nun, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Vav, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Nun, .He],
    [.Vav, .Yod, .Pe, .Samekh, .Het, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 96 ∧ verseTotal .Hebrew v1_249 = 5990 := ⟨rfl, rfl⟩

/-- 1 Kings 18:27 (Pym 85, 3455). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Tav, .Lamed],
    [.Bet, .He, .MemFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Shin, .Yod, .Het],
    [.Vav, .Kaf, .Yod],
    [.Shin, .Yod, .Gimel],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Lamed, .Vav],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Shin, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Qof, .TsadiFinal]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 85 ∧ verseTotal .Hebrew v1_250 = 3455 := ⟨rfl, rfl⟩

/-- 1 Kings 18:28 (Pym 52, 3023). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Tav, .Gimel, .Dalet, .Dalet, .Vav],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.Bet, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Vav, .Bet, .Resh, .Mem, .Het, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 52 ∧ verseTotal .Hebrew v1_251 = 3023 := ⟨rfl, rfl⟩

/-- 1 Kings 18:29 (Pym 54, 2730). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Ayin, .Bet, .Resh],
    [.He, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Vav, .Lamed],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Nun, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Shin, .Bet]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 54 ∧ verseTotal .Hebrew v1_252 = 2730 := ⟨rfl, rfl⟩

/-- 1 Kings 18:30 (Pym 56, 2448). -/
def v1_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Gimel, .Shin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Pe, .Alef],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.He, .He, .Resh, .Vav, .Samekh]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 56 ∧ verseTotal .Hebrew v1_253 = 2448 := ⟨rfl, rfl⟩

/-- 1 Kings 18:31 (Pym 71, 4571). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Bet, .Tet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 71 ∧ verseTotal .Hebrew v1_254 = 4571 := ⟨rfl, rfl⟩

/-- 1 Kings 18:32 (Pym 53, 3279). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Tav, .Ayin, .Lamed, .He],
    [.Kaf, .Bet, .Yod, .Tav],
    [.Samekh, .Alef, .Tav, .Yod, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 53 ∧ verseTotal .Hebrew v1_255 = 3279 := ⟨rfl, rfl⟩

/-- 1 Kings 18:33 (Pym 33, 2753). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Tav, .Het],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 33 ∧ verseTotal .Hebrew v1_256 = 2753 := ⟨rfl, rfl⟩

/-- 1 Kings 18:34 (Pym 68, 4049). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Kaf, .Dalet, .Yod, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Qof, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Shin, .Vav]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 68 ∧ verseTotal .Hebrew v1_257 = 4049 := ⟨rfl, rfl⟩

/-- 1 Kings 18:35 (Pym 34, 1449). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Tav, .Ayin, .Lamed, .He],
    [.Mem, .Lamed, .Alef],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 34 ∧ verseTotal .Hebrew v1_258 = 1449 := ⟨rfl, rfl⟩

/-- 1 Kings 18:36 (Pym 114, 5584). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Bet, .Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 114 ∧ verseTotal .Hebrew v1_259 = 5584 := ⟨rfl, rfl⟩

/-- 1 Kings 18:37 (Pym 57, 3188). -/
def v1_260 : VerseOf .Hebrew := [
    [.Ayin, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Nun, .Nun, .Yod],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.He, .Samekh, .Bet, .Tav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.Alef, .Het, .Resh, .Nun, .Yod, .Tav]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 57 ∧ verseTotal .Hebrew v1_260 = 3188 := ⟨rfl, rfl⟩

/-- 1 Kings 18:38 (Pym 64, 5283). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Lamed],
    [.Alef, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Ayin, .Lamed, .He],
    [.Lamed, .Het, .Kaf, .He]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 64 ∧ verseTotal .Hebrew v1_261 = 5283 := ⟨rfl, rfl⟩

/-- 1 Kings 18:39 (Pym 53, 1320). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 53 ∧ verseTotal .Hebrew v1_262 = 1320 := ⟨rfl, rfl⟩

/-- 1 Kings 18:40 (Pym 76, 4725). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Tav, .Pe, .Shin, .Vav],
    [.Alef, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.He, .Bet, .Ayin, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Mem, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Pe, .Shin, .Vav, .MemFinal],
    [.Vav, .Yod, .Vav, .Resh, .Dalet, .MemFinal],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Het, .Lamed],
    [.Qof, .Yod, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Het, .Tet, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 76 ∧ verseTotal .Hebrew v1_263 = 4725 := ⟨rfl, rfl⟩

/-- 1 Kings 18:41 (Pym 38, 1833). -/
def v1_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Het, .Alef, .Bet],
    [.Ayin, .Lamed, .He],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Tav, .He],
    [.Kaf, .Yod],
    [.Qof, .Vav, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.He, .Gimel, .Shin, .MemFinal]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 38 ∧ verseTotal .Hebrew v1_264 = 1833 := ⟨rfl, rfl⟩

/-- 1 Kings 18:42 (Pym 62, 3658). -/
def v1_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .He],
    [.Alef, .Het, .Alef, .Bet],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Lamed, .Yod, .He, .Vav],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Yod, .Gimel, .He, .Resh],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Pe, .Nun, .Yod, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Resh, .Kaf, .Vav]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 62 ∧ verseTotal .Hebrew v1_265 = 3658 := ⟨rfl, rfl⟩

/-- 1 Kings 18:43 (Pym 60, 2784). -/
def v1_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Ayin, .Lamed, .He],
    [.Nun, .Alef],
    [.He, .Bet, .Tet],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Bet, .Tet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Bet],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 60 ∧ verseTotal .Hebrew v1_266 = 2784 := ⟨rfl, rfl⟩

/-- 1 Kings 18:44 (Pym 72, 3891). -/
def v1_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Bet, .Ayin, .Yod, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Ayin, .Bet],
    [.Qof, .Tet, .Nun, .He],
    [.Kaf, .Kaf, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed, .He],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Samekh, .Resh],
    [.Vav, .Resh, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Tsadi, .Resh, .Kaf, .He],
    [.He, .Gimel, .Shin, .MemFinal]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 72 ∧ verseTotal .Hebrew v1_267 = 3891 := ⟨rfl, rfl⟩

/-- 1 Kings 18:45 (Pym 64, 2749). -/
def v1_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Dalet],
    [.Kaf, .He],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .He],
    [.Vav, .He, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Tav, .Qof, .Dalet, .Resh, .Vav],
    [.Ayin, .Bet, .Yod, .MemFinal],
    [.Vav, .Resh, .Vav, .Het],
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Shin, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Resh, .Kaf, .Bet],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .He]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 64 ∧ verseTotal .Hebrew v1_268 = 2749 := ⟨rfl, rfl⟩

/-- 1 Kings 18:46 (Pym 53, 2394). -/
def v1_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Shin, .Nun, .Samekh],
    [.Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Het, .Alef, .Bet],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Kaf, .He],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .He]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 53 ∧ verseTotal .Hebrew v1_269 = 2394 := ⟨rfl, rfl⟩

/-- 1 Kings 19:1 (Pym 55, 3441). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Alef, .Het, .Alef, .Bet],
    [.Lamed, .Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 55 ∧ verseTotal .Hebrew v1_270 = 3441 := ⟨rfl, rfl⟩

/-- 1 Kings 19:2 (Pym 74, 4547). -/
def v1_271 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .He],
    [.Yod, .Vav, .Samekh, .Pe, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Kaf, .Ayin, .Tav],
    [.Mem, .Het, .Resh],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Kaf, .Nun, .Pe, .Shin],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 74 ∧ verseTotal .Hebrew v1_271 = 4547 := ⟨rfl, rfl⟩

/-- 1 Kings 19:3 (Pym 49, 3202). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Nun, .Het],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 49 ∧ verseTotal .Hebrew v1_272 = 3202 := ⟨rfl, rfl⟩

/-- 1 Kings 19:4 (Pym 86, 6575). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Shin, .Bet],
    [.Tav, .Het, .Tav],
    [.Resh, .Tav, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Bet],
    [.Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Het],
    [.Nun, .Pe, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Alef, .Bet, .Tav, .Yod]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 86 ∧ verseTotal .Hebrew v1_273 = 6575 := ⟨rfl, rfl⟩

/-- 1 Kings 19:5 (Pym 48, 2971). -/
def v1_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Vav, .Yod, .Yod, .Shin, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Resh, .Tav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .He, .Nun, .He],
    [.Zayin, .He],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Nun, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Qof, .Vav, .MemFinal],
    [.Alef, .Kaf, .Vav, .Lamed]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 48 ∧ verseTotal .Hebrew v1_274 = 2971 := ⟨rfl, rfl⟩

/-- 1 Kings 19:6 (Pym 49, 4056). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Tet],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Yod, .Vav],
    [.Ayin, .Gimel, .Tav],
    [.Resh, .Tsadi, .Pe, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Het, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Shin, .Tav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Vav, .Yod, .Shin, .Kaf, .Bet]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 49 ∧ verseTotal .Hebrew v1_275 = 4056 := ⟨rfl, rfl⟩

/-- 1 Kings 19:7 (Pym 44, 2307). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Vav, .MemFinal],
    [.Alef, .Kaf, .Lamed],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.Mem, .Mem, .KafFinal],
    [.He, .Dalet, .Resh, .KafFinal]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 44 ∧ verseTotal .Hebrew v1_276 = 2307 := ⟨rfl, rfl⟩

/-- 1 Kings 19:8 (Pym 64, 2495). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Shin, .Tav, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Kaf, .Het],
    [.He, .Alef, .Kaf, .Yod, .Lamed, .He],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Dalet],
    [.He, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Resh, .Bet]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 64 ∧ verseTotal .Hebrew v1_277 = 2495 := ⟨rfl, rfl⟩

/-- 1 Kings 19:9 (Pym 52, 2016). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Lamed, .NunFinal],
    [.Shin, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Pe, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 52 ∧ verseTotal .Hebrew v1_278 = 2016 := ⟨rfl, rfl⟩

/-- 1 Kings 19:10 (Pym 105, 7533). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Nun, .Alef],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Tav, .Yod, .KafFinal],
    [.He, .Resh, .Samekh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .KafFinal],
    [.He, .Resh, .Gimel, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Alef, .Vav, .Tav, .Resh],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .He]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 105 ∧ verseTotal .Hebrew v1_279 = 7533 := ⟨rfl, rfl⟩

/-- 1 Kings 19:11 (Pym 104, 5559). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Alef],
    [.Vav, .Ayin, .Mem, .Dalet, .Tav],
    [.Bet, .He, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Bet, .Resh],
    [.Vav, .Resh, .Vav, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Het, .Zayin, .Qof],
    [.Mem, .Pe, .Resh, .Qof],
    [.He, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Bet, .Resh],
    [.Samekh, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Bet, .Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Het, .Resh],
    [.He, .Resh, .Vav, .Het],
    [.Resh, .Ayin, .Shin],
    [.Lamed, .Alef],
    [.Bet, .Resh, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 104 ∧ verseTotal .Hebrew v1_280 = 5559 := ⟨rfl, rfl⟩

/-- 1 Kings 19:12 (Pym 36, 2306). -/
def v1_281 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.He, .Resh, .Ayin, .Shin],
    [.Alef, .Shin],
    [.Lamed, .Alef],
    [.Bet, .Alef, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Het, .Resh],
    [.He, .Alef, .Shin],
    [.Qof, .Vav, .Lamed],
    [.Dalet, .Mem, .Mem, .He],
    [.Dalet, .Qof, .He]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 36 ∧ verseTotal .Hebrew v1_281 = 2306 := ⟨rfl, rfl⟩

/-- 1 Kings 19:13 (Pym 71, 3110). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Lamed, .Tet],
    [.Pe, .Nun, .Yod, .Vav],
    [.Bet, .Alef, .Dalet, .Resh, .Tav, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Pe, .Tav, .Het],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Pe, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 71 ∧ verseTotal .Hebrew v1_282 = 3110 := ⟨rfl, rfl⟩

/-- 1 Kings 19:14 (Pym 105, 7533). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Nun, .Alef],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Tav, .Yod, .KafFinal],
    [.He, .Resh, .Samekh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .KafFinal],
    [.He, .Resh, .Gimel, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Alef, .Vav, .Tav, .Resh],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .He]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 105 ∧ verseTotal .Hebrew v1_283 = 7533 := ⟨rfl, rfl⟩

/-- 1 Kings 19:15 (Pym 56, 3728). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Shin, .Vav, .Bet],
    [.Lamed, .Dalet, .Resh, .Kaf, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh, .He],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Bet, .Alef, .Tav],
    [.Vav, .Mem, .Shin, .Het, .Tav],
    [.Alef, .Tav],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 56 ∧ verseTotal .Hebrew v1_284 = 3728 := ⟨rfl, rfl⟩

/-- 1 Kings 19:16 (Pym 64, 5490). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Nun, .Mem, .Shin, .Yod],
    [.Tav, .Mem, .Shin, .Het],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .Tet],
    [.Mem, .Alef, .Bet, .Lamed],
    [.Mem, .Het, .Vav, .Lamed, .He],
    [.Tav, .Mem, .Shin, .Het],
    [.Lamed, .Nun, .Bet, .Yod, .Alef],
    [.Tav, .Het, .Tav, .Yod, .KafFinal]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 64 ∧ verseTotal .Hebrew v1_285 = 5490 := ⟨rfl, rfl⟩

/-- 1 Kings 19:17 (Pym 48, 2221). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Nun, .Mem, .Lamed, .Tet],
    [.Mem, .Het, .Resh, .Bet],
    [.Het, .Zayin, .Alef, .Lamed],
    [.Yod, .Mem, .Yod, .Tav],
    [.Yod, .He, .Vav, .Alef],
    [.Vav, .He, .Nun, .Mem, .Lamed, .Tet],
    [.Mem, .Het, .Resh, .Bet],
    [.Yod, .He, .Vav, .Alef],
    [.Yod, .Mem, .Yod, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 48 ∧ verseTotal .Hebrew v1_286 = 2221 := ⟨rfl, rfl⟩

/-- 1 Kings 19:18 (Pym 59, 4849). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Alef, .Resh, .Tav, .Yod],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Resh, .Ayin, .Vav],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Qof],
    [.Lamed, .Vav]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 59 ∧ verseTotal .Hebrew v1_287 = 4849 := ⟨rfl, rfl⟩

/-- 1 Kings 19:19 (Pym 89, 6108). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .Tet],
    [.Vav, .He, .Vav, .Alef],
    [.Het, .Resh, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Tsadi, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.He, .Ayin, .Shin, .Resh],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Resh, .Tav, .Vav],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 89 ∧ verseTotal .Hebrew v1_288 = 6108 := ⟨rfl, rfl⟩

/-- 1 Kings 19:20 (Pym 77, 4091). -/
def v1_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .Qof, .He],
    [.Nun, .Alef],
    [.Lamed, .Alef, .Bet, .Yod],
    [.Vav, .Lamed, .Alef, .Mem, .Yod],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Shin, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 77 ∧ verseTotal .Hebrew v1_289 = 4091 := ⟨rfl, rfl⟩

/-- 1 Kings 19:21 (Pym 84, 4946). -/
def v1_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Tsadi, .Mem, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .He, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed, .Yod],
    [.He, .Bet, .Qof, .Resh],
    [.Bet, .Shin, .Lamed, .MemFinal],
    [.He, .Bet, .Shin, .Resh],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Tav, .He, .Vav]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 84 ∧ verseTotal .Hebrew v1_290 = 4946 := ⟨rfl, rfl⟩

/-- 1 Kings 20:1 (Pym 70, 4267). -/
def v1_291 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .He]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 70 ∧ verseTotal .Hebrew v1_291 = 4267 := ⟨rfl, rfl⟩

/-- 1 Kings 20:2 (Pym 30, 1459). -/
def v1_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh, .He]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 30 ∧ verseTotal .Hebrew v1_292 = 1459 := ⟨rfl, rfl⟩

/-- 1 Kings 20:3 (Pym 51, 1527). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Kaf, .Samekh, .Pe, .KafFinal],
    [.Vav, .Zayin, .He, .Bet, .KafFinal],
    [.Lamed, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Nun, .Shin, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.He, .Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.He, .MemFinal]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 51 ∧ verseTotal .Hebrew v1_293 = 1527 := ⟨rfl, rfl⟩

/-- 1 Kings 20:4 (Pym 43, 2138). -/
def v1_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 43 ∧ verseTotal .Hebrew v1_294 = 2138 := ⟨rfl, rfl⟩

/-- 1 Kings 20:5 (Pym 71, 4029). -/
def v1_295 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Samekh, .Pe, .KafFinal],
    [.Vav, .Zayin, .He, .Bet, .KafFinal],
    [.Vav, .Nun, .Shin, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Lamed, .Yod],
    [.Tav, .Tav, .NunFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 71 ∧ verseTotal .Hebrew v1_295 = 4029 := ⟨rfl, rfl⟩

/-- 1 Kings 20:6 (Pym 75, 4754). -/
def v1_296 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Kaf, .Ayin, .Tav],
    [.Mem, .Het, .Resh],
    [.Alef, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Het, .Pe, .Shin, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Mem, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het, .Vav]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 75 ∧ verseTotal .Hebrew v1_296 = 4754 := ⟨rfl, rfl⟩

/-- 1 Kings 20:7 (Pym 90, 4757). -/
def v1_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .He],
    [.Zayin, .He],
    [.Mem, .Bet, .Qof, .Shin],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Nun, .Shin, .Yod],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Kaf, .Samekh, .Pe, .Yod],
    [.Vav, .Lamed, .Zayin, .He, .Bet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Nun, .Ayin, .Tav, .Yod],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 90 ∧ verseTotal .Hebrew v1_297 = 4757 := ⟨rfl, rfl⟩

/-- 1 Kings 20:8 (Pym 38, 2035). -/
def v1_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Vav, .Lamed, .Vav, .Alef],
    [.Tav, .Alef, .Bet, .He]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 38 ∧ verseTotal .Hebrew v1_298 = 2035 := ⟨rfl, rfl⟩

/-- 1 Kings 20:9 (Pym 94, 5121). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Vav, .He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .He, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 94 ∧ verseTotal .Hebrew v1_299 = 5121 := ⟨rfl, rfl⟩

/-- 1 Kings 20:10 (Pym 75, 4401). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .Vav, .NunFinal],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .He],
    [.Yod, .Vav, .Samekh, .Pe, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Pe, .Qof],
    [.Ayin, .Pe, .Resh],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Lamed, .Shin, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 75 ∧ verseTotal .Hebrew v1_300 = 4401 := ⟨rfl, rfl⟩

/-- 1 Kings 20:11 (Pym 36, 2501). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Tav, .He, .Lamed, .Lamed],
    [.Het, .Gimel, .Resh],
    [.Kaf, .Mem, .Pe, .Tav, .Het]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 36 ∧ verseTotal .Hebrew v1_301 = 2501 := ⟨rfl, rfl⟩

/-- 1 Kings 20:12 (Pym 67, 3957). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Shin, .Yod, .Mem, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 67 ∧ verseTotal .Hebrew v1_302 = 3957 := ⟨rfl, rfl⟩

/-- 1 Kings 20:13 (Pym 94, 4281). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Nun, .Bet, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Nun, .Gimel, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Resh, .Alef, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Zayin, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 94 ∧ verseTotal .Hebrew v1_303 = 4281 := ⟨rfl, rfl⟩

/-- 1 Kings 20:14 (Pym 66, 3596). -/
def v1_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Alef, .Bet],
    [.Bet, .Mem, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Ayin, .Resh, .Yod],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Alef, .Samekh, .Resh],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tav, .He]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 66 ∧ verseTotal .Hebrew v1_304 = 3596 := ⟨rfl, rfl⟩

/-- 1 Kings 20:15 (Pym 77, 6176). -/
def v1_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Pe, .Qof, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 77 ∧ verseTotal .Hebrew v1_305 = 6176 := ⟨rfl, rfl⟩

/-- 1 Kings 20:16 (Pym 58, 4273). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Shin, .Tav, .He],
    [.Shin, .Kaf, .Vav, .Resh],
    [.Bet, .Samekh, .Kaf, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Zayin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 58 ∧ verseTotal .Hebrew v1_306 = 4273 := ⟨rfl, rfl⟩

/-- 1 Kings 20:17 (Pym 62, 3935). -/
def v1_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 62 ∧ verseTotal .Hebrew v1_307 = 3935 := ⟨rfl, rfl⟩

/-- 1 Kings 20:18 (Pym 47, 2906). -/
def v1_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Tav, .Pe, .Shin, .Vav, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Tav, .Pe, .Shin, .Vav, .MemFinal]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 47 ∧ verseTotal .Hebrew v1_308 = 2906 := ⟨rfl, rfl⟩

/-- 1 Kings 20:19 (Pym 42, 2703). -/
def v1_309 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Vav, .He, .Het, .Yod, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 42 ∧ verseTotal .Hebrew v1_309 = 2703 := ⟨rfl, rfl⟩

/-- 1 Kings 20:20 (Pym 57, 3277). -/
def v1_310 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Yod, .Shin, .Vav],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Lamed, .Tet],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Vav, .Samekh],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 57 ∧ verseTotal .Hebrew v1_310 = 3277 := ⟨rfl, rfl⟩

/-- 1 Kings 20:21 (Pym 44, 2332). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Samekh, .Vav, .Samekh],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .He, .Kaf, .He],
    [.Bet, .Alef, .Resh, .MemFinal],
    [.Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 44 ∧ verseTotal .Hebrew v1_311 = 2332 := ⟨rfl, rfl⟩

/-- 1 Kings 20:22 (Pym 74, 5975). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.He, .Tav, .Het, .Zayin, .Qof],
    [.Vav, .Dalet, .Ayin],
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Tav, .Shin, .Vav, .Bet, .Tav],
    [.He, .Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 74 ∧ verseTotal .Hebrew v1_312 = 5975 := ⟨rfl, rfl⟩

/-- 1 Kings 20:23 (Pym 74, 3068). -/
def v1_313 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Het, .Zayin, .Qof, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Mem, .Yod, .Shin, .Vav, .Resh],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Het, .Zayin, .Qof],
    [.Mem, .He, .MemFinal]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 74 ∧ verseTotal .Hebrew v1_313 = 3068 := ⟨rfl, rfl⟩

/-- 1 Kings 20:24 (Pym 44, 3670). -/
def v1_314 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Ayin, .Shin, .He],
    [.He, .Samekh, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Mem, .Qof, .Mem, .Vav],
    [.Vav, .Shin, .Yod, .MemFinal],
    [.Pe, .Het, .Vav, .Tav],
    [.Tav, .Het, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 44 ∧ verseTotal .Hebrew v1_314 = 3670 := ⟨rfl, rfl⟩

/-- 1 Kings 20:25 (Pym 84, 5001). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Mem, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Het, .Yod, .Lamed],
    [.He, .Nun, .Pe, .Lamed],
    [.Mem, .Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Kaf, .Samekh, .Vav, .Samekh],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Kaf, .Resh, .Kaf, .Bet],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Mem, .Yod, .Shin, .Vav, .Resh],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Het, .Zayin, .Qof],
    [.Mem, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Lamed, .Qof, .Lamed, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .NunFinal]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 84 ∧ verseTotal .Hebrew v1_315 = 5001 := ⟨rfl, rfl⟩

/-- 1 Kings 20:26 (Pym 50, 3542). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Tav, .Shin, .Vav, .Bet, .Tav],
    [.He, .Shin, .Nun, .He],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Pe, .Qof, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 50 ∧ verseTotal .Hebrew v1_316 = 3542 := ⟨rfl, rfl⟩

/-- 1 Kings 20:27 (Pym 75, 4865). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Tav, .Pe, .Qof, .Dalet, .Vav],
    [.Vav, .Kaf, .Lamed, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Gimel, .Dalet, .MemFinal],
    [.Kaf, .Shin, .Nun, .Yod],
    [.Het, .Shin, .Pe, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .MemFinal],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 75 ∧ verseTotal .Hebrew v1_317 = 4865 := ⟨rfl, rfl⟩

/-- 1 Kings 20:28 (Pym 123, 6161). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Resh, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Resh, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 123 ∧ verseTotal .Hebrew v1_318 = 6161 := ⟨rfl, rfl⟩

/-- 1 Kings 20:29 (Pym 81, 4182). -/
def v1_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Alef, .Lamed, .He],
    [.Nun, .Kaf, .Het],
    [.Alef, .Lamed, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Tav, .Qof, .Resh, .Bet],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 81 ∧ verseTotal .Hebrew v1_319 = 4182 := ⟨rfl, rfl⟩

/-- 1 Kings 20:30 (Pym 81, 5103). -/
def v1_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Alef, .Pe, .Qof, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Tav, .Pe, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Nun, .Samekh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Het, .Dalet, .Resh],
    [.Bet, .Het, .Dalet, .Resh]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 81 ∧ verseTotal .Hebrew v1_320 = 5103 := ⟨rfl, rfl⟩

/-- 1 Kings 20:31 (Pym 108, 6168). -/
def v1_321 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Het, .Samekh, .Dalet],
    [.He, .MemFinal],
    [.Nun, .Shin, .Yod, .Mem, .He],
    [.Nun, .Alef],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .Vav],
    [.Vav, .Nun, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Het, .Yod, .He],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 108 ∧ verseTotal .Hebrew v1_321 = 6168 := ⟨rfl, rfl⟩

/-- 1 Kings 20:32 (Pym 91, 4592). -/
def v1_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Gimel, .Resh, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Alef, .Mem, .Resh],
    [.Tav, .Het, .Yod],
    [.Nun, .Alef],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Het, .Yod],
    [.Alef, .Het, .Yod],
    [.He, .Vav, .Alef]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 91 ∧ verseTotal .Hebrew v1_322 = 4592 := ⟨rfl, rfl⟩

/-- 1 Kings 20:33 (Pym 83, 2733). -/
def v1_323 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Nun, .Het, .Shin, .Vav],
    [.Vav, .Yod, .Mem, .He, .Resh, .Vav],
    [.Vav, .Yod, .Het, .Lamed, .Tet, .Vav],
    [.He, .Mem, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Alef, .Vav],
    [.Qof, .Het, .He, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .NunFinal],
    [.He, .Dalet, .Dalet],
    [.Vav, .Yod, .Ayin, .Lamed, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Resh, .Kaf, .Bet, .He]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 83 ∧ verseTotal .Hebrew v1_323 = 2733 := ⟨rfl, rfl⟩

/-- 1 Kings 20:34 (Pym 98, 7991). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Alef, .Bet, .Yod],
    [.Mem, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Shin, .Yod, .Bet],
    [.Vav, .Het, .Vav, .Tsadi, .Vav, .Tav],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Bet, .Dalet, .Mem, .Shin, .Qof],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Lamed, .Het, .KafFinal],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .He, .Vav]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 98 ∧ verseTotal .Hebrew v1_324 = 7991 := ⟨rfl, rfl⟩

/-- 1 Kings 20:35 (Pym 56, 2367). -/
def v1_325 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Kaf, .Yod, .Nun, .Yod],
    [.Nun, .Alef],
    [.Vav, .Yod, .Mem, .Alef, .NunFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .He, .Kaf, .Tav, .Vav]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 56 ∧ verseTotal .Hebrew v1_325 = 2367 := ⟨rfl, rfl⟩

/-- 1 Kings 20:36 (Pym 73, 3447). -/
def v1_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .KafFinal],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Mem, .Alef, .Tav, .Yod],
    [.Vav, .He, .Kaf, .KafFinal],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Alef, .Tsadi, .Lamed, .Vav],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.He, .Alef, .Resh, .Yod, .He],
    [.Vav, .Yod, .Kaf, .He, .Vav]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 73 ∧ verseTotal .Hebrew v1_326 = 3447 := ⟨rfl, rfl⟩

/-- 1 Kings 20:37 (Pym 39, 1709). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Kaf, .Yod, .Nun, .Yod],
    [.Nun, .Alef],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Kaf, .He],
    [.Vav, .Pe, .Tsadi, .Ayin]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 39 ∧ verseTotal .Hebrew v1_327 = 1709 := ⟨rfl, rfl⟩

/-- 1 Kings 20:38 (Pym 41, 2046). -/
def v1_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Tav, .Het, .Pe, .Shin],
    [.Bet, .Alef, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 41 ∧ verseTotal .Hebrew v1_328 = 2046 := ⟨rfl, rfl⟩

/-- 1 Kings 20:39 (Pym 121, 8014). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Bet, .Resh],
    [.Vav, .He, .Vav, .Alef],
    [.Tsadi, .Ayin, .Qof],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Tsadi, .Alef],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Samekh, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Alef, .MemFinal],
    [.He, .Pe, .Qof, .Dalet],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Alef, .Vav],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Tav, .Shin, .Qof, .Vav, .Lamed]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 121 ∧ verseTotal .Hebrew v1_329 = 8014 := ⟨rfl, rfl⟩

/-- 1 Kings 20:40 (Pym 58, 3321). -/
def v1_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Ayin, .Shin, .He],
    [.He, .Nun, .He],
    [.Vav, .He, .Nun, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet, .KafFinal],
    [.Alef, .Tav, .He],
    [.Het, .Resh, .Tsadi, .Tav]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 58 ∧ verseTotal .Hebrew v1_330 = 3321 := ⟨rfl, rfl⟩

/-- 1 Kings 20:41 (Pym 50, 2974). -/
def v1_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .He, .Resh],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Pe, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .Resh],
    [.Alef, .Tav, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 50 ∧ verseTotal .Hebrew v1_331 = 2974 := ⟨rfl, rfl⟩

/-- 1 Kings 20:42 (Pym 63, 5668). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Shin, .Lamed, .Het, .Tav],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Het, .Resh, .Mem, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 63 ∧ verseTotal .Hebrew v1_332 = 5668 := ⟨rfl, rfl⟩

/-- 1 Kings 20:43 (Pym 34, 2258). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Samekh, .Resh],
    [.Vav, .Zayin, .Ayin, .PeFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Mem, .Resh, .Vav, .Nun, .He]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 34 ∧ verseTotal .Hebrew v1_333 = 2258 := ⟨rfl, rfl⟩

/-- 1 Kings 21:1 (Pym 65, 3348). -/
def v1_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .Resh, .MemFinal],
    [.He, .Yod, .He],
    [.Lamed, .Nun, .Bet, .Vav, .Tav],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Yod, .Kaf, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 65 ∧ verseTotal .Hebrew v1_334 = 3348 := ⟨rfl, rfl⟩

/-- 1 Kings 21:2 (Pym 106, 6432). -/
def v1_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Vav, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tav, .Nun, .He],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Resh, .Mem, .KafFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .Gimel, .NunFinal],
    [.Yod, .Resh, .Qof],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Qof, .Resh, .Vav, .Bet],
    [.Alef, .Tsadi, .Lamed],
    [.Bet, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Kaf, .Resh, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Het, .Yod, .Resh],
    [.Zayin, .He]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 106 ∧ verseTotal .Hebrew v1_335 = 6432 := ⟨rfl, rfl⟩

/-- 1 Kings 21:3 (Pym 43, 3149). -/
def v1_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Bet, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Mem, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Alef, .Bet, .Tav, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 43 ∧ verseTotal .Hebrew v1_336 = 3149 := ⟨rfl, rfl⟩

/-- 1 Kings 21:4 (Pym 101, 6540). -/
def v1_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Samekh, .Resh],
    [.Vav, .Zayin, .Ayin, .PeFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Nun, .Bet, .Vav, .Tav],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .Tav, .Vav],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 101 ∧ verseTotal .Hebrew v1_337 = 6540 := ⟨rfl, rfl⟩

/-- 1 Kings 21:5 (Pym 48, 2644). -/
def v1_338 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.Zayin, .He],
    [.Resh, .Vav, .Het, .KafFinal],
    [.Samekh, .Resh, .He],
    [.Vav, .Alef, .Yod, .Nun, .KafFinal],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 48 ∧ verseTotal .Hebrew v1_338 = 2644 := ⟨rfl, rfl⟩

/-- 1 Kings 21:6 (Pym 92, 6630). -/
def v1_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Vav, .Tav],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Tav, .Nun, .He],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Resh, .Mem, .KafFinal],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Alef, .Vav],
    [.Alef, .MemFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Resh, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Resh, .Mem, .Yod]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 92 ∧ verseTotal .Hebrew v1_339 = 6630 := ⟨rfl, rfl⟩

/-- 1 Kings 21:7 (Pym 81, 6217). -/
def v1_340 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Tav, .He],
    [.Ayin, .Tav, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Mem, .Lamed, .Vav, .Kaf, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Vav, .MemFinal],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Tet, .Bet],
    [.Lamed, .Bet, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Resh, .MemFinal],
    [.Nun, .Bet, .Vav, .Tav],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 81 ∧ verseTotal .Hebrew v1_340 = 6217 := ⟨rfl, rfl⟩

/-- 1 Kings 21:8 (Pym 74, 6579). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Tav, .Bet],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Tav, .Het, .Tav, .MemFinal],
    [.Bet, .Het, .Tav, .Mem, .Vav],
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.He, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Resh, .Vav],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Bet, .Vav, .Tav]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 74 ∧ verseTotal .Hebrew v1_341 = 6579 := ⟨rfl, rfl⟩

/-- 1 Kings 21:9 (Pym 42, 3746). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Tav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef, .Vav],
    [.Tsadi, .Vav, .MemFinal],
    [.Vav, .He, .Vav, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Nun, .Bet, .Vav, .Tav],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 42 ∧ verseTotal .Hebrew v1_342 = 3746 := ⟨rfl, rfl⟩

/-- 1 Kings 21:10 (Pym 69, 3371). -/
def v1_343 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Shin, .Yod, .Bet, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Nun, .Gimel, .Dalet, .Vav],
    [.Vav, .Yod, .Ayin, .Dalet, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef, .He, .Vav],
    [.Vav, .Samekh, .Qof, .Lamed, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 69 ∧ verseTotal .Hebrew v1_343 = 3371 := ⟨rfl, rfl⟩

/-- 1 Kings 21:11 (Pym 83, 5947). -/
def v1_344 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .Yod, .Resh, .Vav],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 83 ∧ verseTotal .Hebrew v1_344 = 5947 := ⟨rfl, rfl⟩

/-- 1 Kings 21:12 (Pym 26, 2249). -/
def v1_345 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef, .Vav],
    [.Tsadi, .Vav, .MemFinal],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Nun, .Bet, .Vav, .Tav],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 26 ∧ verseTotal .Hebrew v1_345 = 2249 := ⟨rfl, rfl⟩

/-- 1 Kings 21:13 (Pym 110, 5505). -/
def v1_346 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Shin, .Nun, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Nun, .Gimel, .Dalet, .Vav],
    [.Vav, .Yod, .Ayin, .Dalet, .He, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Alef, .Tav],
    [.Nun, .Bet, .Vav, .Tav],
    [.Nun, .Gimel, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .KafFinal],
    [.Nun, .Bet, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .He, .Vav],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Samekh, .Qof, .Lamed, .He, .Vav],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 110 ∧ verseTotal .Hebrew v1_346 = 5505 := ⟨rfl, rfl⟩

/-- 1 Kings 21:14 (Pym 28, 1816). -/
def v1_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Samekh, .Qof, .Lamed],
    [.Nun, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 28 ∧ verseTotal .Hebrew v1_347 = 1816 := ⟨rfl, rfl⟩

/-- 1 Kings 21:15 (Pym 94, 7154). -/
def v1_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Kaf, .Yod],
    [.Samekh, .Qof, .Lamed],
    [.Nun, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Het, .Alef, .Bet],
    [.Qof, .Vav, .MemFinal],
    [.Resh, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Resh, .MemFinal],
    [.Nun, .Bet, .Vav, .Tav],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Mem, .Alef, .NunFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Nun, .Bet, .Vav, .Tav],
    [.Het, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Tav]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 94 ∧ verseTotal .Hebrew v1_348 = 7154 := ⟨rfl, rfl⟩

/-- 1 Kings 21:16 (Pym 54, 4221). -/
def v1_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Het, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Nun, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Het, .Alef, .Bet],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Alef, .Lamed],
    [.Kaf, .Resh, .MemFinal],
    [.Nun, .Bet, .Vav, .Tav],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Yod],
    [.Lamed, .Resh, .Shin, .Tav, .Vav]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 54 ∧ verseTotal .Hebrew v1_349 = 4221 := ⟨rfl, rfl⟩

/-- 1 Kings 21:17 (Pym 27, 1334). -/
def v1_350 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.He, .Tav, .Shin, .Bet, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 27 ∧ verseTotal .Hebrew v1_350 = 1334 := ⟨rfl, rfl⟩

/-- 1 Kings 21:18 (Pym 55, 5594). -/
def v1_351 : VerseOf .Hebrew := [
    [.Qof, .Vav, .MemFinal],
    [.Resh, .Dalet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.He, .Nun, .He],
    [.Bet, .Kaf, .Resh, .MemFinal],
    [.Nun, .Bet, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet],
    [.Shin, .MemFinal],
    [.Lamed, .Resh, .Shin, .Tav, .Vav]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 55 ∧ verseTotal .Hebrew v1_351 = 5594 := ⟨rfl, rfl⟩

/-- 1 Kings 21:19 (Pym 102, 7208). -/
def v1_352 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Resh, .Tsadi, .Het, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Resh, .Shin, .Tav],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Qof, .Vav],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .MemFinal],
    [.Nun, .Bet, .Vav, .Tav],
    [.Yod, .Lamed, .Qof, .Vav],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Mem, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 102 ∧ verseTotal .Hebrew v1_352 = 7208 := ⟨rfl, rfl⟩

/-- 1 Kings 21:20 (Pym 63, 3833). -/
def v1_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.He, .Mem, .Tsadi, .Alef, .Tav, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.He, .Tav, .Mem, .Kaf, .Resh, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 63 ∧ verseTotal .Hebrew v1_353 = 3833 := ⟨rfl, rfl⟩

/-- 1 Kings 21:21 (Pym 61, 4231). -/
def v1_354 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .Alef, .Het, .Alef, .Bet],
    [.Mem, .Shin, .Tav, .Yod, .NunFinal],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .Ayin, .Tsadi, .Vav, .Resh],
    [.Vav, .Ayin, .Zayin, .Vav, .Bet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 61 ∧ verseTotal .Hebrew v1_354 = 4231 := ⟨rfl, rfl⟩

/-- 1 Kings 21:22 (Pym 66, 6061). -/
def v1_355 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Kaf, .Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Nun, .Bet, .Tet],
    [.Vav, .Kaf, .Bet, .Yod, .Tav],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .He],
    [.Alef, .Lamed],
    [.He, .Kaf, .Ayin, .Samekh],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Ayin, .Samekh, .Tav],
    [.Vav, .Tav, .Het, .Tet, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 66 ∧ verseTotal .Hebrew v1_355 = 6061 := ⟨rfl, rfl⟩

/-- 1 Kings 21:23 (Pym 47, 1615). -/
def v1_356 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Bet, .Het, .Lamed],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 47 ∧ verseTotal .Hebrew v1_356 = 1615 := ⟨rfl, rfl⟩

/-- 1 Kings 21:24 (Pym 44, 2323). -/
def v1_357 : VerseOf .Hebrew := [
    [.He, .Mem, .Tav],
    [.Lamed, .Alef, .Het, .Alef, .Bet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.He, .Kaf, .Lamed, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Tav],
    [.Bet, .Shin, .Dalet, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 44 ∧ verseTotal .Hebrew v1_357 = 2323 := ⟨rfl, rfl⟩

/-- 1 Kings 21:25 (Pym 56, 4933). -/
def v1_358 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Alef, .Het, .Alef, .Bet],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Mem, .Kaf, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Samekh, .Tav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Yod, .Zayin, .Bet, .Lamed],
    [.Alef, .Shin, .Tav, .Vav]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 56 ∧ verseTotal .Hebrew v1_358 = 4933 := ⟨rfl, rfl⟩

/-- 1 Kings 21:26 (Pym 60, 4384). -/
def v1_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Ayin, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Gimel, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 60 ∧ verseTotal .Hebrew v1_359 = 4384 := ⟨rfl, rfl⟩

/-- 1 Kings 21:27 (Pym 66, 3924). -/
def v1_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Het, .Alef, .Bet],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Shin, .Qof],
    [.Ayin, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .Yod, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Bet, .Shin, .Qof],
    [.Vav, .Yod, .He, .Lamed, .KafFinal],
    [.Alef, .Tet]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 66 ∧ verseTotal .Hebrew v1_360 = 3924 := ⟨rfl, rfl⟩

/-- 1 Kings 21:28 (Pym 27, 1334). -/
def v1_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.He, .Tav, .Shin, .Bet, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 27 ∧ verseTotal .Hebrew v1_361 = 1334 := ⟨rfl, rfl⟩

/-- 1 Kings 21:29 (Pym 68, 2912). -/
def v1_362 : VerseOf .Hebrew := [
    [.He, .Resh, .Alef, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Nun, .Ayin],
    [.Alef, .Het, .Alef, .Bet],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Nun, .Ayin],
    [.Mem, .Pe, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Yod],
    [.He, .Resh, .Ayin, .He],
    [.Bet, .Yod, .Mem, .Yod, .Vav],
    [.Bet, .Yod, .Mem, .Yod],
    [.Bet, .Nun, .Vav],
    [.Alef, .Bet, .Yod, .Alef],
    [.He, .Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 68 ∧ verseTotal .Hebrew v1_362 = 2912 := ⟨rfl, rfl⟩

/-- 1 Kings 22:1 (Pym 35, 2450). -/
def v1_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 35 ∧ verseTotal .Hebrew v1_363 = 2450 := ⟨rfl, rfl⟩

/-- 1 Kings 22:2 (Pym 43, 2855). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod, .Tav],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 43 ∧ verseTotal .Hebrew v1_364 = 2855 := ⟨rfl, rfl⟩

/-- 1 Kings 22:3 (Pym 65, 4261). -/
def v1_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Nun, .Vav],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Het, .Shin, .Yod, .MemFinal],
    [.Mem, .Qof, .Het, .Tav],
    [.Alef, .Tav, .He],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 65 ∧ verseTotal .Hebrew v1_365 = 4261 := ⟨rfl, rfl⟩

/-- 1 Kings 22:4 (Pym 82, 4627). -/
def v1_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Tav, .Lamed, .KafFinal],
    [.Alef, .Tav, .Yod],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Kaf, .Ayin, .Mem, .Yod],
    [.Kaf, .Ayin, .Mem, .KafFinal],
    [.Kaf, .Samekh, .Vav, .Samekh, .Yod],
    [.Kaf, .Samekh, .Vav, .Samekh, .Yod, .KafFinal]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 82 ∧ verseTotal .Hebrew v1_366 = 4627 := ⟨rfl, rfl⟩

/-- 1 Kings 22:5 (Pym 39, 2593). -/
def v1_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Resh, .Shin],
    [.Nun, .Alef],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 39 ∧ verseTotal .Hebrew v1_367 = 2593 := ⟨rfl, rfl⟩

/-- 1 Kings 22:6 (Pym 92, 4892). -/
def v1_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Kaf, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.He, .Alef, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .MemFinal],
    [.Alef, .Het, .Dalet, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 92 ∧ verseTotal .Hebrew v1_368 = 4892 := ⟨rfl, rfl⟩

/-- 1 Kings 22:7 (Pym 40, 2035). -/
def v1_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Alef, .Yod, .NunFinal],
    [.Pe, .He],
    [.Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Nun, .Dalet, .Resh, .Shin, .He],
    [.Mem, .Alef, .Vav, .Tav, .Vav]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 40 ∧ verseTotal .Hebrew v1_369 = 2035 := ⟨rfl, rfl⟩

/-- 1 Kings 22:8 (Pym 110, 6309). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Tav, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Shin, .Nun, .Alef, .Tav, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Resh, .Ayin],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Mem, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Alef, .Lamed],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .NunFinal]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 110 ∧ verseTotal .Hebrew v1_370 = 6309 := ⟨rfl, rfl⟩

/-- 1 Kings 22:9 (Pym 43, 2057). -/
def v1_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He, .Resh, .He],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Mem, .Lamed, .He]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 43 ∧ verseTotal .Hebrew v1_371 = 2057 := ⟨rfl, rfl⟩

/-- 1 Kings 22:10 (Pym 87, 5355). -/
def v1_372 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Mem, .Lamed, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Resh, .NunFinal],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Mem, .Tav, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 87 ∧ verseTotal .Hebrew v1_372 = 5355 := ⟨rfl, rfl⟩

/-- 1 Kings 22:11 (Pym 59, 3731). -/
def v1_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He],
    [.Bet, .NunFinal],
    [.Kaf, .Nun, .Ayin, .Nun, .He],
    [.Qof, .Resh, .Nun, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Lamed, .He],
    [.Tav, .Nun, .Gimel, .Het],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Tav, .MemFinal]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 59 ∧ verseTotal .Hebrew v1_373 = 3731 := ⟨rfl, rfl⟩

/-- 1 Kings 22:12 (Pym 50, 2242). -/
def v1_374 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .He],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .He, .Tsadi, .Lamed, .Het],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 50 ∧ verseTotal .Hebrew v1_374 = 2242 := ⟨rfl, rfl⟩

/-- 1 Kings 22:13 (Pym 91, 3555). -/
def v1_375 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Pe, .He],
    [.Alef, .Het, .Dalet],
    [.Tet, .Vav, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Yod],
    [.Nun, .Alef],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 91 ∧ verseTotal .Hebrew v1_375 = 3555 := ⟨rfl, rfl⟩

/-- 1 Kings 22:14 (Pym 42, 2256). -/
def v1_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav, .Vav],
    [.Alef, .Dalet, .Bet, .Resh]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 42 ∧ verseTotal .Hebrew v1_376 = 2256 := ⟨rfl, rfl⟩

/-- 1 Kings 22:15 (Pym 87, 3001). -/
def v1_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.He, .Nun, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .MemFinal],
    [.Nun, .Het, .Dalet, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .He],
    [.Vav, .He, .Tsadi, .Lamed, .Het],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 87 ∧ verseTotal .Hebrew v1_377 = 3001 := ⟨rfl, rfl⟩

/-- 1 Kings 22:16 (Pym 55, 3559). -/
def v1_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Dalet],
    [.Kaf, .Mem, .He],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Mem, .Shin, .Bet, .Ayin, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Resh, .Qof],
    [.Alef, .Mem, .Tav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 55 ∧ verseTotal .Hebrew v1_378 = 3559 := ⟨rfl, rfl⟩

/-- 1 Kings 22:17 (Pym 85, 5450). -/
def v1_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Pe, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He],
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 85 ∧ verseTotal .Hebrew v1_379 = 5450 := ⟨rfl, rfl⟩

/-- 1 Kings 22:18 (Pym 54, 3051). -/
def v1_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Vav, .Alef],
    [.Yod, .Tav, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Resh, .Ayin]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 54 ∧ verseTotal .Hebrew v1_380 = 3051 := ⟨rfl, rfl⟩

/-- 1 Kings 22:19 (Pym 69, 3899). -/
def v1_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Mem, .Shin, .Mem, .Alef, .Lamed, .Vav]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 69 ∧ verseTotal .Hebrew v1_381 = 3899 := ⟨rfl, rfl⟩

/-- 1 Kings 22:20 (Pym 56, 2814). -/
def v1_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod],
    [.Yod, .Pe, .Tav, .He],
    [.Alef, .Tav],
    [.Alef, .Het, .Alef, .Bet],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Bet, .Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Zayin, .He],
    [.Bet, .Kaf, .He],
    [.Vav, .Zayin, .He],
    [.Alef, .Mem, .Resh],
    [.Bet, .Kaf, .He]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 56 ∧ verseTotal .Hebrew v1_382 = 2814 := ⟨rfl, rfl⟩

/-- 1 Kings 22:21 (Pym 50, 1884). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Resh, .Vav, .Het],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Alef, .Pe, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Mem, .He]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 50 ∧ verseTotal .Hebrew v1_383 = 1884 := ⟨rfl, rfl⟩

/-- 1 Kings 22:22 (Pym 55, 4014). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tsadi, .Alef],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Resh, .Vav, .Het],
    [.Shin, .Qof, .Resh],
    [.Bet, .Pe, .Yod],
    [.Kaf, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tav, .Pe, .Tav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Tsadi, .Alef],
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 55 ∧ verseTotal .Hebrew v1_384 = 4014 := ⟨rfl, rfl⟩

/-- 1 Kings 22:23 (Pym 49, 2795). -/
def v1_385 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Vav, .Het],
    [.Shin, .Qof, .Resh],
    [.Bet, .Pe, .Yod],
    [.Kaf, .Lamed],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Resh, .Ayin, .He]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 49 ∧ verseTotal .Hebrew v1_385 = 2795 := ⟨rfl, rfl⟩

/-- 1 Kings 22:24 (Pym 66, 3373). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Kaf, .Nun, .Ayin, .Nun, .He],
    [.Vav, .Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod],
    [.Zayin, .He],
    [.Ayin, .Bet, .Resh],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Tav, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Vav, .Tav, .KafFinal]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 66 ∧ verseTotal .Hebrew v1_386 = 3373 := ⟨rfl, rfl⟩

/-- 1 Kings 22:25 (Pym 43, 2084). -/
def v1_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.He, .Nun, .KafFinal],
    [.Resh, .Alef, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Alef],
    [.Het, .Dalet, .Resh],
    [.Bet, .Het, .Dalet, .Resh],
    [.Lamed, .He, .Het, .Bet, .He]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 43 ∧ verseTotal .Hebrew v1_387 = 2084 := ⟨rfl, rfl⟩

/-- 1 Kings 22:26 (Pym 54, 3230). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Vav, .He, .Shin, .Yod, .Bet, .He, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Mem, .NunFinal],
    [.Shin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 54 ∧ verseTotal .Hebrew v1_388 = 3230 := ⟨rfl, rfl⟩

/-- 1 Kings 22:27 (Pym 60, 3223). -/
def v1_389 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Bet, .Yod, .Tav],
    [.He, .Kaf, .Lamed, .Alef],
    [.Vav, .He, .Alef, .Kaf, .Yod, .Lamed, .He, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Het, .TsadiFinal],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Het, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Yod],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 60 ∧ verseTotal .Hebrew v1_389 = 3223 := ⟨rfl, rfl⟩

/-- 1 Kings 22:28 (Pym 52, 2981). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod, .Kaf, .Yod, .He, .Vav],
    [.Alef, .MemFinal],
    [.Shin, .Vav, .Bet],
    [.Tav, .Shin, .Vav, .Bet],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 52 ∧ verseTotal .Hebrew v1_390 = 2981 := ⟨rfl, rfl⟩

/-- 1 Kings 22:29 (Pym 34, 2030). -/
def v1_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 34 ∧ verseTotal .Hebrew v1_391 = 2030 := ⟨rfl, rfl⟩

/-- 1 Kings 22:30 (Pym 72, 4624). -/
def v1_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.He, .Tav, .Het, .Pe, .Shin],
    [.Vav, .Bet, .Alef],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Bet, .Shin],
    [.Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Vav, .Yod, .Tav, .Het, .Pe, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 72 ∧ verseTotal .Hebrew v1_392 = 4624 := ⟨rfl, rfl⟩

/-- 1 Kings 22:31 (Pym 75, 6140). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Tav],
    [.Qof, .Tet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 75 ∧ verseTotal .Hebrew v1_393 = 6140 := ⟨rfl, rfl⟩

/-- 1 Kings 22:32 (Pym 70, 4287). -/
def v1_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .He, .Mem, .He],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Samekh, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 70 ∧ verseTotal .Hebrew v1_394 = 4287 := ⟨rfl, rfl⟩

/-- 1 Kings 22:33 (Pym 43, 2694). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 43 ∧ verseTotal .Hebrew v1_395 = 2694 := ⟨rfl, rfl⟩

/-- 1 Kings 22:34 (Pym 86, 5407). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Mem, .Shin, .KafFinal],
    [.Bet, .Qof, .Shin, .Tav],
    [.Lamed, .Tav, .Mem, .Vav],
    [.Vav, .Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.He, .Dalet, .Bet, .Qof, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Shin, .Resh, .Yod, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Resh, .Kaf, .Bet, .Vav],
    [.He, .Pe, .KafFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Yod],
    [.Mem, .NunFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Kaf, .Yod],
    [.He, .Het, .Lamed, .Yod, .Tav, .Yod]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 86 ∧ verseTotal .Hebrew v1_396 = 5407 := ⟨rfl, rfl⟩

/-- 1 Kings 22:35 (Pym 70, 3003). -/
def v1_397 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Lamed, .He],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.He, .Yod, .He],
    [.Mem, .Ayin, .Mem, .Dalet],
    [.Bet, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Nun, .Kaf, .Het],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Dalet, .MemFinal],
    [.He, .Mem, .Kaf, .He],
    [.Alef, .Lamed],
    [.Het, .Yod, .Qof],
    [.He, .Resh, .Kaf, .Bet]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 70 ∧ verseTotal .Hebrew v1_397 = 3003 := ⟨rfl, rfl⟩

/-- 1 Kings 22:36 (Pym 44, 2865). -/
def v1_398 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.He, .Resh, .Nun, .He],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Kaf, .Bet, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 44 ∧ verseTotal .Hebrew v1_398 = 2865 := ⟨rfl, rfl⟩

/-- 1 Kings 22:37 (Pym 36, 2590). -/
def v1_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 36 ∧ verseTotal .Hebrew v1_399 = 2590 := ⟨rfl, rfl⟩
