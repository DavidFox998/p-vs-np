/-!
# The Tapestry — Tanakh 14-Ezek, part 2 of 4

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


/-- Ezekiel 18:16 (Pym 50, 1949). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.He, .Vav, .Nun, .He],
    [.Het, .Bet, .Lamed],
    [.Lamed, .Alef],
    [.Het, .Bet, .Lamed],
    [.Vav, .Gimel, .Zayin, .Lamed, .He],
    [.Lamed, .Alef],
    [.Gimel, .Zayin, .Lamed],
    [.Lamed, .Het, .Mem, .Vav],
    [.Lamed, .Resh, .Ayin, .Bet],
    [.Nun, .Tav, .NunFinal],
    [.Vav, .Ayin, .Resh, .Vav, .MemFinal],
    [.Kaf, .Samekh, .He],
    [.Bet, .Gimel, .Dalet]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 50 ∧ verseTotal .Hebrew v1_0 = 1949 := ⟨rfl, rfl⟩

/-- Ezekiel 18:17 (Pym 66, 4161). -/
def v1_1 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Nun, .Yod],
    [.He, .Shin, .Yod, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Nun, .Shin, .KafFinal],
    [.Vav, .Tav, .Resh, .Bet, .Yod, .Tav],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Ayin, .Shin, .He],
    [.Bet, .Het, .Qof, .Vav, .Tav, .Yod],
    [.He, .Lamed, .KafFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Het, .Yod, .He],
    [.Yod, .Het, .Yod, .He]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 66 ∧ verseTotal .Hebrew v1_1 = 4161 := ⟨rfl, rfl⟩

/-- Ezekiel 18:18 (Pym 51, 3202). -/
def v1_2 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Qof],
    [.Ayin, .Shin, .Qof],
    [.Gimel, .Zayin, .Lamed],
    [.Gimel, .Zayin, .Lamed],
    [.Alef, .Het],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.Ayin, .Shin, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Tav],
    [.Bet, .Ayin, .Vav, .Nun, .Vav]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 51 ∧ verseTotal .Hebrew v1_2 = 3202 := ⟨rfl, rfl⟩

/-- Ezekiel 18:19 (Pym 67, 4851). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Mem, .Dalet, .Ayin],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.He, .Bet, .NunFinal],
    [.Bet, .Ayin, .Vav, .NunFinal],
    [.He, .Alef, .Bet],
    [.Vav, .He, .Bet, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Qof, .Vav, .Tav, .Yod],
    [.Shin, .Mem, .Resh],
    [.Vav, .Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Het, .Yod, .He],
    [.Yod, .Het, .Yod, .He]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 67 ∧ verseTotal .Hebrew v1_3 = 4851 := ⟨rfl, rfl⟩

/-- Ezekiel 18:20 (Pym 78, 6207). -/
def v1_4 : VerseOf .Hebrew := [
    [.He, .Nun, .Pe, .Shin],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.He, .Yod, .Alef],
    [.Tav, .Mem, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Bet, .Ayin, .Vav, .NunFinal],
    [.He, .Alef, .Bet],
    [.Vav, .Alef, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Bet, .Ayin, .Vav, .NunFinal],
    [.He, .Bet, .NunFinal],
    [.Tsadi, .Dalet, .Qof, .Tav],
    [.He, .Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Resh, .Shin, .Ayin, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .He, .Yod, .He]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 78 ∧ verseTotal .Hebrew v1_4 = 6207 := ⟨rfl, rfl⟩

/-- Ezekiel 18:21 (Pym 64, 5398). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Shin, .Ayin],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Vav, .Bet],
    [.Mem, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Qof, .Vav, .Tav, .Yod],
    [.Vav, .Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Het, .Yod, .He],
    [.Yod, .Het, .Yod, .He],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 64 ∧ verseTotal .Hebrew v1_5 = 5398 := ⟨rfl, rfl⟩

/-- Ezekiel 18:22 (Pym 38, 3213). -/
def v1_6 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Zayin, .Kaf, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .Het, .Yod, .He]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 38 ∧ verseTotal .Hebrew v1_6 = 3213 := ⟨rfl, rfl⟩

/-- Ezekiel 18:23 (Pym 44, 2227). -/
def v1_7 : VerseOf .Hebrew := [
    [.He, .Het, .Pe, .TsadiFinal],
    [.Alef, .Het, .Pe, .TsadiFinal],
    [.Mem, .Vav, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .Shin, .Vav, .Bet, .Vav],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Het, .Yod, .He]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 44 ∧ verseTotal .Hebrew v1_7 = 2227 := ⟨rfl, rfl⟩

/-- Ezekiel 18:24 (Pym 100, 8943). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Vav, .Bet],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Resh, .Shin, .Ayin],
    [.Yod, .Ayin, .Shin, .He],
    [.Vav, .Het, .Yod],
    [.Kaf, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh, .Nun, .He],
    [.Bet, .Mem, .Ayin, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Vav, .Bet, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Bet, .MemFinal],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 100 ∧ verseTotal .Hebrew v1_8 = 8943 := ⟨rfl, rfl⟩

/-- Ezekiel 18:25 (Pym 60, 4504). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .NunFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Dalet, .Resh, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .NunFinal],
    [.He, .Lamed, .Alef],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .Nun, .Vav]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 60 ∧ verseTotal .Hebrew v1_9 = 4504 := ⟨rfl, rfl⟩

/-- Ezekiel 18:26 (Pym 44, 3688). -/
def v1_10 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Vav, .Bet],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Lamed],
    [.Vav, .Mem, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Ayin, .Vav, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 44 ∧ verseTotal .Hebrew v1_10 = 3688 := ⟨rfl, rfl⟩

/-- Ezekiel 18:27 (Pym 46, 4680). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Vav, .Bet],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Resh, .Shin, .Ayin, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Yod, .Het, .Yod, .He]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 46 ∧ verseTotal .Hebrew v1_11 = 4680 := ⟨rfl, rfl⟩

/-- Ezekiel 18:28 (Pym 37, 2522). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .He],
    [.Vav, .Yod, .Shin, .Vav, .Bet],
    [.Mem, .Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Het, .Yod, .Vav],
    [.Yod, .Het, .Yod, .He],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 37 ∧ verseTotal .Hebrew v1_12 = 2522 := ⟨rfl, rfl⟩

/-- Ezekiel 18:29 (Pym 61, 4556). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .NunFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Dalet, .Resh, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .Nun, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Alef],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .NunFinal]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 61 ∧ verseTotal .Hebrew v1_13 = 4556 := ⟨rfl, rfl⟩

/-- Ezekiel 18:30 (Pym 77, 4619). -/
def v1_14 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Alef, .Shin, .Pe, .Tet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Vav, .Bet, .Vav],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Ayin, .Vav, .NunFinal]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 77 ∧ verseTotal .Hebrew v1_14 = 4619 := ⟨rfl, rfl⟩

/-- Ezekiel 18:31 (Pym 68, 6218). -/
def v1_15 : VerseOf .Hebrew := [
    [.He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Shin, .Ayin, .Tav, .MemFinal],
    [.Bet, .MemFinal],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Het, .Dalet, .Shin],
    [.Vav, .Resh, .Vav, .Het],
    [.Het, .Dalet, .Shin, .He],
    [.Vav, .Lamed, .Mem, .He],
    [.Tav, .Mem, .Tav, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 68 ∧ verseTotal .Hebrew v1_15 = 6218 := ⟨rfl, rfl⟩

/-- Ezekiel 18:32 (Pym 36, 1674). -/
def v1_16 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Het, .Pe, .TsadiFinal],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Mem, .Tav],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.Vav, .Het, .Yod, .Vav]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 36 ∧ verseTotal .Hebrew v1_16 = 1674 := ⟨rfl, rfl⟩

/-- Ezekiel 19:1 (Pym 22, 1821). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Shin, .Alef],
    [.Qof, .Yod, .Nun, .He],
    [.Alef, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 22 ∧ verseTotal .Hebrew v1_17 = 1821 := ⟨rfl, rfl⟩

/-- Ezekiel 19:2 (Pym 44, 3381). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Mem, .He],
    [.Alef, .Mem, .KafFinal],
    [.Lamed, .Bet, .Yod, .Alef],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Resh, .Bet, .Tsadi, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Resh, .Bet, .Tav, .He],
    [.Gimel, .Vav, .Resh, .Yod, .He]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 44 ∧ verseTotal .Hebrew v1_18 = 3381 := ⟨rfl, rfl⟩

/-- Ezekiel 19:3 (Pym 37, 1901). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Mem, .Gimel, .Resh, .Yod, .He],
    [.Kaf, .Pe, .Yod, .Resh],
    [.He, .Yod, .He],
    [.Vav, .Yod, .Lamed, .Mem, .Dalet],
    [.Lamed, .Tet, .Resh, .PeFinal],
    [.Tet, .Resh, .PeFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 37 ∧ verseTotal .Hebrew v1_19 = 1901 := ⟨rfl, rfl⟩

/-- Ezekiel 19:4 (Pym 44, 2918). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Shin, .Het, .Tav, .MemFinal],
    [.Nun, .Tav, .Pe, .Shin],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Bet, .Het, .Het, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 44 ∧ verseTotal .Hebrew v1_20 = 2918 := ⟨rfl, rfl⟩

/-- Ezekiel 19:5 (Pym 41, 3505). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Nun, .Vav, .Het, .Lamed, .He],
    [.Alef, .Bet, .Dalet, .He],
    [.Tav, .Qof, .Vav, .Tav, .He],
    [.Vav, .Tav, .Qof, .Het],
    [.Alef, .Het, .Dalet],
    [.Mem, .Gimel, .Resh, .Yod, .He],
    [.Kaf, .Pe, .Yod, .Resh],
    [.Shin, .Mem, .Tav, .He, .Vav]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 41 ∧ verseTotal .Hebrew v1_21 = 3505 := ⟨rfl, rfl⟩

/-- Ezekiel 19:6 (Pym 40, 2640). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Kaf, .Pe, .Yod, .Resh],
    [.He, .Yod, .He],
    [.Vav, .Yod, .Lamed, .Mem, .Dalet],
    [.Lamed, .Tet, .Resh, .PeFinal],
    [.Tet, .Resh, .PeFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 40 ∧ verseTotal .Hebrew v1_22 = 2640 := ⟨rfl, rfl⟩

/-- Ezekiel 19:7 (Pym 44, 3194). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.He, .Het, .Resh, .Yod, .Bet],
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Alef, .He],
    [.Mem, .Qof, .Vav, .Lamed],
    [.Shin, .Alef, .Gimel, .Tav, .Vav]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 44 ∧ verseTotal .Hebrew v1_23 = 3194 := ⟨rfl, rfl⟩

/-- Ezekiel 19:8 (Pym 47, 4509). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Mem, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Vav, .Yod, .Pe, .Resh, .Shin, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Shin, .Tav, .MemFinal],
    [.Bet, .Shin, .Het, .Tav, .MemFinal],
    [.Nun, .Tav, .Pe, .Shin]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 47 ∧ verseTotal .Hebrew v1_24 = 4509 := ⟨rfl, rfl⟩

/-- Ezekiel 19:9 (Pym 68, 3217). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .He, .Vav],
    [.Bet, .Samekh, .Vav, .Gimel, .Resh],
    [.Bet, .Het, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Yod, .Bet, .Alef, .He, .Vav],
    [.Bet, .Mem, .Tsadi, .Dalet, .Vav, .Tav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 68 ∧ verseTotal .Hebrew v1_25 = 3217 := ⟨rfl, rfl⟩

/-- Ezekiel 19:10 (Pym 42, 2519). -/
def v1_26 : VerseOf .Hebrew := [
    [.Alef, .Mem, .KafFinal],
    [.Kaf, .Gimel, .Pe, .NunFinal],
    [.Bet, .Dalet, .Mem, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Shin, .Tav, .Vav, .Lamed, .He],
    [.Pe, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Nun, .Pe, .He],
    [.He, .Yod, .Tav, .He],
    [.Mem, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 42 ∧ verseTotal .Hebrew v1_26 = 2519 := ⟨rfl, rfl⟩

/-- Ezekiel 19:11 (Pym 62, 3927). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .He],
    [.Mem, .Tet, .Vav, .Tav],
    [.Ayin, .Zayin],
    [.Alef, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Tav, .Gimel, .Bet, .He],
    [.Qof, .Vav, .Mem, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Bet, .Gimel, .Bet, .He, .Vav],
    [.Bet, .Resh, .Bet],
    [.Dalet, .Lamed, .Yod, .Tav, .Yod, .Vav]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 62 ∧ verseTotal .Hebrew v1_27 = 3927 := ⟨rfl, rfl⟩

/-- Ezekiel 19:12 (Pym 60, 4853). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .Shin],
    [.Bet, .Het, .Mem, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.He, .Shin, .Lamed, .Kaf, .He],
    [.Vav, .Resh, .Vav, .Het],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.He, .Vav, .Bet, .Yod, .Shin],
    [.Pe, .Resh, .Yod, .He],
    [.He, .Tav, .Pe, .Resh, .Qof, .Vav],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Mem, .Tet, .He],
    [.Ayin, .Zayin, .He],
    [.Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .Tav, .He, .Vav]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 60 ∧ verseTotal .Hebrew v1_28 = 4853 := ⟨rfl, rfl⟩

/-- Ezekiel 19:13 (Pym 25, 2005). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Tav, .Vav, .Lamed, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Yod, .He],
    [.Vav, .Tsadi, .Mem, .Alef]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 25 ∧ verseTotal .Hebrew v1_29 = 2005 := ⟨rfl, rfl⟩

/-- Ezekiel 19:14 (Pym 59, 2973). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Alef, .Shin],
    [.Mem, .Mem, .Tet, .He],
    [.Bet, .Dalet, .Yod, .He],
    [.Pe, .Resh, .Yod, .He],
    [.Alef, .Kaf, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .He],
    [.Mem, .Tet, .He],
    [.Ayin, .Zayin],
    [.Shin, .Bet, .Tet],
    [.Lamed, .Mem, .Shin, .Vav, .Lamed],
    [.Qof, .Yod, .Nun, .He],
    [.He, .Yod, .Alef],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Qof, .Yod, .Nun, .He]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 59 ∧ verseTotal .Hebrew v1_30 = 2973 := ⟨rfl, rfl⟩

/-- Ezekiel 20:1 (Pym 66, 5078). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Bet, .Het, .Mem, .Shin, .Yod],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 66 ∧ verseTotal .Hebrew v1_31 = 5078 := ⟨rfl, rfl⟩

/-- Ezekiel 20:2 (Pym 18, 575). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 18 ∧ verseTotal .Hebrew v1_32 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 20:3 (Pym 81, 4833). -/
def v1_33 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Dalet, .Resh, .Shin],
    [.Alef, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Dalet, .Resh, .Shin],
    [.Lamed, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 81 ∧ verseTotal .Hebrew v1_33 = 4833 := ⟨rfl, rfl⟩

/-- Ezekiel 20:4 (Pym 37, 3995). -/
def v1_34 : VerseOf .Hebrew := [
    [.He, .Tav, .Shin, .Pe, .Tet],
    [.Alef, .Tav, .MemFinal],
    [.He, .Tav, .Shin, .Pe, .Vav, .Tet],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .MemFinal]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 37 ∧ verseTotal .Hebrew v1_34 = 3995 := ⟨rfl, rfl⟩

/-- Ezekiel 20:5 (Pym 99, 4850). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Bet, .Het, .Resh, .Yod],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Shin, .Alef],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Zayin, .Resh, .Ayin],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Alef, .Vav, .Dalet, .Ayin],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Alef],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 99 ∧ verseTotal .Hebrew v1_35 = 4850 := ⟨rfl, rfl⟩

/-- Ezekiel 20:6 (Pym 75, 5397). -/
def v1_36 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Tsadi, .Bet, .Yod],
    [.He, .Yod, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 75 ∧ verseTotal .Hebrew v1_36 = 5397 := ⟨rfl, rfl⟩

/-- Ezekiel 20:7 (Pym 59, 2804). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Vav, .Bet, .Gimel, .Lamed, .Vav, .Lamed, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Tet, .Mem, .Alef, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 59 ∧ verseTotal .Hebrew v1_37 = 2804 := ⟨rfl, rfl⟩

/-- Ezekiel 20:8 (Pym 103, 6601). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Resh, .Vav],
    [.Bet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Vav],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Shin, .Pe, .KafFinal],
    [.Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Lamed, .Vav, .Tav],
    [.Alef, .Pe, .Yod],
    [.Bet, .He, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 103 ∧ verseTotal .Hebrew v1_38 = 6601 := ⟨rfl, rfl⟩

/-- Ezekiel 20:9 (Pym 77, 4920). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Shin],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .Yod],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Het, .Lamed],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Vav, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 77 ∧ verseTotal .Hebrew v1_39 = 4920 := ⟨rfl, rfl⟩

/-- Ezekiel 20:10 (Pym 28, 1197). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 28 ∧ verseTotal .Hebrew v1_40 = 1197 := ⟨rfl, rfl⟩

/-- Ezekiel 20:11 (Pym 53, 4699). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Qof, .Vav, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.He, .Vav, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Het, .Yod],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 53 ∧ verseTotal .Hebrew v1_41 = 4699 := ⟨rfl, rfl⟩

/-- Ezekiel 20:12 (Pym 56, 4691). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .Tav, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin, .MemFinal]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 56 ∧ verseTotal .Hebrew v1_42 = 4691 := ⟨rfl, rfl⟩

/-- Ezekiel 20:13 (Pym 107, 8196). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Resh, .Vav],
    [.Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Het, .Qof, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Het, .Yod],
    [.Bet, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tav, .Tav, .Yod],
    [.Het, .Lamed, .Lamed, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Shin, .Pe, .KafFinal],
    [.Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Kaf, .Lamed, .Vav, .Tav, .MemFinal]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 107 ∧ verseTotal .Hebrew v1_43 = 8196 := ⟨rfl, rfl⟩

/-- Ezekiel 20:14 (Pym 47, 2939). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .Yod],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Het, .Lamed],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 47 ∧ verseTotal .Hebrew v1_44 = 2939 := ⟨rfl, rfl⟩

/-- Ezekiel 20:15 (Pym 73, 5504). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Bet, .Yod, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Tsadi, .Bet, .Yod],
    [.He, .Yod, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 73 ∧ verseTotal .Hebrew v1_45 = 5504 := ⟨rfl, rfl⟩

/-- Ezekiel 20:16 (Pym 62, 3847). -/
def v1_46 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Qof, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .Tav, .Yod],
    [.Het, .Lamed, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Lamed, .KafFinal]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 62 ∧ verseTotal .Hebrew v1_46 = 3847 := ⟨rfl, rfl⟩

/-- Ezekiel 20:17 (Pym 38, 3134). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Samekh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Shin, .Het, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 38 ∧ verseTotal .Hebrew v1_47 = 3134 := ⟨rfl, rfl⟩

/-- Ezekiel 20:18 (Pym 67, 4212). -/
def v1_48 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Het, .Vav, .Qof, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Bet, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Tet, .Mem, .Alef, .Vav]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 67 ∧ verseTotal .Hebrew v1_48 = 4212 := ⟨rfl, rfl⟩

/-- Ezekiel 20:19 (Pym 42, 2996). -/
def v1_49 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Bet, .Het, .Qof, .Vav, .Tav, .Yod],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Shin, .Mem, .Resh, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 42 ∧ verseTotal .Hebrew v1_49 = 2996 := ⟨rfl, rfl⟩

/-- Ezekiel 20:20 (Pym 51, 3336). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .Tav, .Yod],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 51 ∧ verseTotal .Hebrew v1_50 = 3336 := ⟨rfl, rfl⟩

/-- Ezekiel 20:21 (Pym 112, 8879). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Resh, .Vav],
    [.Bet, .Yod],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Het, .Qof, .Vav, .Tav, .Yod],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Het, .Yod],
    [.Bet, .He, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .Tav, .Yod],
    [.Het, .Lamed, .Lamed, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Shin, .Pe, .KafFinal],
    [.Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Lamed, .Vav, .Tav],
    [.Alef, .Pe, .Yod],
    [.Bet, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 112 ∧ verseTotal .Hebrew v1_51 = 8879 := ⟨rfl, rfl⟩

/-- Ezekiel 20:22 (Pym 60, 4489). -/
def v1_52 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Alef, .Ayin, .Shin],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .Yod],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Het, .Lamed],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 60 ∧ verseTotal .Hebrew v1_52 = 4489 := ⟨rfl, rfl⟩

/-- Ezekiel 20:23 (Pym 52, 4125). -/
def v1_53 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .He, .Pe, .Yod, .TsadiFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Zayin, .Resh, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 52 ∧ verseTotal .Hebrew v1_53 = 4125 := ⟨rfl, rfl⟩

/-- Ezekiel 20:24 (Pym 60, 4171). -/
def v1_54 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Het, .Qof, .Vav, .Tav, .Yod],
    [.Mem, .Alef, .Samekh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .Tav, .Yod],
    [.Het, .Lamed, .Lamed, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.He, .Yod, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 60 ∧ verseTotal .Hebrew v1_54 = 4171 := ⟨rfl, rfl⟩

/-- Ezekiel 20:25 (Pym 40, 1898). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Het, .Qof, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 40 ∧ verseTotal .Hebrew v1_55 = 1898 := ⟨rfl, rfl⟩

/-- Ezekiel 20:26 (Pym 59, 4258). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tet, .Mem, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Mem, .Tav, .Nun, .Vav, .Tav, .MemFinal],
    [.Bet, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Kaf, .Lamed],
    [.Pe, .Tet, .Resh],
    [.Resh, .Het, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Mem, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 59 ∧ verseTotal .Hebrew v1_56 = 4258 := ⟨rfl, rfl⟩

/-- Ezekiel 20:27 (Pym 75, 4288). -/
def v1_57 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Dalet],
    [.Zayin, .Alef, .Tav],
    [.Gimel, .Dalet, .Pe, .Vav],
    [.Alef, .Vav, .Tav, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Mem, .Ayin, .Lamed, .MemFinal],
    [.Bet, .Yod],
    [.Mem, .Ayin, .Lamed]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 75 ∧ verseTotal .Hebrew v1_57 = 4288 := ⟨rfl, rfl⟩

/-- Ezekiel 20:28 (Pym 123, 8988). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Ayin, .He],
    [.Resh, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Ayin, .Bet, .Tav],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Kaf, .Ayin, .Samekh],
    [.Qof, .Resh, .Bet, .Nun, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Vav, .Het, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Samekh, .Yod, .Kaf, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 123 ∧ verseTotal .Hebrew v1_58 = 8988 := ⟨rfl, rfl⟩

/-- Ezekiel 20:29 (Pym 47, 2621). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .He],
    [.He, .Bet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .He],
    [.Bet, .Mem, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 47 ∧ verseTotal .Hebrew v1_59 = 2621 := ⟨rfl, rfl⟩

/-- Ezekiel 20:30 (Pym 69, 4307). -/
def v1_60 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 69 ∧ verseTotal .Hebrew v1_60 = 4307 := ⟨rfl, rfl⟩

/-- Ezekiel 20:31 (Pym 95, 5840). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Alef, .Tav],
    [.Mem, .Tav, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Resh, .Shin],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Alef, .Dalet, .Resh, .Shin],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 95 ∧ verseTotal .Hebrew v1_61 = 5840 := ⟨rfl, rfl⟩

/-- Ezekiel 20:32 (Pym 64, 5049). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Resh, .Vav, .Het, .Kaf, .MemFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Nun, .He, .Yod, .He],
    [.Kaf, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Ayin, .TsadiFinal],
    [.Vav, .Alef, .Bet, .NunFinal]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 64 ∧ verseTotal .Hebrew v1_62 = 5049 := ⟨rfl, rfl⟩

/-- Ezekiel 20:33 (Pym 58, 1579). -/
def v1_63 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Bet, .Het, .Mem, .He],
    [.Shin, .Pe, .Vav, .Kaf, .He],
    [.Alef, .Mem, .Lamed, .Vav, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 58 ∧ verseTotal .Hebrew v1_63 = 1579 := ⟨rfl, rfl⟩

/-- Ezekiel 20:34 (Pym 75, 5283). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Vav, .Tsadi, .Tav, .MemFinal],
    [.Bet, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Bet, .Het, .Mem, .He],
    [.Shin, .Pe, .Vav, .Kaf, .He]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 75 ∧ verseTotal .Hebrew v1_64 = 5283 := ⟨rfl, rfl⟩

/-- Ezekiel 20:35 (Pym 44, 3374). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Pe, .Tet, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Shin, .MemFinal],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 44 ∧ verseTotal .Hebrew v1_65 = 3374 := ⟨rfl, rfl⟩

/-- Ezekiel 20:36 (Pym 53, 4272). -/
def v1_66 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Pe, .Tet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Alef, .Shin, .Pe, .Tet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 53 ∧ verseTotal .Hebrew v1_66 = 4272 := ⟨rfl, rfl⟩

/-- Ezekiel 20:37 (Pym 38, 4482). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Bet, .Tet],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Mem, .Samekh, .Resh, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 38 ∧ verseTotal .Hebrew v1_67 = 4482 := ⟨rfl, rfl⟩

/-- Ezekiel 20:38 (Pym 78, 4462). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Vav, .Tav, .Yod],
    [.Mem, .Kaf, .MemFinal],
    [.He, .Mem, .Resh, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Vav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Bet, .Yod],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Gimel, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 78 ∧ verseTotal .Hebrew v1_68 = 4462 := ⟨rfl, rfl⟩

/-- Ezekiel 20:39 (Pym 97, 6030). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Vav],
    [.Lamed, .Kaf, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Het, .Resh],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .Nun, .Kaf, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Het, .Lamed, .Lamed, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Mem, .Tav, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 97 ∧ verseTotal .Hebrew v1_69 = 6030 := ⟨rfl, rfl⟩

/-- Ezekiel 20:40 (Pym 106, 9410). -/
def v1_70 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .He, .Resh],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .MemFinal],
    [.Yod, .Ayin, .Bet, .Dalet, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .MemFinal],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Dalet, .Resh, .Vav, .Shin],
    [.Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Mem, .Shin, .Alef, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 106 ∧ verseTotal .Hebrew v1_70 = 9410 := ⟨rfl, rfl⟩

/-- Ezekiel 20:41 (Pym 82, 6123). -/
def v1_71 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Yod, .Het],
    [.Nun, .Yod, .Het, .Het],
    [.Alef, .Resh, .Tsadi, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .He, .Vav, .Tsadi, .Yod, .Alef, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Tsadi, .Tav, .MemFinal],
    [.Bet, .MemFinal],
    [.Vav, .Nun, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 82 ∧ verseTotal .Hebrew v1_71 = 6123 := ⟨rfl, rfl⟩

/-- Ezekiel 20:42 (Pym 70, 5920). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Bet, .Yod, .Alef, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 70 ∧ verseTotal .Hebrew v1_72 = 5920 := ⟨rfl, rfl⟩

/-- Ezekiel 20:43 (Pym 71, 6790). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .Mem, .Alef, .Tav, .MemFinal],
    [.Bet, .MemFinal],
    [.Vav, .Nun, .Qof, .Tet, .Tav, .MemFinal],
    [.Bet, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Resh, .Ayin, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 71 ∧ verseTotal .Hebrew v1_73 = 6790 := ⟨rfl, rfl⟩

/-- Ezekiel 20:44 (Pym 83, 6052). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Shin, .Vav, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Kaf, .Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.He, .Nun, .Shin, .Het, .Tav, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 83 ∧ verseTotal .Hebrew v1_74 = 6052 := ⟨rfl, rfl⟩

/-- Ezekiel 21:1 (Pym 18, 575). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 18 ∧ verseTotal .Hebrew v1_75 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 21:2 (Pym 47, 2461). -/
def v1_76 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Tav, .Yod, .Mem, .Nun, .He],
    [.Vav, .He, .Tet, .PeFinal],
    [.Alef, .Lamed],
    [.Dalet, .Resh, .Vav, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Resh],
    [.He, .Shin, .Dalet, .He],
    [.Nun, .Gimel, .Bet]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 47 ∧ verseTotal .Hebrew v1_76 = 2461 := ⟨rfl, rfl⟩

/-- Ezekiel 21:3 (Pym 107, 6403). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Yod, .Ayin, .Resh],
    [.He, .Nun, .Gimel, .Bet],
    [.Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Tsadi, .Yod, .Tav],
    [.Bet, .KafFinal],
    [.Alef, .Shin],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Bet, .KafFinal],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Lamed, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Yod, .Bet, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He],
    [.Lamed, .He, .Bet, .Tav],
    [.Shin, .Lamed, .He, .Bet, .Tav],
    [.Vav, .Nun, .Tsadi, .Resh, .Bet, .Vav],
    [.Bet, .He],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Tsadi, .Pe, .Vav, .Nun, .He]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 107 ∧ verseTotal .Hebrew v1_77 = 6403 := ⟨rfl, rfl⟩

/-- Ezekiel 21:4 (Pym 30, 2027). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Resh, .Tav, .Yod, .He],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Bet, .He]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 30 ∧ verseTotal .Hebrew v1_78 = 2027 := ⟨rfl, rfl⟩

/-- Ezekiel 21:5 (Pym 40, 1608). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .He],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.He, .Lamed, .Alef],
    [.Mem, .Mem, .Shin, .Lamed],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 40 ∧ verseTotal .Hebrew v1_79 = 1608 := ⟨rfl, rfl⟩

/-- Ezekiel 21:6 (Pym 18, 575). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 18 ∧ verseTotal .Hebrew v1_80 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 21:7 (Pym 48, 2930). -/
def v1_81 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Tet, .PeFinal],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 48 ∧ verseTotal .Hebrew v1_81 = 2930 := ⟨rfl, rfl⟩

/-- Ezekiel 21:8 (Pym 65, 5105). -/
def v1_82 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .Resh, .Bet, .Yod],
    [.Mem, .Tav, .Ayin, .Resh, .He],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Resh, .Shin, .Ayin]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 65 ∧ verseTotal .Hebrew v1_82 = 5105 := ⟨rfl, rfl⟩

/-- Ezekiel 21:9 (Pym 52, 4576). -/
def v1_83 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Resh, .Shin, .Ayin],
    [.Lamed, .Kaf, .NunFinal],
    [.Tav, .Tsadi, .Alef],
    [.Het, .Resh, .Bet, .Yod],
    [.Mem, .Tav, .Ayin, .Resh, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 52 ∧ verseTotal .Hebrew v1_83 = 4576 := ⟨rfl, rfl⟩

/-- Ezekiel 21:10 (Pym 43, 3031). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .Resh, .Bet, .Yod],
    [.Mem, .Tav, .Ayin, .Resh, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Bet],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 43 ∧ verseTotal .Hebrew v1_84 = 3031 := ⟨rfl, rfl⟩

/-- Ezekiel 21:11 (Pym 43, 3211). -/
def v1_85 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Alef, .Nun, .Het],
    [.Bet, .Shin, .Bet, .Resh, .Vav, .NunFinal],
    [.Mem, .Tav, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Resh, .Yod, .Resh, .Vav, .Tav],
    [.Tav, .Alef, .Nun, .Het],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 43 ∧ verseTotal .Hebrew v1_85 = 3211 := ⟨rfl, rfl⟩

/-- Ezekiel 21:12 (Pym 110, 5164). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Alef, .Tav, .He],
    [.Nun, .Alef, .Nun, .Het],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Vav, .Ayin, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef, .He],
    [.Vav, .Nun, .Mem, .Samekh],
    [.Kaf, .Lamed],
    [.Lamed, .Bet],
    [.Vav, .Resh, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Kaf, .He, .Tav, .He],
    [.Kaf, .Lamed],
    [.Resh, .Vav, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Tav, .Lamed, .Kaf, .Nun, .He],
    [.Mem, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Bet, .Alef, .He],
    [.Vav, .Nun, .He, .Yod, .Tav, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 110 ∧ verseTotal .Hebrew v1_86 = 5164 := ⟨rfl, rfl⟩

/-- Ezekiel 21:13 (Pym 18, 575). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 18 ∧ verseTotal .Hebrew v1_87 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 21:14 (Pym 45, 2131). -/
def v1_88 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Mem, .Resh],
    [.Het, .Resh, .Bet],
    [.Het, .Resh, .Bet],
    [.He, .Vav, .Het, .Dalet, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Resh, .Vav, .Tet, .He]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 45 ∧ verseTotal .Hebrew v1_88 = 2131 := ⟨rfl, rfl⟩

/-- Ezekiel 21:15 (Pym 51, 2808). -/
def v1_89 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tet, .Bet, .Het],
    [.Tet, .Bet, .Het],
    [.He, .Vav, .Het, .Dalet, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Yod, .He],
    [.Lamed, .He],
    [.Bet, .Resh, .Qof],
    [.Mem, .Resh, .Tet, .He],
    [.Alef, .Vav],
    [.Nun, .Shin, .Yod, .Shin],
    [.Shin, .Bet, .Tet],
    [.Bet, .Nun, .Yod],
    [.Mem, .Alef, .Samekh, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 51 ∧ verseTotal .Hebrew v1_89 = 2808 := ⟨rfl, rfl⟩

/-- Ezekiel 21:16 (Pym 52, 4070). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Mem, .Resh, .Tet, .He],
    [.Lamed, .Tav, .Pe, .Shin],
    [.Bet, .Kaf, .PeFinal],
    [.He, .Yod, .Alef],
    [.He, .Vav, .Het, .Dalet, .He],
    [.Het, .Resh, .Bet],
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Resh, .Tet, .He],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Vav, .Tav, .He],
    [.Bet, .Yod, .Dalet],
    [.He, .Vav, .Resh, .Gimel]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 52 ∧ verseTotal .Hebrew v1_90 = 4070 := ⟨rfl, rfl⟩

/-- Ezekiel 21:17 (Pym 71, 3566). -/
def v1_91 : VerseOf .Hebrew := [
    [.Zayin, .Ayin, .Qof],
    [.Vav, .He, .Yod, .Lamed, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Ayin, .Mem, .Yod],
    [.He, .Yod, .Alef],
    [.Bet, .Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Gimel, .Vav, .Resh, .Yod],
    [.Alef, .Lamed],
    [.Het, .Resh, .Bet],
    [.He, .Yod, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Kaf, .NunFinal],
    [.Samekh, .Pe, .Qof],
    [.Alef, .Lamed],
    [.Yod, .Resh, .KafFinal]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 71 ∧ verseTotal .Hebrew v1_91 = 3566 := ⟨rfl, rfl⟩

/-- Ezekiel 21:18 (Pym 36, 1280). -/
def v1_92 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Het, .NunFinal],
    [.Vav, .Mem, .He],
    [.Alef, .MemFinal],
    [.Gimel, .MemFinal],
    [.Shin, .Bet, .Tet],
    [.Mem, .Alef, .Samekh, .Tav],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 36 ∧ verseTotal .Hebrew v1_92 = 1280 := ⟨rfl, rfl⟩

/-- Ezekiel 21:19 (Pym 66, 3982). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Vav, .He, .KafFinal],
    [.Kaf, .PeFinal],
    [.Alef, .Lamed],
    [.Kaf, .PeFinal],
    [.Vav, .Tav, .Kaf, .Pe, .Lamed],
    [.Het, .Resh, .Bet],
    [.Shin, .Lamed, .Yod, .Shin, .Tav, .He],
    [.Het, .Resh, .Bet],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.Het, .Resh, .Bet],
    [.Het, .Lamed, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Het, .Dalet, .Resh, .Tav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 66 ∧ verseTotal .Hebrew v1_93 = 3982 := ⟨rfl, rfl⟩

/-- Ezekiel 21:20 (Pym 62, 4125). -/
def v1_94 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Lamed, .Mem, .Vav, .Gimel],
    [.Lamed, .Bet],
    [.Vav, .He, .Resh, .Bet, .He],
    [.He, .Mem, .Kaf, .Shin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Bet, .Het, .Tav],
    [.Het, .Resh, .Bet],
    [.Alef, .Het],
    [.Ayin, .Shin, .Vav, .Yod, .He],
    [.Lamed, .Bet, .Resh, .Qof],
    [.Mem, .Ayin, .Tet, .He],
    [.Lamed, .Tet, .Bet, .Het]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 62 ∧ verseTotal .Hebrew v1_94 = 4125 := ⟨rfl, rfl⟩

/-- Ezekiel 21:21 (Pym 34, 2039). -/
def v1_95 : VerseOf .Hebrew := [
    [.He, .Tav, .Alef, .Het, .Dalet, .Yod],
    [.He, .Yod, .Mem, .Nun, .Yod],
    [.He, .Shin, .Yod, .Mem, .Yod],
    [.He, .Shin, .Mem, .Yod, .Lamed, .Yod],
    [.Alef, .Nun, .He],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Ayin, .Dalet, .Vav, .Tav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 34 ∧ verseTotal .Hebrew v1_95 = 2039 := ⟨rfl, rfl⟩

/-- Ezekiel 21:22 (Pym 39, 2027). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Kaf, .He],
    [.Kaf, .Pe, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Pe, .Yod],
    [.Vav, .He, .Nun, .Het, .Tav, .Yod],
    [.Het, .Mem, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 39 ∧ verseTotal .Hebrew v1_96 = 2027 := ⟨rfl, rfl⟩

/-- Ezekiel 21:23 (Pym 18, 575). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 18 ∧ verseTotal .Hebrew v1_97 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 21:24 (Pym 71, 4245). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Het, .Resh, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Dalet],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Dalet],
    [.Bet, .Resh, .Alef],
    [.Bet, .Resh, .Alef, .Shin],
    [.Dalet, .Resh, .KafFinal],
    [.Ayin, .Yod, .Resh],
    [.Bet, .Resh, .Alef]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 71 ∧ verseTotal .Hebrew v1_98 = 4245 := ⟨rfl, rfl⟩

/-- Ezekiel 21:25 (Pym 46, 3782). -/
def v1_99 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Het, .Resh, .Bet],
    [.Alef, .Tav],
    [.Resh, .Bet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Tsadi, .Vav, .Resh, .He]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 46 ∧ verseTotal .Hebrew v1_99 = 3782 := ⟨rfl, rfl⟩

/-- Ezekiel 21:26 (Pym 64, 3848). -/
def v1_100 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .MemFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.Shin, .Nun, .Yod],
    [.He, .Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Qof, .Samekh, .MemFinal],
    [.Qof, .Samekh, .MemFinal],
    [.Qof, .Lamed, .Qof, .Lamed],
    [.Bet, .Het, .Tsadi, .Yod, .MemFinal],
    [.Shin, .Alef, .Lamed],
    [.Bet, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Resh, .Alef, .He],
    [.Bet, .Kaf, .Bet, .Dalet]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 64 ∧ verseTotal .Hebrew v1_100 = 3848 := ⟨rfl, rfl⟩

/-- Ezekiel 21:27 (Pym 82, 6105). -/
def v1_101 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.He, .Yod, .He],
    [.He, .Qof, .Samekh, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Tav, .Het],
    [.Pe, .He],
    [.Bet, .Resh, .Tsadi, .Het],
    [.Lamed, .He, .Resh, .Yod, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Pe, .KafFinal],
    [.Samekh, .Lamed, .Lamed, .He],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Dalet, .Yod, .Qof]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 82 ∧ verseTotal .Hebrew v1_101 = 6105 := ⟨rfl, rfl⟩

/-- Ezekiel 21:28 (Pym 51, 3292). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Qof, .Samekh, .Vav, .MemFinal],
    [.Shin, .Vav, .Alef],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Shin, .Bet, .Ayin, .Yod],
    [.Shin, .Bet, .Ayin, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Zayin, .Kaf, .Yod, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.Lamed, .He, .Tav, .Pe, .Shin]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 51 ∧ verseTotal .Hebrew v1_102 = 3292 := ⟨rfl, rfl⟩

/-- Ezekiel 21:29 (Pym 85, 5545). -/
def v1_103 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.He, .Zayin, .Kaf, .Resh, .Kaf, .MemFinal],
    [.Ayin, .Vav, .Nun, .Kaf, .MemFinal],
    [.Bet, .He, .Gimel, .Lamed, .Vav, .Tav],
    [.Pe, .Shin, .Ayin, .Yod, .Kaf, .MemFinal],
    [.Lamed, .He, .Resh, .Alef, .Vav, .Tav],
    [.Het, .Tet, .Alef, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Yod, .Ayin, .NunFinal],
    [.He, .Zayin, .Kaf, .Resh, .Kaf, .MemFinal],
    [.Bet, .Kaf, .PeFinal],
    [.Tav, .Tav, .Pe, .Shin, .Vav]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 85 ∧ verseTotal .Hebrew v1_103 = 5545 := ⟨rfl, rfl⟩

/-- Ezekiel 21:30 (Pym 36, 3306). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Het, .Lamed, .Lamed],
    [.Resh, .Shin, .Ayin],
    [.Nun, .Shin, .Yod, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Yod, .Vav, .Mem, .Vav],
    [.Bet, .Ayin, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Qof, .TsadiFinal]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 36 ∧ verseTotal .Hebrew v1_104 = 3306 := ⟨rfl, rfl⟩

/-- Ezekiel 21:31 (Pym 60, 3575). -/
def v1_105 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Samekh, .Yod, .Resh],
    [.He, .Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Vav, .He, .Resh, .Yod, .MemFinal],
    [.He, .Ayin, .Tet, .Resh, .He],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Zayin, .Alef, .Tav],
    [.He, .Shin, .Pe, .Lamed, .He],
    [.He, .Gimel, .Bet, .He],
    [.Vav, .He, .Gimel, .Bet, .He],
    [.He, .Shin, .Pe, .Yod, .Lamed]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 60 ∧ verseTotal .Hebrew v1_105 = 3575 := ⟨rfl, rfl⟩

/-- Ezekiel 21:32 (Pym 45, 3071). -/
def v1_106 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .He],
    [.Ayin, .Vav, .He],
    [.Ayin, .Vav, .He],
    [.Alef, .Shin, .Yod, .Mem, .Nun, .He],
    [.Gimel, .MemFinal],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Ayin, .Dalet],
    [.Bet, .Alef],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .Vav]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 45 ∧ verseTotal .Hebrew v1_106 = 3071 := ⟨rfl, rfl⟩

/-- Ezekiel 21:33 (Pym 85, 5057). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Het, .Resh, .Pe, .Tav, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Het, .Resh, .Bet],
    [.Het, .Resh, .Bet],
    [.Pe, .Tav, .Vav, .Het, .He],
    [.Lamed, .Tet, .Bet, .Het],
    [.Mem, .Resh, .Vav, .Tet, .He],
    [.Lamed, .He, .Kaf, .Yod, .Lamed],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Bet, .Resh, .Qof]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 85 ∧ verseTotal .Hebrew v1_107 = 5057 := ⟨rfl, rfl⟩

/-- Ezekiel 21:34 (Pym 59, 4742). -/
def v1_108 : VerseOf .Hebrew := [
    [.Bet, .Het, .Zayin, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Shin, .Vav, .Alef],
    [.Bet, .Qof, .Samekh, .MemFinal],
    [.Lamed, .KafFinal],
    [.Kaf, .Zayin, .Bet],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Qof, .TsadiFinal]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 59 ∧ verseTotal .Hebrew v1_108 = 4742 := ⟨rfl, rfl⟩

/-- Ezekiel 21:35 (Pym 40, 4155). -/
def v1_109 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Resh, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Bet, .Resh, .Alef, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Kaf, .Resh, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Pe, .Tet],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 40 ∧ verseTotal .Hebrew v1_109 = 4155 := ⟨rfl, rfl⟩

/-- Ezekiel 21:36 (Pym 58, 5188). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Kaf, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Zayin, .Ayin, .Mem, .Yod],
    [.Bet, .Alef, .Shin],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Pe, .Yod, .Het],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod, .MemFinal],
    [.Het, .Resh, .Shin, .Yod],
    [.Mem, .Shin, .Het, .Yod, .Tav]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 58 ∧ verseTotal .Hebrew v1_110 = 5188 := ⟨rfl, rfl⟩

/-- Ezekiel 21:37 (Pym 48, 3056). -/
def v1_111 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Shin],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef, .Kaf, .Lamed, .He],
    [.Dalet, .Mem, .KafFinal],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 48 ∧ verseTotal .Hebrew v1_111 = 3056 := ⟨rfl, rfl⟩

/-- Ezekiel 22:1 (Pym 18, 575). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 18 ∧ verseTotal .Hebrew v1_112 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 22:2 (Pym 48, 4723). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Tav, .Shin, .Pe, .Tet],
    [.He, .Tav, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh],
    [.He, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Dalet, .Ayin, .Tav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .He]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 48 ∧ verseTotal .Hebrew v1_113 = 4723 := ⟨rfl, rfl⟩

/-- Ezekiel 22:3 (Pym 59, 4175). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Yod, .Resh],
    [.Shin, .Pe, .Kaf, .Tav],
    [.Dalet, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Ayin, .Tav, .He],
    [.Vav, .Ayin, .Shin, .Tav, .He],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Tet, .Mem, .Alef, .He]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 59 ∧ verseTotal .Hebrew v1_114 = 4175 := ⟨rfl, rfl⟩

/-- Ezekiel 22:4 (Pym 90, 8444). -/
def v1_115 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .Kaf, .Tav],
    [.Alef, .Shin, .Mem, .Tav],
    [.Vav, .Bet, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Tet, .Mem, .Alef, .Tav],
    [.Vav, .Tav, .Qof, .Resh, .Yod, .Bet, .Yod],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Het, .Resh, .Pe, .He],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Qof, .Lamed, .Samekh, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 90 ∧ verseTotal .Hebrew v1_115 = 8444 := ⟨rfl, rfl⟩

/-- Ezekiel 22:5 (Pym 40, 3664). -/
def v1_116 : VerseOf .Hebrew := [
    [.He, .Qof, .Resh, .Bet, .Vav, .Tav],
    [.Vav, .He, .Resh, .Het, .Qof, .Vav, .Tav],
    [.Mem, .Mem, .KafFinal],
    [.Yod, .Tav, .Qof, .Lamed, .Samekh, .Vav],
    [.Bet, .KafFinal],
    [.Tet, .Mem, .Alef, .Tav],
    [.He, .Shin, .MemFinal],
    [.Resh, .Bet, .Tav],
    [.He, .Mem, .He, .Vav, .Mem, .He]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 40 ∧ verseTotal .Hebrew v1_116 = 3664 := ⟨rfl, rfl⟩

/-- Ezekiel 22:6 (Pym 35, 2273). -/
def v1_117 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Zayin, .Resh, .Ayin, .Vav],
    [.He, .Yod, .Vav],
    [.Bet, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 35 ∧ verseTotal .Hebrew v1_117 = 2273 := ⟨rfl, rfl⟩

/-- Ezekiel 22:7 (Pym 42, 2419). -/
def v1_118 : VerseOf .Hebrew := [
    [.Alef, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.He, .Qof, .Lamed, .Vav],
    [.Bet, .KafFinal],
    [.Lamed, .Gimel, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Ayin, .Shin, .Qof],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.He, .Vav, .Nun, .Vav],
    [.Bet, .KafFinal]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 42 ∧ verseTotal .Hebrew v1_118 = 2419 := ⟨rfl, rfl⟩

/-- Ezekiel 22:8 (Pym 20, 2820). -/
def v1_119 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Zayin, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tav, .Tav, .Yod],
    [.Het, .Lamed, .Lamed, .Tav]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 20 ∧ verseTotal .Hebrew v1_119 = 2820 := ⟨rfl, rfl⟩

/-- Ezekiel 22:9 (Pym 47, 2550). -/
def v1_120 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Resh, .Kaf, .Yod, .Lamed],
    [.He, .Yod, .Vav],
    [.Bet, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .KafFinal],
    [.Zayin, .Mem, .He],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 47 ∧ verseTotal .Hebrew v1_120 = 2550 := ⟨rfl, rfl⟩

/-- Ezekiel 22:10 (Pym 24, 1401). -/
def v1_121 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Bet],
    [.Gimel, .Lamed, .He],
    [.Bet, .KafFinal],
    [.Tet, .Mem, .Alef, .Tav],
    [.He, .Nun, .Dalet, .He],
    [.Ayin, .Nun, .Vav],
    [.Bet, .KafFinal]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 24 ∧ verseTotal .Hebrew v1_121 = 1401 := ⟨rfl, rfl⟩

/-- Ezekiel 22:11 (Pym 59, 5537). -/
def v1_122 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Ayin, .Shin, .He],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.Tet, .Mem, .Alef],
    [.Bet, .Zayin, .Mem, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Tav, .Vav],
    [.Bet, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Ayin, .Nun, .He],
    [.Bet, .KafFinal]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 59 ∧ verseTotal .Hebrew v1_122 = 5537 := ⟨rfl, rfl⟩

/-- Ezekiel 22:12 (Pym 64, 5715). -/
def v1_123 : VerseOf .Hebrew := [
    [.Shin, .Het, .Dalet],
    [.Lamed, .Qof, .Het, .Vav],
    [.Bet, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal],
    [.Nun, .Shin, .KafFinal],
    [.Vav, .Tav, .Resh, .Bet, .Yod, .Tav],
    [.Lamed, .Qof, .Het, .Tav],
    [.Vav, .Tav, .Bet, .Tsadi, .Ayin, .Yod],
    [.Resh, .Ayin, .Yod, .KafFinal],
    [.Bet, .Ayin, .Shin, .Qof],
    [.Vav, .Alef, .Tav, .Yod],
    [.Shin, .Kaf, .Het, .Tav],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 64 ∧ verseTotal .Hebrew v1_123 = 5715 := ⟨rfl, rfl⟩

/-- Ezekiel 22:13 (Pym 42, 3255). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.He, .Kaf, .Yod, .Tav, .Yod],
    [.Kaf, .Pe, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Tsadi, .Ayin, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 42 ∧ verseTotal .Hebrew v1_124 = 3255 := ⟨rfl, rfl⟩

/-- Ezekiel 22:14 (Pym 56, 3829). -/
def v1_125 : VerseOf .Hebrew := [
    [.He, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Bet, .KafFinal],
    [.Alef, .MemFinal],
    [.Tav, .Het, .Zayin, .Qof, .Nun, .He],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 56 ∧ verseTotal .Hebrew v1_125 = 3829 := ⟨rfl, rfl⟩

/-- Ezekiel 22:15 (Pym 44, 3878). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Yod, .Tsadi, .Vav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Yod, .Tav, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .He, .Tav, .Mem, .Tav, .Yod],
    [.Tet, .Mem, .Alef, .Tav, .KafFinal],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 44 ∧ verseTotal .Hebrew v1_126 = 3878 := ⟨rfl, rfl⟩

/-- Ezekiel 22:16 (Pym 30, 1352). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Lamed, .Tav],
    [.Bet, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 30 ∧ verseTotal .Hebrew v1_127 = 1352 := ⟨rfl, rfl⟩

/-- Ezekiel 22:17 (Pym 18, 575). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 18 ∧ verseTotal .Hebrew v1_128 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 22:18 (Pym 62, 4065). -/
def v1_129 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Samekh, .Vav, .Gimel],
    [.Kaf, .Lamed, .MemFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Bet, .Dalet, .Yod, .Lamed],
    [.Vav, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Ayin, .Vav, .Pe, .Resh, .Tav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Kaf, .Vav, .Resh],
    [.Samekh, .Gimel, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.He, .Yod, .Vav]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 62 ∧ verseTotal .Hebrew v1_129 = 4065 := ⟨rfl, rfl⟩

/-- Ezekiel 22:19 (Pym 57, 3172). -/
def v1_130 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.He, .Yod, .Vav, .Tav],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Lamed, .Samekh, .Gimel, .Yod, .MemFinal],
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 57 ∧ verseTotal .Hebrew v1_130 = 3172 := ⟨rfl, rfl⟩

/-- Ezekiel 22:20 (Pym 84, 7311). -/
def v1_131 : VerseOf .Hebrew := [
    [.Qof, .Bet, .Tsadi, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Ayin, .Vav, .Pe, .Resh, .Tav],
    [.Vav, .Bet, .Dalet, .Yod, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.Kaf, .Vav, .Resh],
    [.Lamed, .Pe, .Het, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Shin],
    [.Lamed, .He, .Nun, .Tav, .Yod, .KafFinal],
    [.Kaf, .NunFinal],
    [.Alef, .Qof, .Bet, .TsadiFinal],
    [.Bet, .Alef, .Pe, .Yod],
    [.Vav, .Bet, .Het, .Mem, .Tav, .Yod],
    [.Vav, .He, .Nun, .Het, .Tav, .Yod],
    [.Vav, .He, .Tav, .Kaf, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 84 ∧ verseTotal .Hebrew v1_131 = 7311 := ⟨rfl, rfl⟩

/-- Ezekiel 22:21 (Pym 40, 4065). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Nun, .Samekh, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Nun, .Pe, .Het, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Nun, .Tav, .Kaf, .Tav, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 40 ∧ verseTotal .Hebrew v1_132 = 4065 := ⟨rfl, rfl⟩

/-- Ezekiel 22:22 (Pym 55, 4679). -/
def v1_133 : VerseOf .Hebrew := [
    [.Kaf, .He, .Tav, .Vav, .KafFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Kaf, .Vav, .Resh],
    [.Kaf, .NunFinal],
    [.Tav, .Tav, .Kaf, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Pe, .Kaf, .Tav, .Yod],
    [.Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 55 ∧ verseTotal .Hebrew v1_133 = 4679 := ⟨rfl, rfl⟩

/-- Ezekiel 22:23 (Pym 18, 575). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 18 ∧ verseTotal .Hebrew v1_134 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 22:24 (Pym 38, 1925). -/
def v1_135 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Mem, .Tet, .He, .Resh, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Alef],
    [.Gimel, .Shin, .Mem, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Zayin, .Ayin, .MemFinal]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 38 ∧ verseTotal .Hebrew v1_135 = 1925 := ⟨rfl, rfl⟩

/-- Ezekiel 22:25 (Pym 63, 4463). -/
def v1_136 : VerseOf .Hebrew := [
    [.Qof, .Shin, .Resh],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .He],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Kaf, .Alef, .Resh, .Yod],
    [.Shin, .Vav, .Alef, .Gimel],
    [.Tet, .Resh, .PeFinal],
    [.Tet, .Resh, .PeFinal],
    [.Nun, .Pe, .Shin],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Het, .Samekh, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh],
    [.Yod, .Qof, .Het, .Vav],
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav, .Yod, .He],
    [.He, .Resh, .Bet, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 63 ∧ verseTotal .Hebrew v1_136 = 4463 := ⟨rfl, rfl⟩

/-- Ezekiel 22:26 (Pym 91, 4874). -/
def v1_137 : VerseOf .Hebrew := [
    [.Kaf, .He, .Nun, .Yod, .He],
    [.Het, .Mem, .Samekh, .Vav],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Vav, .Yod, .Het, .Lamed, .Lamed, .Vav],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Yod, .NunFinal],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Het, .Lamed],
    [.Lamed, .Alef],
    [.He, .Bet, .Dalet, .Yod, .Lamed, .Vav],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Tet, .Mem, .Alef],
    [.Lamed, .Tet, .He, .Vav, .Resh],
    [.Lamed, .Alef],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Vav],
    [.Vav, .Mem, .Shin, .Bet, .Tav, .Vav, .Tav, .Yod],
    [.He, .Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Het, .Lamed],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 91 ∧ verseTotal .Hebrew v1_137 = 4874 := ⟨rfl, rfl⟩

/-- Ezekiel 22:27 (Pym 47, 3353). -/
def v1_138 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod, .He],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Kaf, .Zayin, .Alef, .Bet, .Yod, .MemFinal],
    [.Tet, .Resh, .Pe, .Yod],
    [.Tet, .Resh, .PeFinal],
    [.Lamed, .Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal],
    [.Lamed, .Alef, .Bet, .Dalet],
    [.Nun, .Pe, .Shin, .Vav, .Tav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Bet, .Tsadi, .Ayin],
    [.Bet, .Tsadi, .Ayin]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 47 ∧ verseTotal .Hebrew v1_138 = 3353 := ⟨rfl, rfl⟩

/-- Ezekiel 22:28 (Pym 63, 2341). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Yod, .Alef, .Yod, .He],
    [.Tet, .Het, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Tav, .Pe, .Lamed],
    [.Het, .Zayin, .Yod, .MemFinal],
    [.Shin, .Vav, .Alef],
    [.Vav, .Qof, .Samekh, .Mem, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Zayin, .Bet],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 63 ∧ verseTotal .Hebrew v1_139 = 2341 := ⟨rfl, rfl⟩

/-- Ezekiel 22:29 (Pym 52, 3275). -/
def v1_140 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Shin, .Qof, .Vav],
    [.Ayin, .Shin, .Qof],
    [.Vav, .Gimel, .Zayin, .Lamed, .Vav],
    [.Gimel, .Zayin, .Lamed],
    [.Vav, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.He, .Vav, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Resh],
    [.Ayin, .Shin, .Qof, .Vav],
    [.Bet, .Lamed, .Alef],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 52 ∧ verseTotal .Hebrew v1_140 = 3275 := ⟨rfl, rfl⟩

/-- Ezekiel 22:30 (Pym 53, 4016). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Qof, .Shin],
    [.Mem, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Dalet, .Resh],
    [.Gimel, .Dalet, .Resh],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Bet, .Pe, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Ayin, .Dalet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Het, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 53 ∧ verseTotal .Hebrew v1_141 = 4016 := ⟨rfl, rfl⟩

/-- Ezekiel 22:31 (Pym 52, 4033). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Zayin, .Ayin, .Mem, .Yod],
    [.Bet, .Alef, .Shin],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Kaf, .Lamed, .Yod, .Tav, .Yod, .MemFinal],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 52 ∧ verseTotal .Hebrew v1_142 = 4033 := ⟨rfl, rfl⟩

/-- Ezekiel 23:1 (Pym 18, 575). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 18 ∧ verseTotal .Hebrew v1_143 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 23:2 (Pym 25, 2176). -/
def v1_144 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Alef, .Het, .Tav],
    [.He, .Yod, .Vav]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 25 ∧ verseTotal .Hebrew v1_144 = 2176 := ⟨rfl, rfl⟩

/-- Ezekiel 23:3 (Pym 52, 3459). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Zayin, .Nun, .Yod, .Nun, .He],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Ayin, .Vav, .Resh, .Yod, .He, .NunFinal],
    [.Zayin, .Nun, .Vav],
    [.Shin, .Mem, .He],
    [.Mem, .Ayin, .Kaf, .Vav],
    [.Shin, .Dalet, .Yod, .He, .NunFinal],
    [.Vav, .Shin, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Dalet, .Dalet, .Yod],
    [.Bet, .Tav, .Vav, .Lamed, .Yod, .He, .NunFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 52 ∧ verseTotal .Hebrew v1_145 = 3459 := ⟨rfl, rfl⟩

/-- Ezekiel 23:4 (Pym 80, 5046). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Vav, .Tav, .NunFinal],
    [.Alef, .He, .Lamed, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Alef, .He, .Lamed, .Yod, .Bet, .He],
    [.Alef, .Het, .Vav, .Tav, .He],
    [.Vav, .Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .Yod],
    [.Vav, .Tav, .Lamed, .Dalet, .Nun, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Vav, .Shin, .Mem, .Vav, .Tav, .NunFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Alef, .He, .Lamed, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .He, .Lamed, .Yod, .Bet, .He]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 80 ∧ verseTotal .Hebrew v1_146 = 5046 := ⟨rfl, rfl⟩

/-- Ezekiel 23:5 (Pym 37, 2862). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Zayin, .NunFinal],
    [.Alef, .He, .Lamed, .He],
    [.Tav, .Het, .Tav, .Yod],
    [.Vav, .Tav, .Ayin, .Gimel, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Alef, .He, .Bet, .Yod, .He],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Vav, .Resh],
    [.Qof, .Resh, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 37 ∧ verseTotal .Hebrew v1_147 = 2862 := ⟨rfl, rfl⟩

/-- Ezekiel 23:6 (Pym 43, 3261). -/
def v1_148 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Shin, .Yod],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Pe, .Het, .Vav, .Tav],
    [.Vav, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Bet, .Het, .Vav, .Resh, .Yod],
    [.Het, .Mem, .Dalet],
    [.Kaf, .Lamed, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet, .Yod],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 43 ∧ verseTotal .Hebrew v1_148 = 3261 := ⟨rfl, rfl⟩

/-- Ezekiel 23:7 (Pym 56, 3718). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Bet, .Het, .Resh],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Gimel, .Bet, .He],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Tet, .Mem, .Alef, .He]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 56 ∧ verseTotal .Hebrew v1_149 = 3718 := ⟨rfl, rfl⟩

/-- Ezekiel 23:8 (Pym 71, 5276). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .He],
    [.Kaf, .Yod],
    [.Alef, .Vav, .Tav, .He],
    [.Shin, .Kaf, .Bet, .Vav],
    [.Bet, .Nun, .Ayin, .Vav, .Resh, .Yod, .He],
    [.Vav, .He, .Mem, .He],
    [.Ayin, .Shin, .Vav],
    [.Dalet, .Dalet, .Yod],
    [.Bet, .Tav, .Vav, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Shin, .Pe, .Kaf, .Vav],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 71 ∧ verseTotal .Hebrew v1_150 = 5276 := ⟨rfl, rfl⟩

/-- Ezekiel 23:9 (Pym 39, 2365). -/
def v1_151 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Nun, .Tav, .Tav, .Yod, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Alef, .He, .Bet, .Yod, .He],
    [.Bet, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Gimel, .Bet, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 39 ∧ verseTotal .Hebrew v1_151 = 2365 := ⟨rfl, rfl⟩

/-- Ezekiel 23:10 (Pym 62, 4329). -/
def v1_152 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Gimel, .Lamed, .Vav],
    [.Ayin, .Resh, .Vav, .Tav, .He],
    [.Bet, .Nun, .Yod, .He],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Lamed, .Qof, .Het, .Vav],
    [.Vav, .Alef, .Vav, .Tav, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.He, .Resh, .Gimel, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Shin, .MemFinal],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Pe, .Vav, .Tet, .Yod, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Bet, .He]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 62 ∧ verseTotal .Hebrew v1_152 = 4329 := ⟨rfl, rfl⟩

/-- Ezekiel 23:11 (Pym 50, 4677). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Het, .Vav, .Tav, .He],
    [.Alef, .He, .Lamed, .Yod, .Bet, .He],
    [.Vav, .Tav, .Shin, .Het, .Tav],
    [.Ayin, .Gimel, .Bet, .Tav, .He],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .He],
    [.Mem, .Zayin, .Nun, .Vav, .Nun, .Yod],
    [.Alef, .Het, .Vav, .Tav, .He]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 50 ∧ verseTotal .Hebrew v1_153 = 4677 := ⟨rfl, rfl⟩

/-- Ezekiel 23:12 (Pym 62, 3569). -/
def v1_154 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Gimel, .Bet, .He],
    [.Pe, .Het, .Vav, .Tav],
    [.Vav, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Bet, .Shin, .Yod],
    [.Mem, .Kaf, .Lamed, .Vav, .Lamed],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet, .Yod],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Bet, .Het, .Vav, .Resh, .Yod],
    [.Het, .Mem, .Dalet],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 62 ∧ verseTotal .Hebrew v1_154 = 3569 := ⟨rfl, rfl⟩

/-- Ezekiel 23:13 (Pym 23, 1375). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Nun, .Tet, .Mem, .Alef, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Tav, .Yod, .He, .NunFinal]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 23 ∧ verseTotal .Hebrew v1_155 = 1375 := ⟨rfl, rfl⟩

/-- Ezekiel 23:14 (Pym 51, 4611). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Het, .Qof, .He],
    [.Ayin, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.Tsadi, .Lamed, .Mem, .Yod],
    [.Kaf, .Shin, .Dalet, .Yod, .Yod, .MemFinal],
    [.Het, .Qof, .Qof, .Yod, .MemFinal],
    [.Bet, .Shin, .Shin, .Resh]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 51 ∧ verseTotal .Hebrew v1_156 = 4611 := ⟨rfl, rfl⟩

/-- Ezekiel 23:15 (Pym 70, 4674). -/
def v1_157 : VerseOf .Hebrew := [
    [.Het, .Gimel, .Vav, .Resh, .Yod],
    [.Alef, .Zayin, .Vav, .Resh],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .He, .MemFinal],
    [.Samekh, .Resh, .Vav, .Het, .Yod],
    [.Tet, .Bet, .Vav, .Lamed, .Yod, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Mem, .Resh, .Alef, .He],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Dalet, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .MemFinal]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 70 ∧ verseTotal .Hebrew v1_157 = 4674 := ⟨rfl, rfl⟩

/-- Ezekiel 23:16 (Pym 42, 2407). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Gimel, .Bet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Resh, .Alef, .He],
    [.Ayin, .Yod, .Nun, .Yod, .He],
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .Mem, .He]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 42 ∧ verseTotal .Hebrew v1_158 = 2407 := ⟨rfl, rfl⟩

/-- Ezekiel 23:17 (Pym 59, 3600). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .Mem, .Shin, .Kaf, .Bet],
    [.Dalet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet, .Mem, .Alef, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Bet, .Tav, .Zayin, .Nun, .Vav, .Tav, .MemFinal],
    [.Vav, .Tav, .Tet, .Mem, .Alef],
    [.Bet, .MemFinal],
    [.Vav, .Tav, .Qof, .Ayin],
    [.Nun, .Pe, .Shin, .He],
    [.Mem, .He, .MemFinal]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 59 ∧ verseTotal .Hebrew v1_159 = 3600 := ⟨rfl, rfl⟩

/-- Ezekiel 23:18 (Pym 55, 5755). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Lamed],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Tav, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Vav, .Tav, .He],
    [.Vav, .Tav, .Qof, .Ayin],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Qof, .Ayin, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Het, .Vav, .Tav, .He]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 55 ∧ verseTotal .Hebrew v1_160 = 5755 := ⟨rfl, rfl⟩

/-- Ezekiel 23:19 (Pym 45, 4587). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Bet, .He],
    [.Alef, .Tav],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .He],
    [.Lamed, .Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Nun, .Tav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 45 ∧ verseTotal .Hebrew v1_161 = 4587 := ⟨rfl, rfl⟩

/-- Ezekiel 23:20 (Pym 46, 4419). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Gimel, .Bet, .He],
    [.Ayin, .Lamed],
    [.Pe, .Lamed, .Gimel, .Shin, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Resh],
    [.Het, .Mem, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Resh, .MemFinal],
    [.Vav, .Zayin, .Resh, .Mem, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Zayin, .Resh, .Mem, .Tav, .MemFinal]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 46 ∧ verseTotal .Hebrew v1_162 = 4419 := ⟨rfl, rfl⟩

/-- Ezekiel 23:21 (Pym 45, 3900). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Qof, .Dalet, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Mem, .Tav],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal],
    [.Bet, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Dalet, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Dalet, .Yod],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .KafFinal]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 45 ∧ verseTotal .Hebrew v1_163 = 3900 := ⟨rfl, rfl⟩

/-- Ezekiel 23:22 (Pym 74, 3924). -/
def v1_164 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .He, .Lamed, .Yod, .Bet, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Alef, .Tav],
    [.Mem, .Alef, .He, .Bet, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Ayin, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Mem, .He, .MemFinal],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 74 ∧ verseTotal .Hebrew v1_164 = 3924 := ⟨rfl, rfl⟩

/-- Ezekiel 23:23 (Pym 84, 4918). -/
def v1_165 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Pe, .Qof, .Vav, .Dalet],
    [.Vav, .Shin, .Vav, .Ayin],
    [.Vav, .Qof, .Vav, .Ayin],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Het, .Vav, .Resh, .Yod],
    [.Het, .Mem, .Dalet],
    [.Pe, .Het, .Vav, .Tav],
    [.Vav, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Qof, .Resh, .Vav, .Alef, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet, .Yod],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 84 ∧ verseTotal .Hebrew v1_165 = 4918 := ⟨rfl, rfl⟩

/-- Ezekiel 23:24 (Pym 82, 4302). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.He, .Tsadi, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Bet, .Qof, .He, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Tsadi, .Nun, .He],
    [.Vav, .Mem, .Gimel, .NunFinal],
    [.Vav, .Qof, .Vav, .Bet, .Ayin],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Shin, .Pe, .Tet, .Vav, .KafFinal],
    [.Bet, .Mem, .Shin, .Pe, .Tet, .Yod, .He, .MemFinal]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 82 ∧ verseTotal .Hebrew v1_166 = 4302 := ⟨rfl, rfl⟩

/-- Ezekiel 23:25 (Pym 85, 6316). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Het, .Mem, .He],
    [.Alef, .Pe, .KafFinal],
    [.Vav, .Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Yod, .Samekh, .Yod, .Resh, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .KafFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Tav, .Pe, .Vav, .Lamed],
    [.He, .Mem, .He],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Yod, .Qof, .Het, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .KafFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 85 ∧ verseTotal .Hebrew v1_167 = 6316 := ⟨rfl, rfl⟩

/-- Ezekiel 23:26 (Pym 29, 2187). -/
def v1_168 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Shin, .Yod, .Tet, .Vav, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .KafFinal],
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 29 ∧ verseTotal .Hebrew v1_168 = 2187 := ⟨rfl, rfl⟩

/-- Ezekiel 23:27 (Pym 63, 5019). -/
def v1_169 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Zayin, .Mem, .Tav, .KafFinal],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Nun, .Vav, .Tav, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Alef, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh, .Yod],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 63 ∧ verseTotal .Hebrew v1_169 = 5019 := ⟨rfl, rfl⟩

/-- Ezekiel 23:28 (Pym 50, 3567). -/
def v1_170 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .Nun, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Nun, .Alef, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Ayin, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Mem, .He, .MemFinal]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 50 ∧ verseTotal .Hebrew v1_170 = 3567 := ⟨rfl, rfl⟩

/-- Ezekiel 23:29 (Pym 68, 4487). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Bet, .Shin, .Nun, .Alef, .He],
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Gimel, .Yod, .Ayin, .KafFinal],
    [.Vav, .Ayin, .Zayin, .Bet, .Vav, .KafFinal],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Vav, .Ayin, .Resh, .Yod, .He],
    [.Vav, .Nun, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Zayin, .Nun, .Vav, .Nun, .Yod, .KafFinal],
    [.Vav, .Zayin, .Mem, .Tav, .KafFinal],
    [.Vav, .Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 68 ∧ verseTotal .Hebrew v1_171 = 4487 := ⟨rfl, rfl⟩

/-- Ezekiel 23:30 (Pym 40, 2451). -/
def v1_172 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Zayin, .Nun, .Vav, .Tav, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .Mem, .Alef, .Tav],
    [.Bet, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 40 ∧ verseTotal .Hebrew v1_172 = 2451 := ⟨rfl, rfl⟩

/-- Ezekiel 23:31 (Pym 26, 2109). -/
def v1_173 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.He, .Lamed, .Kaf, .Tav],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Kaf, .Vav, .Samekh, .He],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 26 ∧ verseTotal .Hebrew v1_173 = 2109 := ⟨rfl, rfl⟩

/-- Ezekiel 23:32 (Pym 58, 3563). -/
def v1_174 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Vav, .Samekh],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.Tav, .Shin, .Tav, .Yod],
    [.He, .Ayin, .Mem, .Qof, .He],
    [.Vav, .He, .Resh, .Het, .Bet, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Lamed, .Ayin, .Gimel],
    [.Mem, .Resh, .Bet, .He],
    [.Lamed, .He, .Kaf, .Yod, .Lamed]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 58 ∧ verseTotal .Hebrew v1_174 = 3563 := ⟨rfl, rfl⟩

/-- Ezekiel 23:33 (Pym 39, 3071). -/
def v1_175 : VerseOf .Hebrew := [
    [.Shin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Gimel, .Vav, .NunFinal],
    [.Tav, .Mem, .Lamed, .Alef, .Yod],
    [.Kaf, .Vav, .Samekh],
    [.Shin, .Mem, .He],
    [.Vav, .Shin, .Mem, .Mem, .He],
    [.Kaf, .Vav, .Samekh],
    [.Alef, .Het, .Vav, .Tav, .KafFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 39 ∧ verseTotal .Hebrew v1_175 = 3071 := ⟨rfl, rfl⟩

/-- Ezekiel 23:34 (Pym 58, 5846). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod, .Tav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Mem, .Tsadi, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Het, .Resh, .Shin, .Yod, .He],
    [.Tav, .Gimel, .Resh, .Mem, .Yod],
    [.Vav, .Shin, .Dalet, .Yod, .KafFinal],
    [.Tav, .Nun, .Tav, .Qof, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 58 ∧ verseTotal .Hebrew v1_176 = 5846 := ⟨rfl, rfl⟩

/-- Ezekiel 23:35 (Pym 67, 5701). -/
def v1_177 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Shin, .Kaf, .Het, .Tav],
    [.Alef, .Vav, .Tav, .Yod],
    [.Vav, .Tav, .Shin, .Lamed, .Yod, .Kaf, .Yod],
    [.Alef, .Vav, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Gimel, .Vav, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Alef, .Yod],
    [.Zayin, .Mem, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 67 ∧ verseTotal .Hebrew v1_177 = 5701 := ⟨rfl, rfl⟩

/-- Ezekiel 23:36 (Pym 56, 3576). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Tav, .Shin, .Pe, .Vav, .Tet],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Lamed, .Yod, .Bet, .He],
    [.Vav, .He, .Gimel, .Dalet],
    [.Lamed, .He, .NunFinal],
    [.Alef, .Tav],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .He, .NunFinal]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 56 ∧ verseTotal .Hebrew v1_178 = 3576 := ⟨rfl, rfl⟩

/-- Ezekiel 23:37 (Pym 62, 2588). -/
def v1_179 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Alef, .Pe, .Vav],
    [.Vav, .Dalet, .MemFinal],
    [.Bet, .Yod, .Dalet, .Yod, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .NunFinal],
    [.Nun, .Alef, .Pe, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Lamed, .Yod],
    [.He, .Ayin, .Bet, .Yod, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 62 ∧ verseTotal .Hebrew v1_179 = 2588 := ⟨rfl, rfl⟩

/-- Ezekiel 23:38 (Pym 43, 3489). -/
def v1_180 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Tet, .Mem, .Alef, .Vav],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .Tav, .Yod],
    [.Het, .Lamed, .Lamed, .Vav]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 43 ∧ verseTotal .Hebrew v1_180 = 3489 := ⟨rfl, rfl⟩

/-- Ezekiel 23:39 (Pym 63, 3033). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Het, .Tet, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Het, .Lamed, .Lamed, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .He],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Yod, .Tav, .Yod]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 63 ∧ verseTotal .Hebrew v1_181 = 3033 := ⟨rfl, rfl⟩

/-- Ezekiel 23:40 (Pym 74, 5300). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .He],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Mem, .Resh, .Het, .Qof],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Shin, .Lamed, .Vav, .Het],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Resh, .Het, .Tsadi, .Tav],
    [.Kaf, .Het, .Lamed, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Ayin, .Dalet, .Yod, .Tav],
    [.Ayin, .Dalet, .Yod]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 74 ∧ verseTotal .Hebrew v1_182 = 5300 := ⟨rfl, rfl⟩

/-- Ezekiel 23:41 (Pym 47, 3760). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .He],
    [.Kaf, .Bet, .Vav, .Dalet, .He],
    [.Vav, .Shin, .Lamed, .Het, .NunFinal],
    [.Ayin, .Resh, .Vav, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He],
    [.Vav, .Qof, .Tet, .Resh, .Tav, .Yod],
    [.Vav, .Shin, .Mem, .Nun, .Yod],
    [.Shin, .Mem, .Tav],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 47 ∧ verseTotal .Hebrew v1_183 = 3760 := ⟨rfl, rfl⟩

/-- Ezekiel 23:42 (Pym 80, 5023). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Vav, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.Shin, .Lamed, .Vav],
    [.Bet, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Resh, .Bet],
    [.Alef, .Dalet, .MemFinal],
    [.Mem, .Vav, .Bet, .Alef, .Yod, .MemFinal],
    [.Samekh, .Vav, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Tsadi, .Mem, .Yod, .Dalet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Yod, .He, .NunFinal],
    [.Vav, .Ayin, .Tet, .Resh, .Tav],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .He, .NunFinal]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 80 ∧ verseTotal .Hebrew v1_184 = 5023 := ⟨rfl, rfl⟩

/-- Ezekiel 23:43 (Pym 30, 1933). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Lamed, .He],
    [.Nun, .Alef, .Vav, .Pe, .Yod, .MemFinal],
    [.Ayin, .Tav],
    [.Yod, .Zayin, .Nun, .He],
    [.Tav, .Zayin, .Nun, .Vav, .Tav, .He],
    [.Vav, .He, .Yod, .Alef]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 30 ∧ verseTotal .Hebrew v1_185 = 1933 := ⟨rfl, rfl⟩

/-- Ezekiel 23:44 (Pym 49, 1504). -/
def v1_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Kaf, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Shin, .He],
    [.Zayin, .Vav, .Nun, .He],
    [.Kaf, .NunFinal],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Lamed, .Yod, .Bet, .He],
    [.Alef, .Shin, .Tav],
    [.He, .Zayin, .Mem, .He]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 49 ∧ verseTotal .Hebrew v1_186 = 1504 := ⟨rfl, rfl⟩

/-- Ezekiel 23:45 (Pym 63, 4561). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .MemFinal],
    [.He, .Mem, .He],
    [.Yod, .Shin, .Pe, .Tet, .Vav],
    [.Alef, .Vav, .Tav, .He, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Nun, .Alef, .Pe, .Vav, .Tav],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Shin, .Pe, .Kaf, .Vav, .Tav],
    [.Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Alef, .Pe, .Tav],
    [.He, .Nun, .He],
    [.Vav, .Dalet, .MemFinal],
    [.Bet, .Yod, .Dalet, .Yod, .He, .NunFinal]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 63 ∧ verseTotal .Hebrew v1_187 = 4561 := ⟨rfl, rfl⟩

/-- Ezekiel 23:46 (Pym 44, 1912). -/
def v1_188 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Qof, .He, .Lamed],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Tav, .He, .NunFinal],
    [.Lamed, .Zayin, .Ayin, .Vav, .He],
    [.Vav, .Lamed, .Bet, .Zayin]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 44 ∧ verseTotal .Hebrew v1_188 = 1912 := ⟨rfl, rfl⟩

/-- Ezekiel 23:47 (Pym 64, 4159). -/
def v1_189 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Gimel, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Alef, .Bet, .NunFinal],
    [.Qof, .He, .Lamed],
    [.Vav, .Bet, .Resh, .Alef],
    [.Alef, .Vav, .Tav, .He, .NunFinal],
    [.Bet, .Het, .Resh, .Bet, .Vav, .Tav, .MemFinal],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .He, .Resh, .Gimel, .Vav],
    [.Vav, .Bet, .Tav, .Yod, .He, .NunFinal],
    [.Bet, .Alef, .Shin],
    [.Yod, .Shin, .Resh, .Pe, .Vav]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 64 ∧ verseTotal .Hebrew v1_189 = 4159 := ⟨rfl, rfl⟩

/-- Ezekiel 23:48 (Pym 44, 3358). -/
def v1_190 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Zayin, .Mem, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Vav, .Samekh, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.Kaf, .Zayin, .Mem, .Tav, .Kaf, .Nun, .He]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 44 ∧ verseTotal .Hebrew v1_190 = 3358 := ⟨rfl, rfl⟩

/-- Ezekiel 23:49 (Pym 53, 2875). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Zayin, .Mem, .Tav, .Kaf, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .NunFinal],
    [.Vav, .Het, .Tet, .Alef, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Kaf, .NunFinal],
    [.Tav, .Shin, .Alef, .Yod, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 53 ∧ verseTotal .Hebrew v1_191 = 2875 := ⟨rfl, rfl⟩

/-- Ezekiel 24:1 (Pym 48, 3956). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod, .Tav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 48 ∧ verseTotal .Hebrew v1_192 = 3956 := ⟨rfl, rfl⟩

/-- Ezekiel 24:2 (Pym 59, 3197). -/
def v1_193 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Samekh, .Mem, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 59 ∧ verseTotal .Hebrew v1_193 = 3197 := ⟨rfl, rfl⟩

/-- Ezekiel 24:3 (Pym 60, 4716). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Pe, .Tav],
    [.He, .Samekh, .Yod, .Resh],
    [.Shin, .Pe, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Tsadi, .Qof],
    [.Bet, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 60 ∧ verseTotal .Hebrew v1_194 = 4716 := ⟨rfl, rfl⟩

/-- Ezekiel 24:4 (Pym 39, 2492). -/
def v1_195 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .PeFinal],
    [.Nun, .Tav, .Het, .Yod, .He],
    [.Alef, .Lamed, .Yod, .He],
    [.Kaf, .Lamed],
    [.Nun, .Tav, .Het],
    [.Tet, .Vav, .Bet],
    [.Yod, .Resh, .KafFinal],
    [.Vav, .Kaf, .Tav, .PeFinal],
    [.Mem, .Bet, .Het, .Resh],
    [.Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 39 ∧ verseTotal .Hebrew v1_195 = 2492 := ⟨rfl, rfl⟩

/-- Ezekiel 24:5 (Pym 53, 4137). -/
def v1_196 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Het, .Resh],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Qof, .Vav, .Het],
    [.Vav, .Gimel, .MemFinal],
    [.Dalet, .Vav, .Resh],
    [.He, .Ayin, .Tsadi, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Resh, .Tav, .Het],
    [.Resh, .Tav, .Het, .Yod, .He],
    [.Gimel, .MemFinal],
    [.Bet, .Shin, .Lamed, .Vav],
    [.Ayin, .Tsadi, .Mem, .Yod, .He],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 53 ∧ verseTotal .Hebrew v1_196 = 4137 := ⟨rfl, rfl⟩

/-- Ezekiel 24:6 (Pym 87, 4465). -/
def v1_197 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Yod],
    [.Ayin, .Yod, .Resh],
    [.He, .Dalet, .Mem, .Yod, .MemFinal],
    [.Samekh, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .Alef, .Tav, .He],
    [.Bet, .He],
    [.Vav, .Het, .Lamed, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Alef, .He],
    [.Mem, .Mem, .Nun, .He],
    [.Lamed, .Nun, .Tav, .Het, .Yod, .He],
    [.Lamed, .Nun, .Tav, .Het, .Yod, .He],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .He],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod, .He],
    [.Gimel, .Vav, .Resh, .Lamed]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 87 ∧ verseTotal .Hebrew v1_197 = 4465 := ⟨rfl, rfl⟩

/-- Ezekiel 24:7 (Pym 53, 3879). -/
def v1_198 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Dalet, .Mem, .He],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Tsadi, .Het, .Yod, .Het],
    [.Samekh, .Lamed, .Ayin],
    [.Shin, .Mem, .Tav, .He, .Vav],
    [.Lamed, .Alef],
    [.Shin, .Pe, .Kaf, .Tav, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Pe, .Resh]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 53 ∧ verseTotal .Hebrew v1_198 = 3879 := ⟨rfl, rfl⟩

/-- Ezekiel 24:8 (Pym 44, 3653). -/
def v1_199 : VerseOf .Hebrew := [
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Het, .Mem, .He],
    [.Lamed, .Nun, .Qof, .MemFinal],
    [.Nun, .Qof, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.Tsadi, .Het, .Yod, .Het],
    [.Samekh, .Lamed, .Ayin],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Kaf, .Samekh, .Vav, .Tav]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 44 ∧ verseTotal .Hebrew v1_199 = 3653 := ⟨rfl, rfl⟩

/-- Ezekiel 24:9 (Pym 43, 1265). -/
def v1_200 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Yod],
    [.Ayin, .Yod, .Resh],
    [.He, .Dalet, .Mem, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Gimel, .Dalet, .Yod, .Lamed],
    [.He, .Mem, .Dalet, .Vav, .Resh, .He]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 43 ∧ verseTotal .Hebrew v1_200 = 1265 := ⟨rfl, rfl⟩

/-- Ezekiel 24:10 (Pym 45, 3342). -/
def v1_201 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet, .He],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.He, .Dalet, .Lamed, .Qof],
    [.He, .Alef, .Shin],
    [.He, .Tav, .MemFinal],
    [.He, .Bet, .Shin, .Resh],
    [.Vav, .He, .Resh, .Qof, .Het],
    [.He, .Mem, .Resh, .Qof, .Het, .He],
    [.Vav, .He, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Yod, .Het, .Resh, .Vav]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 45 ∧ verseTotal .Hebrew v1_201 = 3342 := ⟨rfl, rfl⟩

/-- Ezekiel 24:11 (Pym 56, 4874). -/
def v1_202 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Yod, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Gimel, .Het, .Lamed, .Yod, .He],
    [.Resh, .Qof, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .MemFinal],
    [.Vav, .Het, .Resh, .He],
    [.Nun, .Het, .Shin, .Tav, .He],
    [.Vav, .Nun, .Tav, .Kaf, .He],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Tet, .Mem, .Alef, .Tav, .He],
    [.Tav, .Tav, .MemFinal],
    [.Het, .Lamed, .Alef, .Tav, .He]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 56 ∧ verseTotal .Hebrew v1_202 = 4874 := ⟨rfl, rfl⟩

/-- Ezekiel 24:12 (Pym 35, 3393). -/
def v1_203 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Alef, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Mem, .Mem, .Nun, .He],
    [.Resh, .Bet, .Tav],
    [.Het, .Lamed, .Alef, .Tav, .He],
    [.Bet, .Alef, .Shin],
    [.Het, .Lamed, .Alef, .Tav, .He]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 35 ∧ verseTotal .Hebrew v1_203 = 3393 := ⟨rfl, rfl⟩

/-- Ezekiel 24:13 (Pym 56, 4232). -/
def v1_204 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Mem, .Alef, .Tav, .KafFinal],
    [.Zayin, .Mem, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Tet, .He, .Resh, .Tav, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tet, .He, .Resh, .Tav],
    [.Mem, .Tet, .Mem, .Alef, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Tet, .He, .Resh, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Dalet],
    [.He, .Nun, .Yod, .Het, .Yod],
    [.Alef, .Tav],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .KafFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 56 ∧ verseTotal .Hebrew v1_204 = 4232 := ⟨rfl, rfl⟩

/-- Ezekiel 24:14 (Pym 73, 3610). -/
def v1_205 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Bet, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Pe, .Resh, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Vav, .Samekh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Nun, .Het, .MemFinal],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Vav, .Kaf, .Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .Yod, .KafFinal],
    [.Shin, .Pe, .Tet, .Vav, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 73 ∧ verseTotal .Hebrew v1_205 = 3610 := ⟨rfl, rfl⟩

/-- Ezekiel 24:15 (Pym 18, 575). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 18 ∧ verseTotal .Hebrew v1_206 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 24:16 (Pym 58, 3264). -/
def v1_207 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Lamed, .Qof, .Het],
    [.Mem, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Het, .Mem, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Bet, .Mem, .Gimel, .Pe, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Samekh, .Pe, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Bet, .Kaf, .He],
    [.Vav, .Lamed, .Vav, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Dalet, .Mem, .Ayin, .Tav, .KafFinal]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 58 ∧ verseTotal .Hebrew v1_207 = 3264 := ⟨rfl, rfl⟩

/-- Ezekiel 24:17 (Pym 74, 5485). -/
def v1_208 : VerseOf .Hebrew := [
    [.He, .Alef, .Nun, .Qof],
    [.Dalet, .MemFinal],
    [.Mem, .Tav, .Yod, .MemFinal],
    [.Alef, .Bet, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Pe, .Alef, .Resh, .KafFinal],
    [.Het, .Bet, .Vav, .Shin],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Nun, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Tet, .He],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .MemFinal],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 74 ∧ verseTotal .Hebrew v1_208 = 5485 := ⟨rfl, rfl⟩

/-- Ezekiel 24:18 (Pym 43, 4212). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Tav, .Mem, .Tav],
    [.Alef, .Shin, .Tav, .Yod],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Vav, .Alef, .Ayin, .Shin],
    [.Bet, .Bet, .Qof, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 43 ∧ verseTotal .Hebrew v1_209 = 4212 := ⟨rfl, rfl⟩

/-- Ezekiel 24:19 (Pym 38, 1936). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Lamed, .Alef],
    [.Tav, .Gimel, .Yod, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .He]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 38 ∧ verseTotal .Hebrew v1_210 = 1936 := ⟨rfl, rfl⟩

/-- Ezekiel 24:20 (Pym 26, 897). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 26 ∧ verseTotal .Hebrew v1_211 = 897 := ⟨rfl, rfl⟩

/-- Ezekiel 24:21 (Pym 98, 5782). -/
def v1_212 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Het, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Ayin, .Zayin, .Kaf, .MemFinal],
    [.Mem, .Het, .Mem, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Het, .Mem, .Lamed],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 98 ∧ verseTotal .Hebrew v1_212 = 5782 := ⟨rfl, rfl⟩

/-- Ezekiel 24:22 (Pym 42, 4146). -/
def v1_213 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Tet, .Vav],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 42 ∧ verseTotal .Hebrew v1_213 = 4146 := ⟨rfl, rfl⟩

/-- Ezekiel 24:23 (Pym 71, 4737). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Alef, .Resh, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Pe, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Bet, .Kaf, .Vav],
    [.Vav, .Nun, .Mem, .Qof, .Tav, .MemFinal],
    [.Bet, .Ayin, .Vav, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .He, .Mem, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 71 ∧ verseTotal .Hebrew v1_214 = 4737 := ⟨rfl, rfl⟩

/-- Ezekiel 24:24 (Pym 54, 3272). -/
def v1_215 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Yod, .Het, .Zayin, .Qof, .Alef, .Lamed],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Vav, .Pe, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Bet, .Bet, .Alef, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 54 ∧ verseTotal .Hebrew v1_215 = 3272 := ⟨rfl, rfl⟩

/-- Ezekiel 24:25 (Pym 76, 6065). -/
def v1_216 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Het, .Tav, .Yod],
    [.Mem, .He, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Vav, .Zayin, .MemFinal],
    [.Mem, .Shin, .Vav, .Shin],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Het, .Mem, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Alef],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 76 ∧ verseTotal .Hebrew v1_216 = 6065 := ⟨rfl, rfl⟩

/-- Ezekiel 24:26 (Pym 33, 1248). -/
def v1_217 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.He, .Pe, .Lamed, .Yod, .Tet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .He, .Shin, .Mem, .Ayin, .Vav, .Tav],
    [.Alef, .Zayin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 33 ∧ verseTotal .Hebrew v1_217 = 1248 := ⟨rfl, rfl⟩

/-- Ezekiel 24:27 (Pym 64, 3693). -/
def v1_218 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Pe, .Tav, .Het],
    [.Pe, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Yod, .Tet],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Lamed, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Vav, .Pe, .Tav],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 64 ∧ verseTotal .Hebrew v1_218 = 3693 := ⟨rfl, rfl⟩

/-- Ezekiel 25:1 (Pym 18, 575). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 18 ∧ verseTotal .Hebrew v1_219 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 25:2 (Pym 31, 1085). -/
def v1_220 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 31 ∧ verseTotal .Hebrew v1_220 = 1085 := ⟨rfl, rfl⟩

/-- Ezekiel 25:3 (Pym 103, 5047). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Mem, .Resh, .KafFinal],
    [.He, .Alef, .Het],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Het, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Mem, .He],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Yod],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Gimel, .Vav, .Lamed, .He]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 103 ∧ verseTotal .Hebrew v1_221 = 5047 := ⟨rfl, rfl⟩

/-- Ezekiel 25:4 (Pym 77, 4836). -/
def v1_222 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .Nun, .KafFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Lamed, .Mem, .Vav, .Resh, .Shin, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Tet, .Yod, .Resh, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Bet, .KafFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Bet, .KafFinal],
    [.Mem, .Shin, .Kaf, .Nun, .Yod, .He, .MemFinal],
    [.He, .Mem, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Pe, .Resh, .Yod, .KafFinal],
    [.Vav, .He, .Mem, .He],
    [.Yod, .Shin, .Tav, .Vav],
    [.Het, .Lamed, .Bet, .KafFinal]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 77 ∧ verseTotal .Hebrew v1_222 = 4836 := ⟨rfl, rfl⟩

/-- Ezekiel 25:5 (Pym 52, 3473). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Resh, .Bet, .He],
    [.Lamed, .Nun, .Vav, .He],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Lamed, .Mem, .Resh, .Bet, .TsadiFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 52 ∧ verseTotal .Hebrew v1_223 = 3473 := ⟨rfl, rfl⟩

/-- Ezekiel 25:6 (Pym 60, 3816). -/
def v1_224 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Mem, .Het, .Alef, .KafFinal],
    [.Yod, .Dalet],
    [.Vav, .Resh, .Qof, .Ayin, .KafFinal],
    [.Bet, .Resh, .Gimel, .Lamed],
    [.Vav, .Tav, .Shin, .Mem, .Het],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Alef, .Tet, .KafFinal],
    [.Bet, .Nun, .Pe, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 60 ∧ verseTotal .Hebrew v1_224 = 3816 := ⟨rfl, rfl⟩

/-- Ezekiel 25:7 (Pym 85, 5397). -/
def v1_225 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tet, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Bet, .Gimel],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Mem, .Yod, .Dalet, .KafFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 85 ∧ verseTotal .Hebrew v1_225 = 5397 := ⟨rfl, rfl⟩

/-- Ezekiel 25:8 (Pym 47, 1999). -/
def v1_226 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Shin, .Ayin, .Yod, .Resh],
    [.He, .Nun, .He],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 47 ∧ verseTotal .Hebrew v1_226 = 1999 := ⟨rfl, rfl⟩

/-- Ezekiel 25:9 (Pym 64, 5184). -/
def v1_227 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Kaf, .Tav, .PeFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .Yod, .Vav],
    [.Mem, .Qof, .Tsadi, .He, .Vav],
    [.Tsadi, .Bet, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Yod, .Shin, .Yod, .Mem, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Qof, .Resh, .Yod, .Tav, .Mem, .He]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 64 ∧ verseTotal .Hebrew v1_227 = 5184 := ⟨rfl, rfl⟩

/-- Ezekiel 25:10 (Pym 50, 3153). -/
def v1_228 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .He],
    [.Lamed, .Mem, .Vav, .Resh, .Shin, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 50 ∧ verseTotal .Hebrew v1_228 = 3153 := ⟨rfl, rfl⟩

/-- Ezekiel 25:11 (Pym 29, 1085). -/
def v1_229 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Vav, .Alef, .Bet],
    [.Alef, .Ayin, .Shin, .He],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 29 ∧ verseTotal .Hebrew v1_229 = 1085 := ⟨rfl, rfl⟩

/-- Ezekiel 25:12 (Pym 58, 3127). -/
def v1_230 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .Nun, .Qof, .MemFinal],
    [.Nun, .Qof, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Shin, .Mem, .Vav],
    [.Alef, .Shin, .Vav, .MemFinal],
    [.Vav, .Nun, .Qof, .Mem, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 58 ∧ verseTotal .Hebrew v1_230 = 3127 := ⟨rfl, rfl⟩

/-- Ezekiel 25:13 (Pym 76, 4019). -/
def v1_231 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Tet, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .Mem, .Nun, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .He],
    [.Het, .Resh, .Bet, .He],
    [.Mem, .Tav, .Yod, .Mem, .NunFinal],
    [.Vav, .Dalet, .Dalet, .Nun, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 76 ∧ verseTotal .Hebrew v1_231 = 4019 := ⟨rfl, rfl⟩

/-- Ezekiel 25:14 (Pym 70, 4906). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Qof, .Mem, .Tav, .Yod],
    [.Bet, .Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Bet, .Alef, .Dalet, .Vav, .MemFinal],
    [.Kaf, .Alef, .Pe, .Yod],
    [.Vav, .Kaf, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Nun, .Qof, .Mem, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 70 ∧ verseTotal .Hebrew v1_232 = 4906 := ⟨rfl, rfl⟩

/-- Ezekiel 25:15 (Pym 62, 4813). -/
def v1_233 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Nun, .Qof, .Mem, .He],
    [.Vav, .Yod, .Nun, .Qof, .Mem, .Vav],
    [.Nun, .Qof, .MemFinal],
    [.Bet, .Shin, .Alef, .Tet],
    [.Bet, .Nun, .Pe, .Shin],
    [.Lamed, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Yod, .Bet, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 62 ∧ verseTotal .Hebrew v1_233 = 4813 := ⟨rfl, rfl⟩

/-- Ezekiel 25:16 (Pym 68, 5227). -/
def v1_234 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Vav, .Tet, .He],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Resh, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Het, .Vav, .PeFinal],
    [.He, .Yod, .MemFinal]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 68 ∧ verseTotal .Hebrew v1_234 = 5227 := ⟨rfl, rfl⟩

/-- Ezekiel 25:17 (Pym 55, 4840). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .MemFinal],
    [.Nun, .Qof, .Mem, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Bet, .Tav, .Vav, .Kaf, .Het, .Vav, .Tav],
    [.Het, .Mem, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Qof, .Mem, .Tav, .Yod],
    [.Bet, .MemFinal]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 55 ∧ verseTotal .Hebrew v1_235 = 4840 := ⟨rfl, rfl⟩

/-- Ezekiel 26:1 (Pym 41, 2664). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 41 ∧ verseTotal .Hebrew v1_236 = 2664 := ⟨rfl, rfl⟩

/-- Ezekiel 26:2 (Pym 60, 3981). -/
def v1_237 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .He],
    [.Tsadi, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Alef, .Het],
    [.Nun, .Shin, .Bet, .Resh, .He],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Nun, .Samekh, .Bet, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Mem, .Lamed, .Alef, .He],
    [.He, .Het, .Resh, .Bet, .He]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 60 ∧ verseTotal .Hebrew v1_237 = 3981 := ⟨rfl, rfl⟩

/-- Ezekiel 26:3 (Pym 59, 2629). -/
def v1_238 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Tsadi, .Resh],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 59 ∧ verseTotal .Hebrew v1_238 = 2629 := ⟨rfl, rfl⟩

/-- Ezekiel 26:4 (Pym 53, 4401). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Tav, .Vav],
    [.Het, .Mem, .Vav, .Tav],
    [.Tsadi, .Resh],
    [.Vav, .He, .Resh, .Samekh, .Vav],
    [.Mem, .Gimel, .Dalet, .Lamed, .Yod, .He],
    [.Vav, .Samekh, .Het, .Yod, .Tav, .Yod],
    [.Ayin, .Pe, .Resh, .He],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .Tsadi, .Het, .Yod, .Het],
    [.Samekh, .Lamed, .Ayin]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 53 ∧ verseTotal .Hebrew v1_239 = 4401 := ⟨rfl, rfl⟩

/-- Ezekiel 26:5 (Pym 54, 3001). -/
def v1_240 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Tet, .Het],
    [.Het, .Resh, .Mem, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Bet, .Zayin],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 54 ∧ verseTotal .Hebrew v1_240 = 3001 := ⟨rfl, rfl⟩

/-- Ezekiel 26:6 (Pym 38, 2379). -/
def v1_241 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Tav, .He, .Resh, .Gimel, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 38 ∧ verseTotal .Hebrew v1_241 = 2379 := ⟨rfl, rfl⟩

/-- Ezekiel 26:7 (Pym 80, 3524). -/
def v1_242 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Tsadi, .Resh],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .Samekh, .Vav, .Samekh],
    [.Vav, .Bet, .Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Qof, .He, .Lamed],
    [.Vav, .Ayin, .MemFinal],
    [.Resh, .Bet]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 80 ∧ verseTotal .Hebrew v1_242 = 3524 := ⟨rfl, rfl⟩

/-- Ezekiel 26:8 (Pym 53, 3076). -/
def v1_243 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .He, .Resh, .Gimel],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Dalet, .Yod, .Qof],
    [.Vav, .Shin, .Pe, .KafFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Samekh, .Lamed, .Lamed, .He],
    [.Vav, .He, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Tsadi, .Nun, .He]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 53 ∧ verseTotal .Hebrew v1_243 = 3076 := ⟨rfl, rfl⟩

/-- Ezekiel 26:9 (Pym 37, 2795). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Het, .Yod],
    [.Qof, .Bet, .Lamed, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Het, .Mem, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed, .Tav, .Yod, .KafFinal],
    [.Yod, .Tav, .TsadiFinal],
    [.Bet, .Het, .Resh, .Bet, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 37 ∧ verseTotal .Hebrew v1_244 = 2795 := ⟨rfl, rfl⟩

/-- Ezekiel 26:10 (Pym 71, 5045). -/
def v1_245 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Pe, .Ayin, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .Vav],
    [.Yod, .Kaf, .Samekh, .KafFinal],
    [.Alef, .Bet, .Qof, .MemFinal],
    [.Mem, .Qof, .Vav, .Lamed],
    [.Pe, .Resh, .Shin],
    [.Vav, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Tav, .Resh, .Ayin, .Shin, .Nun, .He],
    [.Het, .Vav, .Mem, .Vav, .Tav, .Yod, .KafFinal],
    [.Bet, .Bet, .Alef, .Vav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Kaf, .Mem, .Bet, .Vav, .Alef, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Qof, .Ayin, .He]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 71 ∧ verseTotal .Hebrew v1_245 = 5045 := ⟨rfl, rfl⟩

/-- Ezekiel 26:11 (Pym 53, 4317). -/
def v1_246 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Resh, .Samekh, .Vav, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .Vav],
    [.Yod, .Resh, .Mem, .Samekh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Vav, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .He, .Resh, .Gimel],
    [.Vav, .Mem, .Tsadi, .Bet, .Vav, .Tav],
    [.Ayin, .Zayin, .KafFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Resh, .Dalet]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 53 ∧ verseTotal .Hebrew v1_246 = 4317 := ⟨rfl, rfl⟩

/-- Ezekiel 26:12 (Pym 72, 4846). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Lamed, .Vav],
    [.Het, .Yod, .Lamed, .KafFinal],
    [.Vav, .Bet, .Zayin, .Zayin, .Vav],
    [.Resh, .Kaf, .Lamed, .Tav, .KafFinal],
    [.Vav, .He, .Resh, .Samekh, .Vav],
    [.Het, .Vav, .Mem, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Bet, .Tav, .Yod],
    [.Het, .Mem, .Dalet, .Tav, .KafFinal],
    [.Yod, .Tav, .Tsadi, .Vav],
    [.Vav, .Alef, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Ayin, .Tsadi, .Yod, .KafFinal],
    [.Vav, .Ayin, .Pe, .Resh, .KafFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Yod, .Mem, .Vav]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 72 ∧ verseTotal .Hebrew v1_247 = 4846 := ⟨rfl, rfl⟩

/-- Ezekiel 26:13 (Pym 34, 2343). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.He, .Mem, .Vav, .NunFinal],
    [.Shin, .Yod, .Resh, .Yod, .KafFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Kaf, .Nun, .Vav, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 34 ∧ verseTotal .Hebrew v1_248 = 2343 := ⟨rfl, rfl⟩

/-- Ezekiel 26:14 (Pym 61, 3750). -/
def v1_249 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Tsadi, .Het, .Yod, .Het],
    [.Samekh, .Lamed, .Ayin],
    [.Mem, .Shin, .Tet, .Het],
    [.Het, .Resh, .Mem, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Nun, .He],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 61 ∧ verseTotal .Hebrew v1_249 = 3750 := ⟨rfl, rfl⟩

/-- Ezekiel 26:15 (Pym 58, 3204). -/
def v1_250 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tsadi, .Vav, .Resh],
    [.He, .Lamed, .Alef],
    [.Mem, .Qof, .Vav, .Lamed],
    [.Mem, .Pe, .Lamed, .Tav, .KafFinal],
    [.Bet, .Alef, .Nun, .Qof],
    [.Het, .Lamed, .Lamed],
    [.Bet, .He, .Resh, .Gimel],
    [.He, .Resh, .Gimel],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Yod, .Resh, .Ayin, .Shin, .Vav],
    [.He, .Alef, .Yod, .Yod, .MemFinal]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 58 ∧ verseTotal .Hebrew v1_250 = 3204 := ⟨rfl, rfl⟩

/-- Ezekiel 26:16 (Pym 96, 6652). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Yod, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Resh, .Qof, .Mem, .Tav, .MemFinal],
    [.Yod, .Pe, .Shin, .Tet, .Vav],
    [.Het, .Resh, .Dalet, .Vav, .Tav],
    [.Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Vav, .Het, .Resh, .Dalet, .Vav],
    [.Lamed, .Resh, .Gimel, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 96 ∧ verseTotal .Hebrew v1_251 = 6652 := ⟨rfl, rfl⟩

/-- Ezekiel 26:17 (Pym 90, 6377). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Qof, .Yod, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .KafFinal],
    [.Alef, .Bet, .Dalet, .Tav],
    [.Nun, .Vav, .Shin, .Bet, .Tav],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Lamed, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Het, .Zayin, .Qof, .He],
    [.Bet, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Yod, .Shin, .Bet, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Het, .Tav, .Yod, .Tav, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .He]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 90 ∧ verseTotal .Hebrew v1_252 = 6377 := ⟨rfl, rfl⟩

/-- Ezekiel 26:18 (Pym 42, 2664). -/
def v1_253 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Yod, .Het, .Resh, .Dalet, .Vav],
    [.He, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Pe, .Lamed, .Tav, .KafFinal],
    [.Vav, .Nun, .Bet, .He, .Lamed, .Vav],
    [.He, .Alef, .Yod, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Alef, .Tav, .KafFinal]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 42 ∧ verseTotal .Hebrew v1_253 = 2664 := ⟨rfl, rfl⟩

/-- Ezekiel 26:19 (Pym 75, 5755). -/
def v1_254 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Ayin, .Yod, .Resh],
    [.Nun, .Het, .Resh, .Bet, .Tav],
    [.Kaf, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Shin, .Bet, .Vav],
    [.Bet, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Tav, .He, .Vav, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Vav, .KafFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 75 ∧ verseTotal .Hebrew v1_254 = 5755 := ⟨rfl, rfl⟩

/-- Ezekiel 26:20 (Pym 91, 7966). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .He, .Vav, .Shin, .Bet, .Tav, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav, .Tav],
    [.Kaf, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Yod],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Tsadi, .Bet, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 91 ∧ verseTotal .Hebrew v1_255 = 7966 := ⟨rfl, rfl⟩

/-- Ezekiel 26:21 (Pym 47, 2835). -/
def v1_256 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .He, .Vav, .Tav],
    [.Alef, .Tav, .Nun, .KafFinal],
    [.Vav, .Alef, .Yod, .Nun, .KafFinal],
    [.Vav, .Tav, .Bet, .Qof, .Shin, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 47 ∧ verseTotal .Hebrew v1_256 = 2835 := ⟨rfl, rfl⟩

/-- Ezekiel 27:1 (Pym 18, 575). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 18 ∧ verseTotal .Hebrew v1_257 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 27:2 (Pym 19, 1365). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Alef],
    [.Ayin, .Lamed],
    [.Tsadi, .Resh],
    [.Qof, .Yod, .Nun, .He]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 19 ∧ verseTotal .Hebrew v1_258 = 1365 := ⟨rfl, rfl⟩

/-- Ezekiel 27:3 (Pym 76, 5804). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Tsadi, .Vav, .Resh],
    [.He, .Yod, .Shin, .Bet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Bet, .Vav, .Alef, .Tav],
    [.Yod, .MemFinal],
    [.Resh, .Kaf, .Lamed, .Tav],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .Resh],
    [.Alef, .Tav],
    [.Alef, .Mem, .Resh, .Tav],
    [.Alef, .Nun, .Yod],
    [.Kaf, .Lamed, .Yod, .Lamed, .Tav],
    [.Yod, .Pe, .Yod]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 76 ∧ verseTotal .Hebrew v1_259 = 5804 := ⟨rfl, rfl⟩

/-- Ezekiel 27:4 (Pym 25, 493). -/
def v1_260 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed, .Yod, .KafFinal],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Kaf, .Lamed, .Lamed, .Vav],
    [.Yod, .Pe, .Yod, .KafFinal]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 25 ∧ verseTotal .Hebrew v1_260 = 493 := ⟨rfl, rfl⟩

/-- Ezekiel 27:5 (Pym 50, 4321). -/
def v1_261 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Mem, .Shin, .Nun, .Yod, .Resh],
    [.Bet, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Lamed, .Het, .Tav, .Yod, .MemFinal],
    [.Alef, .Resh, .Zayin],
    [.Mem, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Lamed, .Qof, .Het, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Tav, .Resh, .NunFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 50 ∧ verseTotal .Hebrew v1_261 = 4321 := ⟨rfl, rfl⟩

/-- Ezekiel 27:6 (Pym 43, 4120). -/
def v1_262 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Bet, .Shin, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Mem, .Shin, .Vav, .Tet, .Yod, .KafFinal],
    [.Qof, .Resh, .Shin, .KafFinal],
    [.Ayin, .Shin, .Vav],
    [.Shin, .NunFinal],
    [.Bet, .Tav],
    [.Alef, .Shin, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Yod, .Yod],
    [.Kaf, .Tav, .Yod, .MemFinal]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 43 ∧ verseTotal .Hebrew v1_262 = 4120 := ⟨rfl, rfl⟩

/-- Ezekiel 27:7 (Pym 57, 4385). -/
def v1_263 : VerseOf .Hebrew := [
    [.Shin, .Shin],
    [.Bet, .Resh, .Qof, .Mem, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .He],
    [.Mem, .Pe, .Resh, .Shin, .KafFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Lamed, .Nun, .Samekh],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Mem, .Alef, .Yod, .Yod],
    [.Alef, .Lamed, .Yod, .Shin, .He],
    [.He, .Yod, .He],
    [.Mem, .Kaf, .Samekh, .KafFinal]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 57 ∧ verseTotal .Hebrew v1_263 = 4385 := ⟨rfl, rfl⟩

/-- Ezekiel 27:8 (Pym 44, 1686). -/
def v1_264 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Bet, .Yod],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Resh, .Vav, .Dalet],
    [.He, .Yod, .Vav],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Het, .Kaf, .Mem, .Yod, .KafFinal],
    [.Tsadi, .Vav, .Resh],
    [.He, .Yod, .Vav],
    [.Bet, .KafFinal],
    [.He, .Mem, .He],
    [.Het, .Bet, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 44 ∧ verseTotal .Hebrew v1_264 = 1686 := ⟨rfl, rfl⟩

/-- Ezekiel 27:9 (Pym 59, 2023). -/
def v1_265 : VerseOf .Hebrew := [
    [.Zayin, .Qof, .Nun, .Yod],
    [.Gimel, .Bet, .Lamed],
    [.Vav, .Het, .Kaf, .Mem, .Yod, .He],
    [.He, .Yod, .Vav],
    [.Bet, .KafFinal],
    [.Mem, .Het, .Zayin, .Yod, .Qof, .Yod],
    [.Bet, .Dalet, .Qof, .KafFinal],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Het, .Yod, .He, .MemFinal],
    [.He, .Yod, .Vav],
    [.Bet, .KafFinal],
    [.Lamed, .Ayin, .Resh, .Bet],
    [.Mem, .Ayin, .Resh, .Bet, .KafFinal]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 59 ∧ verseTotal .Hebrew v1_265 = 2023 := ⟨rfl, rfl⟩

/-- Ezekiel 27:10 (Pym 53, 2917). -/
def v1_266 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Samekh],
    [.Vav, .Lamed, .Vav, .Dalet],
    [.Vav, .Pe, .Vav, .Tet],
    [.He, .Yod, .Vav],
    [.Bet, .Het, .Yod, .Lamed, .KafFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .KafFinal],
    [.Mem, .Gimel, .NunFinal],
    [.Vav, .Kaf, .Vav, .Bet, .Ayin],
    [.Tav, .Lamed, .Vav],
    [.Bet, .KafFinal],
    [.He, .Mem, .He],
    [.Nun, .Tav, .Nun, .Vav],
    [.He, .Dalet, .Resh, .KafFinal]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 53 ∧ verseTotal .Hebrew v1_266 = 2917 := ⟨rfl, rfl⟩

/-- Ezekiel 27:11 (Pym 76, 3400). -/
def v1_267 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .Dalet],
    [.Vav, .Het, .Yod, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Het, .Vav, .Mem, .Vav, .Tav, .Yod, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Gimel, .Mem, .Dalet, .Yod, .MemFinal],
    [.Bet, .Mem, .Gimel, .Dalet, .Lamed, .Vav, .Tav, .Yod, .KafFinal],
    [.He, .Yod, .Vav],
    [.Shin, .Lamed, .Tet, .Yod, .He, .MemFinal],
    [.Tav, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Het, .Vav, .Mem, .Vav, .Tav, .Yod, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.He, .Mem, .He],
    [.Kaf, .Lamed, .Lamed, .Vav],
    [.Yod, .Pe, .Yod, .KafFinal]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 76 ∧ verseTotal .Hebrew v1_267 = 3400 := ⟨rfl, rfl⟩

/-- Ezekiel 27:12 (Pym 47, 4131). -/
def v1_268 : VerseOf .Hebrew := [
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Samekh, .Het, .Resh, .Tav, .KafFinal],
    [.Mem, .Resh, .Bet],
    [.Kaf, .Lamed],
    [.He, .Vav, .NunFinal],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Bet, .Dalet, .Yod, .Lamed],
    [.Vav, .Ayin, .Vav, .Pe, .Resh, .Tav],
    [.Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod, .KafFinal]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 47 ∧ verseTotal .Hebrew v1_268 = 4131 := ⟨rfl, rfl⟩

/-- Ezekiel 27:13 (Pym 42, 3333). -/
def v1_269 : VerseOf .Hebrew := [
    [.Yod, .Vav, .NunFinal],
    [.Tav, .Bet, .Lamed],
    [.Vav, .Mem, .Shin, .KafFinal],
    [.He, .Mem, .He],
    [.Resh, .Kaf, .Lamed, .Yod, .KafFinal],
    [.Bet, .Nun, .Pe, .Shin],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Nun, .Tav, .Nun, .Vav],
    [.Mem, .Ayin, .Resh, .Bet, .KafFinal]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 42 ∧ verseTotal .Hebrew v1_269 = 3333 := ⟨rfl, rfl⟩

/-- Ezekiel 27:14 (Pym 38, 2929). -/
def v1_270 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Yod, .Tav],
    [.Tav, .Vav, .Gimel, .Resh, .Mem, .He],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Pe, .Resh, .Dalet, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod, .KafFinal]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 38 ∧ verseTotal .Hebrew v1_270 = 2929 := ⟨rfl, rfl⟩

/-- Ezekiel 27:15 (Pym 50, 3504). -/
def v1_271 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Dalet, .Dalet, .NunFinal],
    [.Resh, .Kaf, .Lamed, .Yod, .KafFinal],
    [.Alef, .Yod, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Samekh, .Het, .Resh, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Qof, .Resh, .Nun, .Vav, .Tav],
    [.Shin, .NunFinal],
    [.Vav, .He, .Vav, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Shin, .Kaf, .Resh, .KafFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 50 ∧ verseTotal .Hebrew v1_271 = 3504 := ⟨rfl, rfl⟩

/-- Ezekiel 27:16 (Pym 56, 3886). -/
def v1_272 : VerseOf .Hebrew := [
    [.Alef, .Resh, .MemFinal],
    [.Samekh, .Het, .Resh, .Tav, .KafFinal],
    [.Mem, .Resh, .Bet],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Bet, .Nun, .Pe, .KafFinal],
    [.Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Resh, .Qof, .Mem, .He],
    [.Vav, .Bet, .Vav, .TsadiFinal],
    [.Vav, .Resh, .Alef, .Mem, .Tav],
    [.Vav, .Kaf, .Dalet, .Kaf, .Dalet],
    [.Nun, .Tav, .Nun, .Vav],
    [.Bet, .Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod, .KafFinal]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 56 ∧ verseTotal .Hebrew v1_272 = 3886 := ⟨rfl, rfl⟩

/-- Ezekiel 27:17 (Pym 55, 3718). -/
def v1_273 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .He],
    [.Resh, .Kaf, .Lamed, .Yod, .KafFinal],
    [.Bet, .Het, .Tet, .Yod],
    [.Mem, .Nun, .Yod, .Tav],
    [.Vav, .Pe, .Nun, .Gimel],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Vav, .Tsadi, .Resh, .Yod],
    [.Nun, .Tav, .Nun, .Vav],
    [.Mem, .Ayin, .Resh, .Bet, .KafFinal]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 55 ∧ verseTotal .Hebrew v1_273 = 3718 := ⟨rfl, rfl⟩

/-- Ezekiel 27:18 (Pym 41, 2931). -/
def v1_274 : VerseOf .Hebrew := [
    [.Dalet, .Mem, .Shin, .Qof],
    [.Samekh, .Het, .Resh, .Tav, .KafFinal],
    [.Bet, .Resh, .Bet],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Mem, .Resh, .Bet],
    [.Kaf, .Lamed],
    [.He, .Vav, .NunFinal],
    [.Bet, .Yod, .Yod, .NunFinal],
    [.Het, .Lamed, .Bet, .Vav, .NunFinal],
    [.Vav, .Tsadi, .Mem, .Resh],
    [.Tsadi, .Het, .Resh]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 41 ∧ verseTotal .Hebrew v1_274 = 2931 := ⟨rfl, rfl⟩

/-- Ezekiel 27:19 (Pym 48, 2528). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .NunFinal],
    [.Vav, .Yod, .Vav, .NunFinal],
    [.Mem, .Alef, .Vav, .Zayin, .Lamed],
    [.Bet, .Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod, .KafFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Qof, .Dalet, .He],
    [.Vav, .Qof, .Nun, .He],
    [.Bet, .Mem, .Ayin, .Resh, .Bet, .KafFinal],
    [.He, .Yod, .He]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 48 ∧ verseTotal .Hebrew v1_275 = 2528 := ⟨rfl, rfl⟩

/-- Ezekiel 27:20 (Pym 21, 1394). -/
def v1_276 : VerseOf .Hebrew := [
    [.Dalet, .Dalet, .NunFinal],
    [.Resh, .Kaf, .Lamed, .Tav, .KafFinal],
    [.Bet, .Bet, .Gimel, .Dalet, .Yod],
    [.Het, .Pe, .Shin],
    [.Lamed, .Resh, .Kaf, .Bet, .He]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 21 ∧ verseTotal .Hebrew v1_276 = 1394 := ⟨rfl, rfl⟩

/-- Ezekiel 27:21 (Pym 49, 2610). -/
def v1_277 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Qof, .Dalet, .Resh],
    [.He, .Mem, .He],
    [.Samekh, .Het, .Resh, .Yod],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Bet, .MemFinal],
    [.Samekh, .Het, .Resh, .Yod, .KafFinal]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 49 ∧ verseTotal .Hebrew v1_277 = 2610 := ⟨rfl, rfl⟩

/-- Ezekiel 27:22 (Pym 55, 3226). -/
def v1_278 : VerseOf .Hebrew := [
    [.Resh, .Kaf, .Lamed, .Yod],
    [.Shin, .Bet, .Alef],
    [.Vav, .Resh, .Ayin, .Mem, .He],
    [.He, .Mem, .He],
    [.Resh, .Kaf, .Lamed, .Yod, .KafFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Zayin, .He, .Bet],
    [.Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod, .KafFinal]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 55 ∧ verseTotal .Hebrew v1_278 = 3226 := ⟨rfl, rfl⟩

/-- Ezekiel 27:23 (Pym 31, 2303). -/
def v1_279 : VerseOf .Hebrew := [
    [.Het, .Resh, .NunFinal],
    [.Vav, .Kaf, .Nun, .He],
    [.Vav, .Ayin, .Dalet, .NunFinal],
    [.Resh, .Kaf, .Lamed, .Yod],
    [.Shin, .Bet, .Alef],
    [.Alef, .Shin, .Vav, .Resh],
    [.Kaf, .Lamed, .Mem, .Dalet],
    [.Resh, .Kaf, .Lamed, .Tav, .KafFinal]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 31 ∧ verseTotal .Hebrew v1_279 = 2303 := ⟨rfl, rfl⟩

/-- Ezekiel 27:24 (Pym 65, 3592). -/
def v1_280 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Resh, .Kaf, .Lamed, .Yod, .KafFinal],
    [.Bet, .Mem, .Kaf, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Bet, .Gimel, .Lamed, .Vav, .Mem, .Yod],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Resh, .Qof, .Mem, .He],
    [.Vav, .Bet, .Gimel, .Nun, .Zayin, .Yod],
    [.Bet, .Resh, .Mem, .Yod, .MemFinal],
    [.Bet, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Het, .Bet, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Bet, .Mem, .Resh, .Kaf, .Lamed, .Tav, .KafFinal]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 65 ∧ verseTotal .Hebrew v1_280 = 3592 := ⟨rfl, rfl⟩

/-- Ezekiel 27:25 (Pym 43, 4053). -/
def v1_281 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Shin, .Resh, .Vav, .Tav, .Yod, .KafFinal],
    [.Mem, .Ayin, .Resh, .Bet, .KafFinal],
    [.Vav, .Tav, .Mem, .Lamed, .Alef, .Yod],
    [.Vav, .Tav, .Kaf, .Bet, .Dalet, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Lamed, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 43 ∧ verseTotal .Hebrew v1_281 = 4053 := ⟨rfl, rfl⟩

/-- Ezekiel 27:26 (Pym 41, 2202). -/
def v1_282 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav, .KafFinal],
    [.He, .Shin, .Tet, .Yod, .MemFinal],
    [.Alef, .Tav, .KafFinal],
    [.Resh, .Vav, .Het],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Shin, .Bet, .Resh, .KafFinal],
    [.Bet, .Lamed, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 41 ∧ verseTotal .Hebrew v1_282 = 2202 := ⟨rfl, rfl⟩

/-- Ezekiel 27:27 (Pym 102, 5217). -/
def v1_283 : VerseOf .Hebrew := [
    [.He, .Vav, .Nun, .KafFinal],
    [.Vav, .Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod, .KafFinal],
    [.Mem, .Ayin, .Resh, .Bet, .KafFinal],
    [.Mem, .Lamed, .Het, .Yod, .KafFinal],
    [.Vav, .Het, .Bet, .Lamed, .Yod, .KafFinal],
    [.Mem, .Het, .Zayin, .Yod, .Qof, .Yod],
    [.Bet, .Dalet, .Qof, .KafFinal],
    [.Vav, .Ayin, .Resh, .Bet, .Yod],
    [.Mem, .Ayin, .Resh, .Bet, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Qof, .He, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Lamed, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Pe, .Lamed, .Tav, .KafFinal]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 102 ∧ verseTotal .Hebrew v1_283 = 5217 := ⟨rfl, rfl⟩

/-- Ezekiel 27:28 (Pym 24, 2348). -/
def v1_284 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Zayin, .Ayin, .Qof, .Tav],
    [.Het, .Bet, .Lamed, .Yod, .KafFinal],
    [.Yod, .Resh, .Ayin, .Shin, .Vav],
    [.Mem, .Gimel, .Resh, .Shin, .Vav, .Tav]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 24 ∧ verseTotal .Hebrew v1_284 = 2348 := ⟨rfl, rfl⟩

/-- Ezekiel 27:29 (Pym 49, 2723). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Mem, .Alef, .Nun, .Yod, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Tav, .Pe, .Shin, .Yod],
    [.Mem, .Shin, .Vav, .Tet],
    [.Mem, .Lamed, .Het, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Bet, .Lamed, .Yod],
    [.He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 49 ∧ verseTotal .Hebrew v1_285 = 2723 := ⟨rfl, rfl⟩

/-- Ezekiel 27:30 (Pym 51, 3426). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Mem, .Resh, .He],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Pe, .Resh],
    [.Yod, .Tav, .Pe, .Lamed, .Shin, .Vav]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 51 ∧ verseTotal .Hebrew v1_286 = 3426 := ⟨rfl, rfl⟩

/-- Ezekiel 27:31 (Pym 44, 2573). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Yod, .Het, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Qof, .Resh, .Het, .He],
    [.Vav, .Het, .Gimel, .Resh, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Mem, .Resh],
    [.Nun, .Pe, .Shin],
    [.Mem, .Samekh, .Pe, .Dalet],
    [.Mem, .Resh]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 44 ∧ verseTotal .Hebrew v1_287 = 2573 := ⟨rfl, rfl⟩

/-- Ezekiel 27:32 (Pym 45, 1962). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Qof, .Yod, .Nun, .He],
    [.Vav, .Qof, .Vav, .Nun, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Yod],
    [.Kaf, .Tsadi, .Vav, .Resh],
    [.Kaf, .Dalet, .Mem, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 45 ∧ verseTotal .Hebrew v1_288 = 1962 := ⟨rfl, rfl⟩

/-- Ezekiel 27:33 (Pym 56, 3996). -/
def v1_289 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Alef, .Tav],
    [.Ayin, .Zayin, .Bet, .Vav, .Nun, .Yod, .KafFinal],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Shin, .Bet, .Ayin, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Resh, .Bet],
    [.He, .Vav, .Nun, .Yod, .KafFinal],
    [.Vav, .Mem, .Ayin, .Resh, .Bet, .Yod, .KafFinal],
    [.He, .Ayin, .Shin, .Resh, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 56 ∧ verseTotal .Hebrew v1_289 = 3996 := ⟨rfl, rfl⟩

/-- Ezekiel 27:34 (Pym 42, 3071). -/
def v1_290 : VerseOf .Hebrew := [
    [.Ayin, .Tav],
    [.Nun, .Shin, .Bet, .Resh, .Tav],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Ayin, .Mem, .Qof, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .Bet, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Qof, .He, .Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Nun, .Pe, .Lamed, .Vav]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 42 ∧ verseTotal .Hebrew v1_290 = 3071 := ⟨rfl, rfl⟩

/-- Ezekiel 27:35 (Pym 41, 2747). -/
def v1_291 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Yod, .Yod, .MemFinal],
    [.Shin, .Mem, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Shin, .Ayin, .Resh, .Vav],
    [.Shin, .Ayin, .Resh],
    [.Resh, .Ayin, .Mem, .Vav],
    [.Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 41 ∧ verseTotal .Hebrew v1_291 = 2747 := ⟨rfl, rfl⟩

/-- Ezekiel 27:36 (Pym 38, 2391). -/
def v1_292 : VerseOf .Hebrew := [
    [.Samekh, .Het, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Shin, .Resh, .Qof, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Lamed, .He, .Vav, .Tav],
    [.He, .Yod, .Yod, .Tav],
    [.Vav, .Alef, .Yod, .Nun, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 38 ∧ verseTotal .Hebrew v1_292 = 2391 := ⟨rfl, rfl⟩

/-- Ezekiel 28:1 (Pym 18, 575). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 18 ∧ verseTotal .Hebrew v1_293 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 28:2 (Pym 95, 4874). -/
def v1_294 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Gimel, .Yod, .Dalet],
    [.Tsadi, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Gimel, .Bet, .He],
    [.Lamed, .Bet, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Mem, .Vav, .Shin, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Lamed, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Lamed],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 95 ∧ verseTotal .Hebrew v1_294 = 4874 := ⟨rfl, rfl⟩

/-- Ezekiel 28:3 (Pym 27, 1422). -/
def v1_295 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Het, .Kaf, .MemFinal],
    [.Alef, .Tav, .He],
    [.Mem, .Dalet, .Nun, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Samekh, .Tav, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Mem, .Vav, .KafFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 27 ∧ verseTotal .Hebrew v1_295 = 1422 := ⟨rfl, rfl⟩

/-- Ezekiel 28:4 (Pym 43, 3945). -/
def v1_296 : VerseOf .Hebrew := [
    [.Bet, .Het, .Kaf, .Mem, .Tav, .KafFinal],
    [.Vav, .Bet, .Tav, .Bet, .Vav, .Nun, .Tav, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .KafFinal],
    [.Het, .Yod, .Lamed],
    [.Vav, .Tav, .Ayin, .Shin],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 43 ∧ verseTotal .Hebrew v1_296 = 3945 := ⟨rfl, rfl⟩

/-- Ezekiel 28:5 (Pym 37, 2199). -/
def v1_297 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet],
    [.Het, .Kaf, .Mem, .Tav, .KafFinal],
    [.Bet, .Resh, .Kaf, .Lamed, .Tav, .KafFinal],
    [.He, .Resh, .Bet, .Yod, .Tav],
    [.Het, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Gimel, .Bet, .He],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Bet, .Het, .Yod, .Lamed, .KafFinal]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 37 ∧ verseTotal .Hebrew v1_297 = 2199 := ⟨rfl, rfl⟩

/-- Ezekiel 28:6 (Pym 36, 2000). -/
def v1_298 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Tav, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 36 ∧ verseTotal .Hebrew v1_298 = 2000 := ⟨rfl, rfl⟩

/-- Ezekiel 28:7 (Pym 60, 3425). -/
def v1_299 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Yod, .Qof, .Vav],
    [.Het, .Resh, .Bet, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Pe, .Yod],
    [.Het, .Kaf, .Mem, .Tav, .KafFinal],
    [.Vav, .Het, .Lamed, .Lamed, .Vav],
    [.Yod, .Pe, .Ayin, .Tav, .KafFinal]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 60 ∧ verseTotal .Hebrew v1_299 = 3425 := ⟨rfl, rfl⟩

/-- Ezekiel 28:8 (Pym 29, 2133). -/
def v1_300 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Het, .Tav],
    [.Yod, .Vav, .Resh, .Dalet, .Vav, .KafFinal],
    [.Vav, .Mem, .Tav, .He],
    [.Mem, .Mem, .Vav, .Tav, .Yod],
    [.Het, .Lamed, .Lamed],
    [.Bet, .Lamed, .Bet],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 29 ∧ verseTotal .Hebrew v1_300 = 2133 := ⟨rfl, rfl⟩

/-- Ezekiel 28:9 (Pym 45, 2111). -/
def v1_301 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Resh, .Gimel, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Het, .Lamed, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 45 ∧ verseTotal .Hebrew v1_301 = 2111 := ⟨rfl, rfl⟩

/-- Ezekiel 28:10 (Pym 41, 2814). -/
def v1_302 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Tav, .Yod],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Tav, .Mem, .Vav, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 41 ∧ verseTotal .Hebrew v1_302 = 2814 := ⟨rfl, rfl⟩

/-- Ezekiel 28:11 (Pym 18, 575). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 18 ∧ verseTotal .Hebrew v1_303 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 28:12 (Pym 66, 4169). -/
def v1_304 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Alef],
    [.Qof, .Yod, .Nun, .He],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Resh],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Het, .Vav, .Tav, .MemFinal],
    [.Tav, .Kaf, .Nun, .Yod, .Tav],
    [.Mem, .Lamed, .Alef],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Kaf, .Lamed, .Yod, .Lamed],
    [.Yod, .Pe, .Yod]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 66 ∧ verseTotal .Hebrew v1_304 = 4169 := ⟨rfl, rfl⟩

/-- Ezekiel 28:13 (Pym 101, 6695). -/
def v1_305 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Dalet, .NunFinal],
    [.Gimel, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Mem, .Samekh, .Kaf, .Tav, .KafFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Pe, .Tet, .Dalet, .He],
    [.Vav, .Yod, .He, .Lamed, .MemFinal],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Shin, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .He],
    [.Samekh, .Pe, .Yod, .Resh],
    [.Nun, .Pe, .KafFinal],
    [.Vav, .Bet, .Resh, .Qof, .Tav],
    [.Vav, .Zayin, .He, .Bet],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Tav, .Pe, .Yod, .KafFinal],
    [.Vav, .Nun, .Qof, .Bet, .Yod, .KafFinal],
    [.Bet, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Bet, .Resh, .Alef, .KafFinal],
    [.Kaf, .Vav, .Nun, .Nun, .Vav]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 101 ∧ verseTotal .Hebrew v1_305 = 6695 := ⟨rfl, rfl⟩

/-- Ezekiel 28:14 (Pym 52, 4788). -/
def v1_306 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Kaf, .Resh, .Vav, .Bet],
    [.Mem, .Mem, .Shin, .Het],
    [.He, .Samekh, .Vav, .Kaf, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Bet, .He, .Resh],
    [.Qof, .Dalet, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Bet, .Nun, .Yod],
    [.Alef, .Shin],
    [.He, .Tav, .He, .Lamed, .Kaf, .Tav]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 52 ∧ verseTotal .Hebrew v1_306 = 4788 := ⟨rfl, rfl⟩

/-- Ezekiel 28:15 (Pym 35, 2264). -/
def v1_307 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.He, .Bet, .Resh, .Alef, .KafFinal],
    [.Ayin, .Dalet],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Ayin, .Vav, .Lamed, .Tav, .He],
    [.Bet, .KafFinal]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 35 ∧ verseTotal .Hebrew v1_307 = 2264 := ⟨rfl, rfl⟩

/-- Ezekiel 28:16 (Pym 60, 3550). -/
def v1_308 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Bet],
    [.Resh, .Kaf, .Lamed, .Tav, .KafFinal],
    [.Mem, .Lamed, .Vav],
    [.Tav, .Vav, .Kaf, .KafFinal],
    [.Het, .Mem, .Samekh],
    [.Vav, .Tav, .Het, .Tet, .Alef],
    [.Vav, .Alef, .Het, .Lamed, .Lamed, .KafFinal],
    [.Mem, .He, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Resh, .Vav, .Bet],
    [.He, .Samekh, .Kaf, .KafFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Alef, .Bet, .Nun, .Yod],
    [.Alef, .Shin]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 60 ∧ verseTotal .Hebrew v1_308 = 3550 := ⟨rfl, rfl⟩

/-- Ezekiel 28:17 (Pym 59, 4690). -/
def v1_309 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .He],
    [.Lamed, .Bet, .KafFinal],
    [.Bet, .Yod, .Pe, .Yod, .KafFinal],
    [.Shin, .Het, .Tav],
    [.Het, .Kaf, .Mem, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Pe, .Ayin, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Shin, .Lamed, .Kaf, .Tav, .Yod, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Resh, .Alef, .Vav, .He],
    [.Bet, .KafFinal]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 59 ∧ verseTotal .Hebrew v1_309 = 4690 := ⟨rfl, rfl⟩

/-- Ezekiel 28:18 (Pym 73, 5131). -/
def v1_310 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Bet],
    [.Ayin, .Vav, .Nun, .Yod, .KafFinal],
    [.Bet, .Ayin, .Vav, .Lamed],
    [.Resh, .Kaf, .Lamed, .Tav, .KafFinal],
    [.Het, .Lamed, .Lamed, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod, .KafFinal],
    [.Vav, .Alef, .Vav, .Tsadi, .Alef],
    [.Alef, .Shin],
    [.Mem, .Tav, .Vav, .Kaf, .KafFinal],
    [.He, .Yod, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav, .Nun, .KafFinal],
    [.Lamed, .Alef, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Yod, .KafFinal]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 73 ∧ verseTotal .Hebrew v1_310 = 5131 := ⟨rfl, rfl⟩

/-- Ezekiel 28:19 (Pym 41, 2023). -/
def v1_311 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod, .KafFinal],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Shin, .Mem, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Lamed, .He, .Vav, .Tav],
    [.He, .Yod, .Yod, .Tav],
    [.Vav, .Alef, .Yod, .Nun, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 41 ∧ verseTotal .Hebrew v1_311 = 2023 := ⟨rfl, rfl⟩

/-- Ezekiel 28:20 (Pym 18, 575). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 18 ∧ verseTotal .Hebrew v1_312 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 28:21 (Pym 28, 977). -/
def v1_313 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 28 ∧ verseTotal .Hebrew v1_313 = 977 := ⟨rfl, rfl⟩

/-- Ezekiel 28:22 (Pym 79, 4673). -/
def v1_314 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .Nun, .Kaf, .Bet, .Dalet, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .KafFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Shin, .Vav, .Tav, .Yod],
    [.Bet, .He],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Nun, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Bet, .He]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 79 ∧ verseTotal .Hebrew v1_314 = 4673 := ⟨rfl, rfl⟩

/-- Ezekiel 28:23 (Pym 62, 2895). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Bet, .He],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Dalet, .MemFinal],
    [.Bet, .Het, .Vav, .Tsadi, .Vav, .Tav, .Yod, .He],
    [.Vav, .Nun, .Pe, .Lamed, .Lamed],
    [.Het, .Lamed, .Lamed],
    [.Bet, .Tav, .Vav, .Kaf, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 62 ∧ verseTotal .Hebrew v1_315 = 2895 := ⟨rfl, rfl⟩

/-- Ezekiel 28:24 (Pym 73, 3526). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Samekh, .Lamed, .Vav, .NunFinal],
    [.Mem, .Mem, .Alef, .Yod, .Resh],
    [.Vav, .Qof, .Vav, .TsadiFinal],
    [.Mem, .Kaf, .Alef, .Bet],
    [.Mem, .Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .MemFinal],
    [.He, .Shin, .Alef, .Tet, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 73 ∧ verseTotal .Hebrew v1_316 = 3526 := ⟨rfl, rfl⟩

/-- Ezekiel 28:25 (Pym 92, 6683). -/
def v1_317 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Bet, .Tsadi, .Yod],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Tsadi, .Vav],
    [.Bet, .MemFinal],
    [.Vav, .Nun, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Bet, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 92 ∧ verseTotal .Hebrew v1_317 = 6683 := ⟨rfl, rfl⟩

/-- Ezekiel 28:26 (Pym 91, 4777). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Bet, .Nun, .Vav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Nun, .Tet, .Ayin, .Vav],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Bet, .Tet, .Het],
    [.Bet, .Ayin, .Shin, .Vav, .Tav, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Shin, .Alef, .Tet, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 91 ∧ verseTotal .Hebrew v1_318 = 4777 := ⟨rfl, rfl⟩

/-- Ezekiel 29:1 (Pym 45, 3812). -/
def v1_319 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .He],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod, .Tav],
    [.Bet, .Ayin, .Shin, .Resh, .Yod],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 45 ∧ verseTotal .Hebrew v1_319 = 3812 := ⟨rfl, rfl⟩

/-- Ezekiel 29:2 (Pym 46, 2253). -/
def v1_320 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed, .He]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 46 ∧ verseTotal .Hebrew v1_320 = 2253 := ⟨rfl, rfl⟩

/-- Ezekiel 29:3 (Pym 86, 5695). -/
def v1_321 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Tav, .Nun, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Resh, .Bet, .TsadiFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Yod, .Alef, .Resh, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Yod, .Alef, .Resh, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 86 ∧ verseTotal .Hebrew v1_321 = 5695 := ⟨rfl, rfl⟩

/-- Ezekiel 29:4 (Pym 81, 7530). -/
def v1_322 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Het, .Het, .Yod, .Yod, .MemFinal],
    [.Bet, .Lamed, .Het, .Yod, .Yod, .KafFinal],
    [.Vav, .He, .Dalet, .Bet, .Qof, .Tav, .Yod],
    [.Dalet, .Gimel, .Tav],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal],
    [.Bet, .Qof, .Shin, .Qof, .Shin, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .Yod, .KafFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Gimel, .Tav],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal],
    [.Bet, .Qof, .Shin, .Qof, .Shin, .Tav, .Yod, .KafFinal],
    [.Tav, .Dalet, .Bet, .Qof]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 81 ∧ verseTotal .Hebrew v1_322 = 7530 := ⟨rfl, rfl⟩

/-- Ezekiel 29:5 (Pym 84, 7151). -/
def v1_323 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tet, .Shin, .Tav, .Yod, .KafFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Gimel, .Tav],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Tav, .Pe, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Bet, .TsadiFinal],
    [.Lamed, .Het, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 84 ∧ verseTotal .Hebrew v1_323 = 7151 := ⟨rfl, rfl⟩

/-- Ezekiel 29:6 (Pym 50, 3554). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.He, .Yod, .Vav, .Tav, .MemFinal],
    [.Mem, .Shin, .Ayin, .Nun, .Tav],
    [.Qof, .Nun, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 50 ∧ verseTotal .Hebrew v1_324 = 3554 := ⟨rfl, rfl⟩

/-- Ezekiel 29:7 (Pym 59, 5560). -/
def v1_325 : VerseOf .Hebrew := [
    [.Bet, .Tav, .Pe, .Shin, .MemFinal],
    [.Bet, .KafFinal],
    [.Bet, .Kaf, .Pe, .KafFinal],
    [.Tav, .Resh, .Vav, .TsadiFinal],
    [.Vav, .Bet, .Qof, .Ayin, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Vav, .Bet, .He, .Shin, .Ayin, .Nun, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Tav, .Shin, .Bet, .Resh],
    [.Vav, .He, .Ayin, .Mem, .Dalet, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .MemFinal]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 59 ∧ verseTotal .Hebrew v1_325 = 5560 := ⟨rfl, rfl⟩

/-- Ezekiel 29:8 (Pym 48, 1809). -/
def v1_326 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Het, .Resh, .Bet],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 48 ∧ verseTotal .Hebrew v1_326 = 1809 := ⟨rfl, rfl⟩

/-- Ezekiel 29:9 (Pym 57, 3425). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Mem, .He],
    [.Vav, .Het, .Resh, .Bet, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .Alef, .Resh],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Yod]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 57 ∧ verseTotal .Hebrew v1_327 = 3425 := ⟨rfl, rfl⟩

/-- Ezekiel 29:10 (Pym 66, 4418). -/
def v1_328 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Het, .Resh, .Bet],
    [.Shin, .Mem, .Mem, .He],
    [.Mem, .Mem, .Gimel, .Dalet, .Lamed],
    [.Samekh, .Vav, .Nun, .He],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Kaf, .Vav, .Shin]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 66 ∧ verseTotal .Hebrew v1_328 = 4418 := ⟨rfl, rfl⟩

/-- Ezekiel 29:11 (Pym 45, 3406). -/
def v1_329 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Bet, .He],
    [.Resh, .Gimel, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Resh, .Gimel, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Bet, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 45 ∧ verseTotal .Hebrew v1_329 = 3406 := ⟨rfl, rfl⟩

/-- Ezekiel 29:12 (Pym 101, 10282). -/
def v1_330 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Nun, .Shin, .Mem, .Vav, .Tav],
    [.Vav, .Ayin, .Resh, .Yod, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .He, .Pe, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Yod, .Tav, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 101 ∧ verseTotal .Hebrew v1_330 = 10282 := ⟨rfl, rfl⟩

/-- Ezekiel 29:13 (Pym 55, 3596). -/
def v1_331 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Tsadi, .Vav],
    [.Shin, .Mem, .He]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 55 ∧ verseTotal .Hebrew v1_331 = 3596 := ⟨rfl, rfl⟩

/-- Ezekiel 29:14 (Pym 59, 6422). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Tav, .Resh, .Vav, .Samekh],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Kaf, .Vav, .Resh, .Tav, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Mem, .Lamed, .Kaf, .He],
    [.Shin, .Pe, .Lamed, .He]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 59 ∧ verseTotal .Hebrew v1_332 = 6422 := ⟨rfl, rfl⟩

/-- Ezekiel 29:15 (Pym 57, 4621). -/
def v1_333 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Shin, .Pe, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Shin, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Ayin, .Tet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Resh, .Dalet, .Vav, .Tav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 57 ∧ verseTotal .Hebrew v1_333 = 4621 := ⟨rfl, rfl⟩

/-- Ezekiel 29:16 (Pym 62, 2742). -/
def v1_334 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Bet, .Tet, .Het],
    [.Mem, .Zayin, .Kaf, .Yod, .Resh],
    [.Ayin, .Vav, .NunFinal],
    [.Bet, .Pe, .Nun, .Vav, .Tav, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 62 ∧ verseTotal .Hebrew v1_334 = 2742 := ⟨rfl, rfl⟩

/-- Ezekiel 29:17 (Pym 48, 2866). -/
def v1_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .He],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 48 ∧ verseTotal .Hebrew v1_335 = 2866 := ⟨rfl, rfl⟩

/-- Ezekiel 29:18 (Pym 100, 5410). -/
def v1_336 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.He, .Ayin, .Bet, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Het, .Yod, .Lamed, .Vav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Alef, .Lamed],
    [.Tsadi, .Resh],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Mem, .Qof, .Resh, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Mem, .Resh, .Vav, .Tet, .He],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Het, .Yod, .Lamed, .Vav],
    [.Mem, .Tsadi, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 100 ∧ verseTotal .Hebrew v1_336 = 5410 := ⟨rfl, rfl⟩

/-- Ezekiel 29:19 (Pym 85, 5125). -/
def v1_337 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.He, .Mem, .Nun, .He],
    [.Vav, .Shin, .Lamed, .Lamed],
    [.Shin, .Lamed, .Lamed, .He],
    [.Vav, .Bet, .Zayin, .Zayin],
    [.Bet, .Zayin, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Shin, .Kaf, .Resh],
    [.Lamed, .Het, .Yod, .Lamed, .Vav]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 85 ∧ verseTotal .Hebrew v1_337 = 5125 := ⟨rfl, rfl⟩

/-- Ezekiel 29:20 (Pym 48, 4237). -/
def v1_338 : VerseOf .Hebrew := [
    [.Pe, .Ayin, .Lamed, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet],
    [.Bet, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 48 ∧ verseTotal .Hebrew v1_338 = 4237 := ⟨rfl, rfl⟩

/-- Ezekiel 29:21 (Pym 57, 3374). -/
def v1_339 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tsadi, .Mem, .Yod, .Het],
    [.Qof, .Resh, .NunFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Pe, .Tav, .Het, .Vav, .NunFinal],
    [.Pe, .He],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 57 ∧ verseTotal .Hebrew v1_339 = 3374 := ⟨rfl, rfl⟩

/-- Ezekiel 30:1 (Pym 18, 575). -/
def v1_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 18 ∧ verseTotal .Hebrew v1_340 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 30:2 (Pym 39, 1346). -/
def v1_341 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.He, .He],
    [.Lamed, .Yod, .Vav, .MemFinal]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 39 ∧ verseTotal .Hebrew v1_341 = 1346 := ⟨rfl, rfl⟩

/-- Ezekiel 30:3 (Pym 38, 1605). -/
def v1_342 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Qof, .Resh, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Yod, .Vav, .MemFinal],
    [.Ayin, .Nun, .NunFinal],
    [.Ayin, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 38 ∧ verseTotal .Hebrew v1_342 = 1605 := ⟨rfl, rfl⟩

/-- Ezekiel 30:4 (Pym 63, 3131). -/
def v1_343 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .He],
    [.Het, .Resh, .Bet],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Het, .Lamed, .Het, .Lamed, .He],
    [.Bet, .Kaf, .Vav, .Shin],
    [.Bet, .Nun, .Pe, .Lamed],
    [.Het, .Lamed, .Lamed],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Vav, .Nun, .He, .Resh, .Samekh, .Vav],
    [.Yod, .Samekh, .Vav, .Dalet, .Tav, .Yod, .He]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 63 ∧ verseTotal .Hebrew v1_343 = 3131 := ⟨rfl, rfl⟩

/-- Ezekiel 30:5 (Pym 45, 2595). -/
def v1_344 : VerseOf .Hebrew := [
    [.Kaf, .Vav, .Shin],
    [.Vav, .Pe, .Vav, .Tet],
    [.Vav, .Lamed, .Vav, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Kaf, .Vav, .Bet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 45 ∧ verseTotal .Hebrew v1_344 = 2595 := ⟨rfl, rfl⟩

/-- Ezekiel 30:6 (Pym 64, 2101). -/
def v1_345 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.Samekh, .Mem, .Kaf, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Ayin, .Zayin, .He],
    [.Mem, .Mem, .Gimel, .Dalet, .Lamed],
    [.Samekh, .Vav, .Nun, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 64 ∧ verseTotal .Hebrew v1_345 = 2101 := ⟨rfl, rfl⟩

/-- Ezekiel 30:7 (Pym 44, 4509). -/
def v1_346 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Nun, .Shin, .Mem, .Vav, .Tav],
    [.Vav, .Ayin, .Resh, .Yod, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Nun, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Tav, .He, .Yod, .Yod, .Nun, .He]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 44 ∧ verseTotal .Hebrew v1_346 = 4509 := ⟨rfl, rfl⟩

/-- Ezekiel 30:8 (Pym 39, 2614). -/
def v1_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Bet, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Zayin, .Resh, .Yod, .He]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 39 ∧ verseTotal .Hebrew v1_347 = 2614 := ⟨rfl, rfl⟩

/-- Ezekiel 30:9 (Pym 71, 2768). -/
def v1_348 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .He, .Het, .Resh, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Vav, .Shin],
    [.Bet, .Tet, .Het],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Het, .Lamed, .Het, .Lamed, .He],
    [.Bet, .He, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Bet, .Alef, .He]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 71 ∧ verseTotal .Hebrew v1_348 = 2768 := ⟨rfl, rfl⟩

/-- Ezekiel 30:10 (Pym 48, 2675). -/
def v1_349 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Vav, .NunFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 48 ∧ verseTotal .Hebrew v1_349 = 2675 := ⟨rfl, rfl⟩

/-- Ezekiel 30:11 (Pym 66, 4424). -/
def v1_350 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Vav, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Shin, .Het, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Resh, .Yod, .Qof, .Vav],
    [.Het, .Resh, .Bet, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Het, .Lamed, .Lamed]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 66 ∧ verseTotal .Hebrew v1_350 = 4424 := ⟨rfl, rfl⟩

/-- Ezekiel 30:12 (Pym 66, 5161). -/
def v1_351 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Yod, .Alef, .Resh, .Yod, .MemFinal],
    [.Het, .Resh, .Bet, .He],
    [.Vav, .Mem, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Dalet],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Mem, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Alef, .He],
    [.Bet, .Yod, .Dalet],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 66 ∧ verseTotal .Hebrew v1_351 = 5161 := ⟨rfl, rfl⟩

/-- Ezekiel 30:13 (Pym 82, 4892). -/
def v1_352 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Mem, .Nun, .PeFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Yod, .Resh, .Alef, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 82 ∧ verseTotal .Hebrew v1_352 = 4892 := ⟨rfl, rfl⟩

/-- Ezekiel 30:14 (Pym 38, 4575). -/
def v1_353 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Tav, .Resh, .Vav, .Samekh],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Tsadi, .Ayin, .NunFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Bet, .Nun, .Alef]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 38 ∧ verseTotal .Hebrew v1_353 = 4575 := ⟨rfl, rfl⟩

/-- Ezekiel 30:15 (Pym 38, 3191). -/
def v1_354 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Kaf, .Tav, .Yod],
    [.Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Samekh, .Yod, .NunFinal],
    [.Mem, .Ayin, .Vav, .Zayin],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Vav, .NunFinal],
    [.Nun, .Alef]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 38 ∧ verseTotal .Hebrew v1_354 = 3191 := ⟨rfl, rfl⟩

/-- Ezekiel 30:16 (Pym 45, 3377). -/
def v1_355 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Het, .Vav, .Lamed],
    [.Tav, .Het, .Yod, .Lamed],
    [.Samekh, .Yod, .NunFinal],
    [.Vav, .Nun, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .He, .Bet, .Qof, .Ayin],
    [.Vav, .Nun, .PeFinal],
    [.Tsadi, .Resh, .Yod],
    [.Yod, .Vav, .Mem, .MemFinal]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 45 ∧ verseTotal .Hebrew v1_355 = 3377 := ⟨rfl, rfl⟩

/-- Ezekiel 30:17 (Pym 35, 2064). -/
def v1_356 : VerseOf .Hebrew := [
    [.Bet, .Het, .Vav, .Resh, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Pe, .Yod],
    [.Bet, .Samekh, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Shin, .Bet, .Yod],
    [.Tav, .Lamed, .Kaf, .Nun, .He]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 35 ∧ verseTotal .Hebrew v1_356 = 2064 := ⟨rfl, rfl⟩

/-- Ezekiel 30:18 (Pym 74, 5629). -/
def v1_357 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav, .Het, .Pe, .Nun, .Het, .Samekh],
    [.Het, .Shin, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Shin, .Bet, .Resh, .Yod],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Tet, .Vav, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Bet, .Tav],
    [.Bet, .He],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Ayin, .Zayin, .He],
    [.He, .Yod, .Alef],
    [.Ayin, .Nun, .NunFinal],
    [.Yod, .Kaf, .Samekh, .Nun, .He],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Bet, .Shin, .Bet, .Yod],
    [.Tav, .Lamed, .Kaf, .Nun, .He]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 74 ∧ verseTotal .Hebrew v1_357 = 5629 := ⟨rfl, rfl⟩

/-- Ezekiel 30:19 (Pym 31, 1830). -/
def v1_358 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 31 ∧ verseTotal .Hebrew v1_358 = 1830 := ⟨rfl, rfl⟩

/-- Ezekiel 30:20 (Pym 47, 3216). -/
def v1_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Shin, .Bet, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 47 ∧ verseTotal .Hebrew v1_359 = 3216 := ⟨rfl, rfl⟩

/-- Ezekiel 30:21 (Pym 72, 6784). -/
def v1_360 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Het, .Bet, .Shin, .He],
    [.Lamed, .Tav, .Tav],
    [.Resh, .Pe, .Alef, .Vav, .Tav],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Het, .Tav, .Vav, .Lamed],
    [.Lamed, .Het, .Bet, .Shin, .He],
    [.Lamed, .Het, .Zayin, .Qof, .He],
    [.Lamed, .Tav, .Pe, .Shin],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 72 ∧ verseTotal .Hebrew v1_360 = 6784 := ⟨rfl, rfl⟩

/-- Ezekiel 30:22 (Pym 80, 6537). -/
def v1_361 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .Tav, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Zayin, .Qof, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Shin, .Bet, .Resh, .Tav],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Mem, .Yod, .Dalet, .Vav]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 80 ∧ verseTotal .Hebrew v1_361 = 6537 := ⟨rfl, rfl⟩

/-- Ezekiel 30:23 (Pym 31, 2801). -/
def v1_362 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Tsadi, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 31 ∧ verseTotal .Hebrew v1_362 = 2801 := ⟨rfl, rfl⟩

/-- Ezekiel 30:24 (Pym 68, 6563). -/
def v1_363 : VerseOf .Hebrew := [
    [.Vav, .Het, .Zayin, .Qof, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .Vav, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Het, .Resh, .Bet, .Yod],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Shin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .Vav, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Nun, .Alef, .Qof],
    [.Nun, .Alef, .Qof, .Vav, .Tav],
    [.Het, .Lamed, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 68 ∧ verseTotal .Hebrew v1_363 = 6563 := ⟨rfl, rfl⟩

/-- Ezekiel 30:25 (Pym 84, 5922). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Zayin, .Qof, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .Vav, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Tav, .Pe, .Lamed, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Tav, .Yod],
    [.Het, .Resh, .Bet, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Nun, .Tet, .He],
    [.Alef, .Vav, .Tav, .He],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 84 ∧ verseTotal .Hebrew v1_364 = 5922 := ⟨rfl, rfl⟩

/-- Ezekiel 30:26 (Pym 49, 3431). -/
def v1_365 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Tsadi, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 49 ∧ verseTotal .Hebrew v1_365 = 3431 := ⟨rfl, rfl⟩

/-- Ezekiel 31:1 (Pym 46, 2945). -/
def v1_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 46 ∧ verseTotal .Hebrew v1_366 = 2945 := ⟨rfl, rfl⟩

/-- Ezekiel 31:2 (Pym 43, 1932). -/
def v1_367 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Mem, .Vav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Yod],
    [.Dalet, .Mem, .Yod, .Tav],
    [.Bet, .Gimel, .Dalet, .Lamed, .KafFinal]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 43 ∧ verseTotal .Hebrew v1_367 = 1932 := ⟨rfl, rfl⟩

/-- Ezekiel 31:3 (Pym 55, 3797). -/
def v1_368 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Shin, .Vav, .Resh],
    [.Alef, .Resh, .Zayin],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Yod, .Pe, .He],
    [.Ayin, .Nun, .PeFinal],
    [.Vav, .Het, .Resh, .Shin],
    [.Mem, .Tsadi, .Lamed],
    [.Vav, .Gimel, .Bet, .He],
    [.Qof, .Vav, .Mem, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Ayin, .Bet, .Tav, .Yod, .MemFinal],
    [.He, .Yod, .Tav, .He],
    [.Tsadi, .Mem, .Resh, .Tav, .Vav]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 55 ∧ verseTotal .Hebrew v1_368 = 3797 := ⟨rfl, rfl⟩

/-- Ezekiel 31:4 (Pym 64, 5246). -/
def v1_369 : VerseOf .Hebrew := [
    [.Mem, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .He, .Vav],
    [.Tav, .He, .Vav, .MemFinal],
    [.Resh, .Mem, .Mem, .Tav, .He, .Vav],
    [.Alef, .Tav],
    [.Nun, .He, .Resh, .Tav, .Yod, .He],
    [.He, .Lamed, .KafFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Mem, .Tet, .Ayin, .He],
    [.Vav, .Alef, .Tav],
    [.Tav, .Ayin, .Lamed, .Tav, .Yod, .He],
    [.Shin, .Lamed, .Het, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 64 ∧ verseTotal .Hebrew v1_369 = 5246 := ⟨rfl, rfl⟩

/-- Ezekiel 31:5 (Pym 61, 4897). -/
def v1_370 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Gimel, .Bet, .He, .Alef],
    [.Qof, .Mem, .Tav, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Tav, .Resh, .Bet, .Yod, .Nun, .He],
    [.Samekh, .Resh, .Ayin, .Pe, .Tav, .Yod, .Vav],
    [.Vav, .Tav, .Alef, .Resh, .Kaf, .Nun, .He],
    [.Pe, .Alef, .Resh, .Tav, .Vav],
    [.Mem, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Shin, .Lamed, .Het, .Vav]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 61 ∧ verseTotal .Hebrew v1_370 = 4897 := ⟨rfl, rfl⟩

/-- Ezekiel 31:6 (Pym 63, 4591). -/
def v1_371 : VerseOf .Hebrew := [
    [.Bet, .Samekh, .Ayin, .Pe, .Tav, .Yod, .Vav],
    [.Qof, .Nun, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Het, .Tav],
    [.Pe, .Alef, .Resh, .Tav, .Yod, .Vav],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Bet, .Tsadi, .Lamed, .Vav],
    [.Yod, .Shin, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 63 ∧ verseTotal .Hebrew v1_371 = 4591 := ⟨rfl, rfl⟩

/-- Ezekiel 31:7 (Pym 38, 2069). -/
def v1_372 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .PeFinal],
    [.Bet, .Gimel, .Dalet, .Lamed, .Vav],
    [.Bet, .Alef, .Resh, .KafFinal],
    [.Dalet, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Shin, .Resh, .Shin, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 38 ∧ verseTotal .Hebrew v1_372 = 2069 := ⟨rfl, rfl⟩

/-- Ezekiel 31:8 (Pym 84, 3658). -/
def v1_373 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Mem, .He, .Vav],
    [.Bet, .Gimel, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Dalet, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Samekh, .Ayin, .Pe, .Tav, .Yod, .Vav],
    [.Vav, .Ayin, .Resh, .Mem, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Kaf, .Pe, .Alef, .Resh, .Tav, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Bet, .Gimel, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Dalet, .Mem, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Pe, .Yod, .Vav]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 84 ∧ verseTotal .Hebrew v1_373 = 3658 := ⟨rfl, rfl⟩

/-- Ezekiel 31:9 (Pym 46, 2730). -/
def v1_374 : VerseOf .Hebrew := [
    [.Yod, .Pe, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod, .Vav],
    [.Bet, .Resh, .Bet],
    [.Dalet, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Nun, .Alef, .He, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.Ayin, .Dalet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 46 ∧ verseTotal .Hebrew v1_374 = 2730 := ⟨rfl, rfl⟩

/-- Ezekiel 31:10 (Pym 63, 3778). -/
def v1_375 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Bet, .He, .Tav],
    [.Bet, .Qof, .Vav, .Mem, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Tsadi, .Mem, .Resh, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Bet, .Vav, .Tav, .Yod, .MemFinal],
    [.Vav, .Resh, .MemFinal],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Bet, .Gimel, .Bet, .He, .Vav]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 63 ∧ verseTotal .Hebrew v1_375 = 3778 := ⟨rfl, rfl⟩

/-- Ezekiel 31:11 (Pym 36, 2891). -/
def v1_376 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .He, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Lamed],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Kaf, .Resh, .Shin, .Ayin, .Vav],
    [.Gimel, .Resh, .Shin, .Tav, .He, .Vav]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 36 ∧ verseTotal .Hebrew v1_376 = 2891 := ⟨rfl, rfl⟩

/-- Ezekiel 31:12 (Pym 102, 6483). -/
def v1_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .He, .Vav],
    [.Zayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet, .Shin, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Gimel, .Alef, .Yod, .Vav, .Tav],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Dalet, .Lamed, .Yod, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Tav, .Shin, .Bet, .Resh, .Nun, .He],
    [.Pe, .Alef, .Resh, .Tav, .Yod, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Pe, .Yod, .Qof, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Mem, .Tsadi, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Tet, .Shin, .He, .Vav]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 102 ∧ verseTotal .Hebrew v1_377 = 6483 := ⟨rfl, rfl⟩

/-- Ezekiel 31:13 (Pym 43, 3180). -/
def v1_378 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .Pe, .Lamed, .Tav, .Vav],
    [.Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Pe, .Alef, .Resh, .Tav, .Yod, .Vav],
    [.He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 43 ∧ verseTotal .Hebrew v1_378 = 3180 := ⟨rfl, rfl⟩

/-- Ezekiel 31:14 (Pym 121, 8736). -/
def v1_379 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Bet, .He, .Vav],
    [.Bet, .Qof, .Vav, .Mem, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Gimel, .Bet, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tav, .Het, .Tav, .Yod, .Tav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 121 ∧ verseTotal .Hebrew v1_379 = 8736 := ⟨rfl, rfl⟩

/-- Ezekiel 31:15 (Pym 103, 5937). -/
def v1_380 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Resh, .Dalet, .Tav, .Vav],
    [.Shin, .Alef, .Vav, .Lamed, .He],
    [.He, .Alef, .Bet, .Lamed, .Tav, .Yod],
    [.Kaf, .Samekh, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Tav, .He, .Vav, .MemFinal],
    [.Vav, .Alef, .Mem, .Nun, .Ayin],
    [.Nun, .He, .Resh, .Vav, .Tav, .Yod, .He],
    [.Vav, .Yod, .Kaf, .Lamed, .Alef, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Qof, .Dalet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .Pe, .He]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 103 ∧ verseTotal .Hebrew v1_380 = 5937 := ⟨rfl, rfl⟩

/-- Ezekiel 31:16 (Pym 87, 6827). -/
def v1_381 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.Mem, .Pe, .Lamed, .Tav, .Vav],
    [.He, .Resh, .Ayin, .Shin, .Tav, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .He, .Vav, .Resh, .Dalet, .Yod],
    [.Alef, .Tav, .Vav],
    [.Shin, .Alef, .Vav, .Lamed, .He],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh],
    [.Vav, .Yod, .Nun, .Het, .Mem, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Het, .Tav, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.Ayin, .Dalet, .NunFinal],
    [.Mem, .Bet, .Het, .Resh],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 87 ∧ verseTotal .Hebrew v1_381 = 6827 := ⟨rfl, rfl⟩

/-- Ezekiel 31:17 (Pym 46, 2598). -/
def v1_382 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Shin, .Alef, .Vav, .Lamed, .He],
    [.Alef, .Lamed],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Tsadi, .Lamed, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 46 ∧ verseTotal .Hebrew v1_382 = 2598 := ⟨rfl, rfl⟩

/-- Ezekiel 31:18 (Pym 100, 6711). -/
def v1_383 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Mem, .Yod],
    [.Dalet, .Mem, .Yod, .Tav],
    [.Kaf, .Kaf, .He],
    [.Bet, .Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Bet, .Gimel, .Dalet, .Lamed],
    [.Bet, .Ayin, .Tsadi, .Yod],
    [.Ayin, .Dalet, .NunFinal],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.Ayin, .Dalet, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tav, .Het, .Tav, .Yod, .Tav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Tav, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.He, .Vav, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 100 ∧ verseTotal .Hebrew v1_383 = 6711 := ⟨rfl, rfl⟩

/-- Ezekiel 32:1 (Pym 50, 3838). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Het, .Dalet, .Shin],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 50 ∧ verseTotal .Hebrew v1_384 = 3838 := ⟨rfl, rfl⟩

/-- Ezekiel 32:2 (Pym 98, 7449). -/
def v1_385 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Alef],
    [.Qof, .Yod, .Nun, .He],
    [.Ayin, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Pe, .Yod, .Resh],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Dalet, .Mem, .Yod, .Tav],
    [.Vav, .Alef, .Tav, .He],
    [.Kaf, .Tav, .Nun, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Gimel, .Het],
    [.Bet, .Nun, .He, .Resh, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Tav, .Dalet, .Lamed, .Het],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Vav, .Tav, .Resh, .Pe, .Samekh],
    [.Nun, .He, .Resh, .Vav, .Tav, .MemFinal]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 98 ∧ verseTotal .Hebrew v1_385 = 7449 := ⟨rfl, rfl⟩

/-- Ezekiel 32:3 (Pym 52, 3740). -/
def v1_386 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Resh, .Shin, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Resh, .Shin, .Tav, .Yod],
    [.Bet, .Qof, .He, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Lamed, .Vav, .KafFinal],
    [.Bet, .Het, .Resh, .Mem, .Yod]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 52 ∧ verseTotal .Hebrew v1_386 = 3740 := ⟨rfl, rfl⟩

/-- Ezekiel 32:4 (Pym 65, 4891). -/
def v1_387 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tet, .Shin, .Tav, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Tet, .Yod, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.Het, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 65 ∧ verseTotal .Hebrew v1_387 = 4891 := ⟨rfl, rfl⟩

/-- Ezekiel 32:5 (Pym 35, 3727). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Tav, .Yod],
    [.He, .Gimel, .Alef, .Yod, .Vav, .Tav],
    [.Resh, .Mem, .Vav, .Tav, .KafFinal]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 35 ∧ verseTotal .Hebrew v1_388 = 3727 := ⟨rfl, rfl⟩

/-- Ezekiel 32:6 (Pym 40, 2581). -/
def v1_389 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Qof, .Yod, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Tav, .KafFinal],
    [.Mem, .Dalet, .Mem, .KafFinal],
    [.Alef, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Pe, .Qof, .Yod, .MemFinal],
    [.Yod, .Mem, .Lamed, .Alef, .Vav, .NunFinal],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 40 ∧ verseTotal .Hebrew v1_389 = 2581 := ⟨rfl, rfl⟩

/-- Ezekiel 32:7 (Pym 57, 4207). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Samekh, .Yod, .Tav, .Yod],
    [.Bet, .Kaf, .Bet, .Vav, .Tav, .KafFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Dalet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Kaf, .Bet, .Yod, .He, .MemFinal],
    [.Shin, .Mem, .Shin],
    [.Bet, .Ayin, .Nun, .NunFinal],
    [.Alef, .Kaf, .Samekh, .Nun, .Vav],
    [.Vav, .Yod, .Resh, .Het],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Yod, .Resh],
    [.Alef, .Vav, .Resh, .Vav]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 57 ∧ verseTotal .Hebrew v1_390 = 4207 := ⟨rfl, rfl⟩

/-- Ezekiel 32:8 (Pym 50, 3178). -/
def v1_391 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Alef, .Vav, .Resh, .Yod],
    [.Alef, .Vav, .Resh],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Qof, .Dalet, .Yod, .Resh, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 50 ∧ verseTotal .Hebrew v1_391 = 3178 := ⟨rfl, rfl⟩

/-- Ezekiel 32:9 (Pym 49, 3481). -/
def v1_392 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Ayin, .Samekh, .Tav, .Yod],
    [.Lamed, .Bet],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .He, .Bet, .Yod, .Alef, .Yod],
    [.Shin, .Bet, .Resh, .KafFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 49 ∧ verseTotal .Hebrew v1_392 = 3481 := ⟨rfl, rfl⟩

/-- Ezekiel 32:10 (Pym 83, 5481). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Mem, .Vav, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Ayin, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Ayin, .Vav, .Pe, .Pe, .Yod],
    [.Het, .Resh, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Het, .Resh, .Dalet, .Vav],
    [.Lamed, .Resh, .Gimel, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Nun, .Pe, .Shin, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Mem, .Pe, .Lamed, .Tav, .KafFinal]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 83 ∧ verseTotal .Hebrew v1_393 = 5481 := ⟨rfl, rfl⟩

/-- Ezekiel 32:11 (Pym 29, 1150). -/
def v1_394 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Resh, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .KafFinal]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 29 ∧ verseTotal .Hebrew v1_394 = 1150 := ⟨rfl, rfl⟩

/-- Ezekiel 32:12 (Pym 61, 3367). -/
def v1_395 : VerseOf .Hebrew := [
    [.Bet, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Pe, .Yod, .Lamed],
    [.He, .Mem, .Vav, .Nun, .KafFinal],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Shin, .Dalet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Mem, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 61 ∧ verseTotal .Hebrew v1_395 = 3367 := ⟨rfl, rfl⟩

/-- Ezekiel 32:13 (Pym 60, 4007). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .He, .Mem, .Tav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Dalet, .Lamed, .Het, .MemFinal],
    [.Resh, .Gimel, .Lamed],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Pe, .Resh, .Samekh, .Vav, .Tav],
    [.Bet, .He, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Lamed, .Het, .MemFinal]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 60 ∧ verseTotal .Hebrew v1_396 = 4007 := ⟨rfl, rfl⟩

/-- Ezekiel 32:14 (Pym 40, 2000). -/
def v1_397 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Alef, .Shin, .Qof, .Yod, .Ayin],
    [.Mem, .Yod, .Mem, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .He, .Resh, .Vav, .Tav, .MemFinal],
    [.Kaf, .Shin, .Mem, .NunFinal],
    [.Alef, .Vav, .Lamed, .Yod, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 40 ∧ verseTotal .Hebrew v1_397 = 2000 := ⟨rfl, rfl⟩

/-- Ezekiel 32:15 (Pym 62, 4519). -/
def v1_398 : VerseOf .Hebrew := [
    [.Bet, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Nun, .Shin, .Mem, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Lamed, .Alef, .He],
    [.Bet, .He, .Kaf, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Bet, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 62 ∧ verseTotal .Hebrew v1_398 = 4519 := ⟨rfl, rfl⟩

/-- Ezekiel 32:16 (Pym 71, 3896). -/
def v1_399 : VerseOf .Hebrew := [
    [.Qof, .Yod, .Nun, .He],
    [.He, .Yod, .Alef],
    [.Vav, .Qof, .Vav, .Nun, .Nun, .Vav, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Tav, .Qof, .Vav, .Nun, .Nun, .He],
    [.Alef, .Vav, .Tav, .He],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Tav, .Qof, .Vav, .Nun, .Nun, .He],
    [.Alef, .Vav, .Tav, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 71 ∧ verseTotal .Hebrew v1_399 = 3896 := ⟨rfl, rfl⟩
