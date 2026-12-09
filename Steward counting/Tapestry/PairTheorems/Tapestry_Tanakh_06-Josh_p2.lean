/-!
# The Tapestry — Tanakh 06-Josh, part 2 of 2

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


/-- Joshua 15:50 (Pym 15, 1056). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .Bet],
    [.Vav, .Alef, .Shin, .Tav, .Mem, .He],
    [.Vav, .Ayin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 15 ∧ verseTotal .Hebrew v1_0 = 1056 := ⟨rfl, rfl⟩

/-- Joshua 15:51 (Pym 30, 2170). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Shin, .NunFinal],
    [.Vav, .Het, .Lamed, .NunFinal],
    [.Vav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 30 ∧ verseTotal .Hebrew v1_1 = 2170 := ⟨rfl, rfl⟩

/-- Joshua 15:52 (Pym 13, 887). -/
def v1_2 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Bet],
    [.Vav, .Resh, .Vav, .Mem, .He],
    [.Vav, .Alef, .Shin, .Ayin, .NunFinal]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 13 ∧ verseTotal .Hebrew v1_2 = 887 := ⟨rfl, rfl⟩

/-- Joshua 15:53 (Pym 18, 1220). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Tav, .Pe, .Vav, .Het],
    [.Vav, .Alef, .Pe, .Qof, .He]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 18 ∧ verseTotal .Hebrew v1_3 = 1220 := ⟨rfl, rfl⟩

/-- Joshua 15:54 (Pym 41, 3174). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Tet, .He],
    [.Vav, .Qof, .Resh, .Yod, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.He, .Yod, .Alef],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Tsadi, .Yod, .Ayin, .Resh],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 41 ∧ verseTotal .Hebrew v1_4 = 3174 := ⟨rfl, rfl⟩

/-- Joshua 15:55 (Pym 17, 595). -/
def v1_5 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Zayin, .Yod, .PeFinal],
    [.Vav, .Yod, .Vav, .Tet, .He]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 17 ∧ verseTotal .Hebrew v1_5 = 595 := ⟨rfl, rfl⟩

/-- Joshua 15:56 (Pym 18, 631). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Dalet, .Ayin, .MemFinal],
    [.Vav, .Zayin, .Nun, .Vav, .Het]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 18 ∧ verseTotal .Hebrew v1_6 = 631 := ⟨rfl, rfl⟩

/-- Joshua 15:57 (Pym 27, 2005). -/
def v1_7 : VerseOf .Hebrew := [
    [.He, .Qof, .Yod, .NunFinal],
    [.Gimel, .Bet, .Ayin, .He],
    [.Vav, .Tav, .Mem, .Nun, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 27 ∧ verseTotal .Hebrew v1_7 = 2005 := ⟨rfl, rfl⟩

/-- Joshua 15:58 (Pym 16, 1009). -/
def v1_8 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Het, .Vav, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Tsadi, .Vav, .Resh],
    [.Vav, .Gimel, .Dalet, .Vav, .Resh]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 16 ∧ verseTotal .Hebrew v1_8 = 1009 := ⟨rfl, rfl⟩

/-- Joshua 15:59 (Pym 32, 3536). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Resh, .Tav],
    [.Vav, .Bet, .Yod, .Tav],
    [.Ayin, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Lamed, .Tav, .Qof, .NunFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 32 ∧ verseTotal .Hebrew v1_9 = 3536 := ⟨rfl, rfl⟩

/-- Joshua 15:60 (Pym 39, 3525). -/
def v1_10 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Yod, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.He, .Yod, .Alef],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Bet, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 39 ∧ verseTotal .Hebrew v1_10 = 3525 := ⟨rfl, rfl⟩

/-- Joshua 15:61 (Pym 22, 1157). -/
def v1_11 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Samekh, .Kaf, .Kaf, .He]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 22 ∧ verseTotal .Hebrew v1_11 = 1157 := ⟨rfl, rfl⟩

/-- Joshua 15:62 (Pym 34, 2224). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Bet, .Shin, .NunFinal],
    [.Vav, .Ayin, .Yod, .Resh],
    [.He, .Mem, .Lamed, .Het],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Gimel, .Dalet, .Yod],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 34 ∧ verseTotal .Hebrew v1_12 = 2224 := ⟨rfl, rfl⟩

/-- Joshua 15:63 (Pym 78, 3844). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .He, .Vav, .Resh, .Yod, .Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 78 ∧ verseTotal .Hebrew v1_13 = 3844 := ⟨rfl, rfl⟩

/-- Joshua 16:1 (Pym 62, 2991). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Lamed, .Mem, .Yod],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .He],
    [.Mem, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Bet, .He, .Resh],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 62 ∧ verseTotal .Hebrew v1_14 = 2991 := ⟨rfl, rfl⟩

/-- Joshua 16:2 (Pym 34, 1909). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Lamed, .Vav, .Zayin, .He],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Alef, .Resh, .Kaf, .Yod],
    [.Ayin, .Tet, .Resh, .Vav, .Tav]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 34 ∧ verseTotal .Hebrew v1_15 = 1909 := ⟨rfl, rfl⟩

/-- Joshua 16:3 (Pym 55, 3415). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Yod, .Mem, .He],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Yod, .Pe, .Lamed, .Tet, .Yod],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .NunFinal],
    [.Tav, .Het, .Tav, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Zayin, .Resh],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Tsadi, .Alef, .Tav, .Vav],
    [.Yod, .Mem, .He]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 55 ∧ verseTotal .Hebrew v1_16 = 3415 := ⟨rfl, rfl⟩

/-- Joshua 16:4 (Pym 23, 1060). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 23 ∧ verseTotal .Hebrew v1_17 = 1060 := ⟨rfl, rfl⟩

/-- Joshua 16:5 (Pym 63, 4029). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Ayin, .Tet, .Resh, .Vav, .Tav],
    [.Alef, .Dalet, .Resh],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 63 ∧ verseTotal .Hebrew v1_18 = 4029 := ⟨rfl, rfl⟩

/-- Joshua 16:6 (Pym 63, 4059). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.He, .Yod, .Mem, .He],
    [.He, .Mem, .Kaf, .Mem, .Tav, .Tav],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Nun, .Samekh, .Bet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Tav, .Alef, .Nun, .Tav],
    [.Shin, .Lamed, .He],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Alef, .Vav, .Tav, .Vav],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Yod, .Nun, .Vav, .Het, .He]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 63 ∧ verseTotal .Hebrew v1_19 = 4059 := ⟨rfl, rfl⟩

/-- Joshua 16:7 (Pym 40, 2526). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Yod, .Nun, .Vav, .Het, .He],
    [.Ayin, .Tet, .Resh, .Vav, .Tav],
    [.Vav, .Nun, .Ayin, .Resh, .Tav, .He],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Bet, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 40 ∧ verseTotal .Hebrew v1_20 = 2526 := ⟨rfl, rfl⟩

/-- Joshua 16:8 (Pym 61, 4173). -/
def v1_21 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Pe, .Vav, .Het],
    [.Yod, .Lamed, .KafFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Mem, .He],
    [.Nun, .Het, .Lamed],
    [.Qof, .Nun, .He],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.He, .Yod, .Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 61 ∧ verseTotal .Hebrew v1_21 = 4173 := ⟨rfl, rfl⟩

/-- Joshua 16:9 (Pym 51, 3358). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Bet, .Dalet, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Nun, .Het, .Lamed, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 51 ∧ verseTotal .Hebrew v1_22 = 3358 := ⟨rfl, rfl⟩

/-- Joshua 16:10 (Pym 64, 3252). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Gimel, .Zayin, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Bet, .Qof, .Resh, .Bet],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Mem, .Samekh],
    [.Ayin, .Bet, .Dalet]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 64 ∧ verseTotal .Hebrew v1_23 = 3252 := ⟨rfl, rfl⟩

/-- Joshua 17:1 (Pym 83, 3266). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Mem, .Kaf, .Yod, .Resh],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Bet, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .He, .Bet, .Shin, .NunFinal]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 83 ∧ verseTotal .Hebrew v1_24 = 3266 := ⟨rfl, rfl⟩

/-- Joshua 17:2 (Pym 110, 6632). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Het, .Lamed, .Qof],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh, .Yod, .Alef, .Lamed],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Het, .Pe, .Resh],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Yod, .Dalet, .Ayin],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 110 ∧ verseTotal .Hebrew v1_25 = 6632 := ⟨rfl, rfl⟩

/-- Joshua 17:3 (Pym 83, 4547). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Tsadi, .Lamed, .Pe, .Het, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Pe, .Resh],
    [.Bet, .NunFinal],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Bet, .NunFinal],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Mem, .Het, .Lamed, .He],
    [.Vav, .Nun, .Ayin, .He],
    [.Het, .Gimel, .Lamed, .He],
    [.Mem, .Lamed, .Kaf, .He],
    [.Vav, .Tav, .Resh, .Tsadi, .He]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 83 ∧ verseTotal .Hebrew v1_26 = 4547 := ⟨rfl, rfl⟩

/-- Joshua 17:4 (Pym 113, 6590). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Bet, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Nun, .Het, .Lamed, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Het, .Lamed, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Bet, .Yod, .He, .NunFinal]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 113 ∧ verseTotal .Hebrew v1_27 = 6590 := ⟨rfl, rfl⟩

/-- Joshua 17:5 (Pym 46, 3101). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Het, .Bet, .Lamed, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .He, .Bet, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 46 ∧ verseTotal .Hebrew v1_28 = 3101 := ⟨rfl, rfl⟩

/-- Joshua 17:6 (Pym 54, 3593). -/
def v1_29 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Nun, .Het, .Lamed, .Vav],
    [.Nun, .Het, .Lamed, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 54 ∧ verseTotal .Hebrew v1_29 = 3593 := ⟨rfl, rfl⟩

/-- Joshua 17:7 (Pym 62, 4244). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Nun, .Shin, .He],
    [.Mem, .Alef, .Shin, .Resh],
    [.He, .Mem, .Kaf, .Mem, .Tav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .He, .Lamed, .KafFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.He, .Yod, .Mem, .Yod, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.Tav, .Pe, .Vav, .Het]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 62 ∧ verseTotal .Hebrew v1_30 = 4244 := ⟨rfl, rfl⟩

/-- Joshua 17:8 (Pym 40, 3020). -/
def v1_31 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Nun, .Shin, .He],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Tav, .Pe, .Vav, .Het],
    [.Vav, .Tav, .Pe, .Vav, .Het],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 40 ∧ verseTotal .Hebrew v1_31 = 3020 := ⟨rfl, rfl⟩

/-- Joshua 17:9 (Pym 80, 4336). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Het, .Lamed],
    [.Qof, .Nun, .He],
    [.Nun, .Gimel, .Bet, .He],
    [.Lamed, .Nun, .Het, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Nun, .Shin, .He],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Nun, .Het, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Tav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.He, .Yod, .Mem, .He]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 80 ∧ verseTotal .Hebrew v1_32 = 4336 := ⟨rfl, rfl⟩

/-- Joshua 17:10 (Pym 61, 3343). -/
def v1_33 : VerseOf .Hebrew := [
    [.Nun, .Gimel, .Bet, .He],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Vav, .Nun, .He],
    [.Lamed, .Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Yod, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed, .Vav],
    [.Vav, .Bet, .Alef, .Shin, .Resh],
    [.Yod, .Pe, .Gimel, .Ayin, .Vav, .NunFinal],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Mem, .Mem, .Zayin, .Resh, .Het]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 61 ∧ verseTotal .Hebrew v1_33 = 3343 := ⟨rfl, rfl⟩

/-- Joshua 17:11 (Pym 118, 9990). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Mem, .Nun, .Shin, .He],
    [.Bet, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Bet, .Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .NunFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Yod, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Dalet, .Alef, .Resh],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.Dalet, .Resh],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Tav, .Ayin, .Nun, .KafFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Mem, .Gimel, .Dalet, .Vav],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Nun, .Pe, .Tav]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 118 ∧ verseTotal .Hebrew v1_34 = 9990 := ⟨rfl, rfl⟩

/-- Joshua 17:12 (Pym 54, 3574). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 54 ∧ verseTotal .Hebrew v1_35 = 3574 := ⟨rfl, rfl⟩

/-- Joshua 17:13 (Pym 47, 3068). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Lamed, .Mem, .Samekh],
    [.Vav, .He, .Vav, .Resh, .Shin],
    [.Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin, .Vav]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 47 ∧ verseTotal .Hebrew v1_36 = 3068 := ⟨rfl, rfl⟩

/-- Joshua 17:14 (Pym 78, 4289). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Yod],
    [.Nun, .Het, .Lamed, .He],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Vav, .Het, .Bet, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Dalet],
    [.Kaf, .He],
    [.Bet, .Resh, .Kaf, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 78 ∧ verseTotal .Hebrew v1_37 = 4289 := ⟨rfl, rfl⟩

/-- Joshua 17:15 (Pym 72, 4581). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .MemFinal],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Alef, .Tav, .He],
    [.Ayin, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.He, .Yod, .Ayin, .Resh, .He],
    [.Vav, .Bet, .Resh, .Alef, .Tav],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .TsadiFinal],
    [.Lamed, .KafFinal],
    [.He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 72 ∧ verseTotal .Hebrew v1_38 = 4581 := ⟨rfl, rfl⟩

/-- Joshua 17:16 (Pym 87, 5340). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Lamed, .Nun, .Vav],
    [.He, .He, .Resh],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Ayin, .Mem, .Qof],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Shin, .Alef, .NunFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 87 ∧ verseTotal .Hebrew v1_39 = 5340 := ⟨rfl, rfl⟩

/-- Joshua 17:17 (Pym 66, 3518). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Nun, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 66 ∧ verseTotal .Hebrew v1_40 = 3518 := ⟨rfl, rfl⟩

/-- Joshua 17:18 (Pym 70, 4471). -/
def v1_41 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Resh],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Tav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Resh, .Kaf, .Bet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof],
    [.He, .Vav, .Alef]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 70 ∧ verseTotal .Hebrew v1_41 = 4471 := ⟨rfl, rfl⟩

/-- Joshua 18:1 (Pym 56, 3812). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Kaf, .Bet, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 56 ∧ verseTotal .Hebrew v1_42 = 3812 := ⟨rfl, rfl⟩

/-- Joshua 18:2 (Pym 40, 3576). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tav, .Resh, .Vav],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Het, .Lamed, .Qof, .Vav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Bet, .Tet, .Yod, .MemFinal]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 40 ∧ verseTotal .Hebrew v1_43 = 3576 := ⟨rfl, rfl⟩

/-- Joshua 18:3 (Pym 72, 5931). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Tav, .Resh, .Pe, .Yod, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 72 ∧ verseTotal .Hebrew v1_44 = 5931 := ⟨rfl, rfl⟩

/-- Joshua 18:4 (Pym 67, 4367). -/
def v1_45 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tet],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Vav, .Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Kaf, .Tav, .Bet, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .Pe, .Yod],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 67 ∧ verseTotal .Hebrew v1_45 = 4367 := ⟨rfl, rfl⟩

/-- Joshua 18:5 (Pym 65, 3103). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Het, .Lamed, .Qof, .Vav],
    [.Alef, .Tav, .He],
    [.Lamed, .Shin, .Bet, .Ayin, .He],
    [.Het, .Lamed, .Qof, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .Vav],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Vav, .Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 65 ∧ verseTotal .Hebrew v1_46 = 3103 := ⟨rfl, rfl⟩

/-- Joshua 18:6 (Pym 65, 4440). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Kaf, .Tav, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Het, .Lamed, .Qof, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.He, .Nun, .He],
    [.Vav, .Yod, .Resh, .Yod, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Pe, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 65 ∧ verseTotal .Hebrew v1_47 = 4440 := ⟨rfl, rfl⟩

/-- Joshua 18:7 (Pym 97, 5898). -/
def v1_48 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Lamed, .Qof],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .He, .Nun, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Vav, .Gimel, .Dalet],
    [.Vav, .Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Lamed, .Qof, .Het, .Vav],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 97 ∧ verseTotal .Hebrew v1_48 = 5898 := ⟨rfl, rfl⟩

/-- Joshua 18:8 (Pym 105, 6416). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Tav, .Bet],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .He, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Tav, .Bet, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Pe, .He],
    [.Alef, .Shin, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Lamed, .He]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 105 ∧ verseTotal .Hebrew v1_49 = 6416 := ⟨rfl, rfl⟩

/-- Joshua 18:9 (Pym 70, 3820). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Kaf, .Tav, .Bet, .Vav, .He],
    [.Lamed, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Ayin, .He],
    [.Het, .Lamed, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Shin, .Lamed, .He]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 70 ∧ verseTotal .Hebrew v1_50 = 3820 := ⟨rfl, rfl⟩

/-- Joshua 18:10 (Pym 63, 4457). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Bet, .Shin, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Het, .Lamed, .Qof],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Mem, .Het, .Lamed, .Qof, .Tav, .MemFinal]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 63 ∧ verseTotal .Hebrew v1_51 = 4457 := ⟨rfl, rfl⟩

/-- Joshua 18:11 (Pym 61, 2388). -/
def v1_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Gimel, .Vav, .Resh, .Lamed, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 61 ∧ verseTotal .Hebrew v1_52 = 2388 := ⟨rfl, rfl⟩

/-- Joshua 18:12 (Pym 83, 4467). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Mem, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Lamed, .He],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed, .He],
    [.Bet, .He, .Resh],
    [.Yod, .Mem, .He],
    [.Vav, .He, .Yod, .He],
    [.Tav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.Mem, .Dalet, .Bet, .Resh, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 83 ∧ verseTotal .Hebrew v1_53 = 4467 := ⟨rfl, rfl⟩

/-- Joshua 18:13 (Pym 79, 5482). -/
def v1_54 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh],
    [.Mem, .Shin, .MemFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Lamed, .Vav, .Zayin, .He],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Lamed, .Vav, .Zayin, .He],
    [.Nun, .Gimel, .Bet, .He],
    [.He, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Tet, .Resh, .Vav, .Tav],
    [.Alef, .Dalet, .Resh],
    [.Ayin, .Lamed],
    [.He, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Tav, .Het, .Tav, .Vav, .NunFinal]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 79 ∧ verseTotal .Hebrew v1_54 = 5482 := ⟨rfl, rfl⟩

/-- Joshua 18:14 (Pym 97, 7312). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Resh],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Vav, .Nun, .Samekh, .Bet],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Yod, .MemFinal],
    [.Nun, .Gimel, .Bet, .He],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Nun, .Gimel, .Bet, .He],
    [.Vav, .He, .Yod, .He],
    [.Tav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Qof, .Resh, .Yod, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.He, .Yod, .Alef],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Zayin, .Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Yod, .MemFinal]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 97 ∧ verseTotal .Hebrew v1_55 = 7312 := ⟨rfl, rfl⟩

/-- Joshua 18:15 (Pym 50, 2932). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet, .He],
    [.Mem, .Qof, .Tsadi, .He],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Mem, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Mem, .Yod],
    [.Nun, .Pe, .Tav, .Vav, .Het]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 50 ∧ verseTotal .Hebrew v1_56 = 2932 := ⟨rfl, rfl⟩

/-- Joshua 18:16 (Pym 83, 4473). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Qof, .Tsadi, .He],
    [.He, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Gimel, .Yod],
    [.Bet, .NunFinal],
    [.He, .Nun, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Gimel, .Yod],
    [.He, .Nun, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Nun, .Gimel, .Bet, .He],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Ayin, .Yod, .NunFinal],
    [.Resh, .Gimel, .Lamed]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 83 ∧ verseTotal .Hebrew v1_57 = 4473 := ⟨rfl, rfl⟩

/-- Joshua 18:17 (Pym 63, 3827). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Resh],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Ayin, .Yod, .NunFinal],
    [.Shin, .Mem, .Shin],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Gimel, .Lamed, .Yod, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Kaf, .Het],
    [.Mem, .Ayin, .Lamed, .He],
    [.Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Bet, .NunFinal],
    [.Bet, .He, .NunFinal],
    [.Bet, .NunFinal],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 63 ∧ verseTotal .Hebrew v1_58 = 3827 := ⟨rfl, rfl⟩

/-- Joshua 18:18 (Pym 32, 2300). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Mem, .Vav, .Lamed],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Ayin, .Resh, .Bet, .Tav, .He]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 32 ∧ verseTotal .Hebrew v1_59 = 2300 := ⟨rfl, rfl⟩

/-- Joshua 18:19 (Pym 82, 3973). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Bet, .Yod, .Tav],
    [.Het, .Gimel, .Lamed, .He],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .He, .Yod, .He],
    [.Tav, .Tsadi, .Alef, .Vav, .Tav, .Yod, .Vav],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.Qof, .Tsadi, .He],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Nun, .Gimel, .Bet, .He],
    [.Zayin, .He],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Gimel, .Bet]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 82 ∧ verseTotal .Hebrew v1_60 = 3973 := ⟨rfl, rfl⟩

/-- Joshua 18:20 (Pym 55, 3955). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Gimel, .Bet, .Lamed],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Gimel, .Bet, .Vav, .Lamed, .Tav, .Yod, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 55 ∧ verseTotal .Hebrew v1_61 = 3955 := ⟨rfl, rfl⟩

/-- Joshua 18:21 (Pym 52, 2773). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Bet, .Yod, .Tav],
    [.Het, .Gimel, .Lamed, .He],
    [.Vav, .Ayin, .Mem, .Qof],
    [.Qof, .Tsadi, .Yod, .TsadiFinal]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 52 ∧ verseTotal .Hebrew v1_62 = 2773 := ⟨rfl, rfl⟩

/-- Joshua 18:22 (Pym 21, 1535). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Tav],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Vav, .Tsadi, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Lamed]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 21 ∧ verseTotal .Hebrew v1_63 = 1535 := ⟨rfl, rfl⟩

/-- Joshua 18:23 (Pym 16, 794). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Resh, .He],
    [.Vav, .Ayin, .Pe, .Resh, .He]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 16 ∧ verseTotal .Hebrew v1_64 = 794 := ⟨rfl, rfl⟩

/-- Joshua 18:24 (Pym 38, 2797). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh],
    [.He, .Ayin, .Mem, .Nun, .Yod],
    [.Vav, .He, .Ayin, .Pe, .Nun, .Yod],
    [.Vav, .Gimel, .Bet, .Ayin],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 38 ∧ verseTotal .Hebrew v1_65 = 2797 := ⟨rfl, rfl⟩

/-- Joshua 18:25 (Pym 16, 1002). -/
def v1_66 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .He, .Resh, .Mem, .He],
    [.Vav, .Bet, .Alef, .Resh, .Vav, .Tav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 16 ∧ verseTotal .Hebrew v1_66 = 1002 := ⟨rfl, rfl⟩

/-- Joshua 18:26 (Pym 18, 698). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .He, .Kaf, .Pe, .Yod, .Resh, .He],
    [.Vav, .He, .Mem, .Tsadi, .He]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 18 ∧ verseTotal .Hebrew v1_67 = 698 := ⟨rfl, rfl⟩

/-- Joshua 18:27 (Pym 16, 1315). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Qof, .MemFinal],
    [.Vav, .Yod, .Resh, .Pe, .Alef, .Lamed],
    [.Vav, .Tav, .Resh, .Alef, .Lamed, .He]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 16 ∧ verseTotal .Hebrew v1_68 = 1315 := ⟨rfl, rfl⟩

/-- Joshua 18:28 (Pym 73, 5743). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Lamed, .Ayin],
    [.He, .Alef, .Lamed, .PeFinal],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.He, .Yod, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.Qof, .Resh, .Yod, .Tav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 73 ∧ verseTotal .Hebrew v1_69 = 5743 := ⟨rfl, rfl⟩

/-- Joshua 19:1 (Pym 64, 4295). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.He, .Shin, .Nun, .Yod],
    [.Lamed, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Nun, .Het, .Lamed, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 64 ∧ verseTotal .Hebrew v1_70 = 4295 := ⟨rfl, rfl⟩

/-- Joshua 19:2 (Pym 29, 1680). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Vav, .Mem, .Vav, .Lamed, .Dalet, .He]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 29 ∧ verseTotal .Hebrew v1_71 = 1680 := ⟨rfl, rfl⟩

/-- Joshua 19:3 (Pym 16, 959). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tsadi, .Resh],
    [.Shin, .Vav, .Ayin, .Lamed],
    [.Vav, .Bet, .Lamed, .He],
    [.Vav, .Ayin, .Tsadi, .MemFinal]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 16 ∧ verseTotal .Hebrew v1_72 = 959 := ⟨rfl, rfl⟩

/-- Joshua 19:4 (Pym 17, 1180). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Tav, .Vav, .Lamed, .Dalet],
    [.Vav, .Bet, .Tav, .Vav, .Lamed],
    [.Vav, .Het, .Resh, .Mem, .He]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 17 ∧ verseTotal .Hebrew v1_73 = 1180 := ⟨rfl, rfl⟩

/-- Joshua 19:5 (Pym 24, 1755). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Qof, .Lamed, .Gimel],
    [.Vav, .Bet, .Yod, .Tav],
    [.He, .Mem, .Resh, .Kaf, .Bet, .Vav, .Tav],
    [.Vav, .Het, .Tsadi, .Resh],
    [.Samekh, .Vav, .Samekh, .He]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 24 ∧ verseTotal .Hebrew v1_74 = 1755 := ⟨rfl, rfl⟩

/-- Joshua 19:6 (Pym 33, 3321). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Tav],
    [.Lamed, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Resh, .Vav, .Het, .NunFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 33 ∧ verseTotal .Hebrew v1_75 = 3321 := ⟨rfl, rfl⟩

/-- Joshua 19:7 (Pym 30, 2490). -/
def v1_76 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .NunFinal],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Ayin, .Tav, .Resh],
    [.Vav, .Ayin, .Shin, .NunFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 30 ∧ verseTotal .Hebrew v1_76 = 2490 := ⟨rfl, rfl⟩

/-- Joshua 19:8 (Pym 68, 5607). -/
def v1_77 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Het, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Bet, .Ayin, .Lamed, .Tav],
    [.Bet, .Alef, .Resh],
    [.Resh, .Alef, .Mem, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 68 ∧ verseTotal .Hebrew v1_77 = 5607 := ⟨rfl, rfl⟩

/-- Joshua 19:9 (Pym 68, 3349). -/
def v1_78 : VerseOf .Hebrew := [
    [.Mem, .Het, .Bet, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Het, .Lamed, .Tav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Het, .Lamed, .Qof],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Resh, .Bet],
    [.Mem, .He, .MemFinal],
    [.Vav, .Yod, .Nun, .Het, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 68 ∧ verseTotal .Hebrew v1_78 = 3349 := ⟨rfl, rfl⟩

/-- Joshua 19:10 (Pym 50, 3288). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Resh, .Yod, .Dalet]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 50 ∧ verseTotal .Hebrew v1_79 = 3288 := ⟨rfl, rfl⟩

/-- Joshua 19:11 (Pym 51, 2789). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .He],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Yod, .Mem, .He],
    [.Vav, .Mem, .Resh, .Ayin, .Lamed, .He],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Bet, .Dalet, .Bet, .Shin, .Tav],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Alef, .Lamed],
    [.He, .Nun, .Het, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Yod, .Qof, .Nun, .Ayin, .MemFinal]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 51 ∧ verseTotal .Hebrew v1_80 = 2789 := ⟨rfl, rfl⟩

/-- Joshua 19:12 (Pym 52, 4194). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet],
    [.Mem, .Shin, .Resh, .Yod, .Dalet],
    [.Qof, .Dalet, .Mem, .He],
    [.Mem, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Kaf, .Samekh, .Lamed, .Tav],
    [.Tav, .Bet, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Tav],
    [.Vav, .Ayin, .Lamed, .He],
    [.Yod, .Pe, .Yod, .Ayin]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 52 ∧ verseTotal .Hebrew v1_81 = 4194 := ⟨rfl, rfl⟩

/-- Joshua 19:13 (Pym 46, 3667). -/
def v1_82 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .MemFinal],
    [.Ayin, .Bet, .Resh],
    [.Qof, .Dalet, .Mem, .He],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Gimel, .Tav, .He],
    [.Het, .Pe, .Resh],
    [.Ayin, .Tav, .He],
    [.Qof, .Tsadi, .Yod, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.He, .Mem, .Tav, .Alef, .Resh],
    [.He, .Nun, .Ayin, .He]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 46 ∧ verseTotal .Hebrew v1_82 = 3667 := ⟨rfl, rfl⟩

/-- Joshua 19:14 (Pym 39, 2821). -/
def v1_83 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Bet],
    [.Alef, .Tav, .Vav],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Het, .Nun, .Tav, .NunFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.Gimel, .Yod],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Lamed]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 39 ∧ verseTotal .Hebrew v1_83 = 2821 := ⟨rfl, rfl⟩

/-- Joshua 19:15 (Pym 47, 3804). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Tet, .Tav],
    [.Vav, .Nun, .He, .Lamed, .Lamed],
    [.Vav, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Dalet, .Alef, .Lamed, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 47 ∧ verseTotal .Hebrew v1_84 = 3804 := ⟨rfl, rfl⟩

/-- Joshua 19:16 (Pym 39, 2692). -/
def v1_85 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 39 ∧ verseTotal .Hebrew v1_85 = 2692 := ⟨rfl, rfl⟩

/-- Joshua 19:17 (Pym 37, 3328). -/
def v1_86 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 37 ∧ verseTotal .Hebrew v1_86 = 3328 := ⟨rfl, rfl⟩

/-- Joshua 19:18 (Pym 28, 1364). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .He],
    [.Vav, .He, .Kaf, .Samekh, .Vav, .Lamed, .Tav],
    [.Vav, .Shin, .Vav, .Nun, .MemFinal]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 28 ∧ verseTotal .Hebrew v1_87 = 1364 := ⟨rfl, rfl⟩

/-- Joshua 19:19 (Pym 17, 1376). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Het, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Yod, .Alef, .NunFinal],
    [.Vav, .Alef, .Nun, .Het, .Resh, .Tav]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 17 ∧ verseTotal .Hebrew v1_88 = 1376 := ⟨rfl, rfl⟩

/-- Joshua 19:20 (Pym 16, 1194). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav],
    [.Vav, .Qof, .Shin, .Yod, .Vav, .NunFinal],
    [.Vav, .Alef, .Bet, .TsadiFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 16 ∧ verseTotal .Hebrew v1_89 = 1194 := ⟨rfl, rfl⟩

/-- Joshua 19:21 (Pym 26, 1716). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Mem, .Tav],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Het, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Pe, .Tsadi, .TsadiFinal]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 26 ∧ verseTotal .Hebrew v1_90 = 1716 := ⟨rfl, rfl⟩

/-- Joshua 19:22 (Pym 64, 5466). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Gimel, .Ayin],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Tav, .Bet, .Vav, .Resh],
    [.Vav, .Shin, .Het, .Tsadi, .Vav, .Mem, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Tsadi, .Alef, .Vav, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 64 ∧ verseTotal .Hebrew v1_91 = 5466 := ⟨rfl, rfl⟩

/-- Joshua 19:23 (Pym 37, 3434). -/
def v1_92 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 37 ∧ verseTotal .Hebrew v1_92 = 3434 := ⟨rfl, rfl⟩

/-- Joshua 19:24 (Pym 33, 2275). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 33 ∧ verseTotal .Hebrew v1_93 = 2275 := ⟨rfl, rfl⟩

/-- Joshua 19:25 (Pym 26, 1178). -/
def v1_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.Het, .Lamed, .Qof, .Tav],
    [.Vav, .Het, .Lamed, .Yod],
    [.Vav, .Bet, .Tet, .NunFinal],
    [.Vav, .Alef, .Kaf, .Shin, .PeFinal]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 26 ∧ verseTotal .Hebrew v1_94 = 1178 := ⟨rfl, rfl⟩

/-- Joshua 19:26 (Pym 40, 2219). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Mem, .Ayin, .Dalet],
    [.Vav, .Mem, .Shin, .Alef, .Lamed],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Bet, .Kaf, .Resh, .Mem, .Lamed],
    [.He, .Yod, .Mem, .He],
    [.Vav, .Bet, .Shin, .Yod, .Het, .Vav, .Resh],
    [.Lamed, .Bet, .Nun, .Tav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 40 ∧ verseTotal .Hebrew v1_95 = 2219 := ⟨rfl, rfl⟩

/-- Joshua 19:27 (Pym 70, 4115). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet],
    [.Mem, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Bet, .Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Vav, .Bet, .Gimel, .Yod],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Lamed],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.He, .Ayin, .Mem, .Qof],
    [.Vav, .Nun, .Ayin, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Kaf, .Bet, .Vav, .Lamed],
    [.Mem, .Shin, .Mem, .Alef, .Lamed]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 70 ∧ verseTotal .Hebrew v1_96 = 4115 := ⟨rfl, rfl⟩

/-- Joshua 19:28 (Pym 28, 1256). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh, .NunFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Vav, .Het, .Mem, .Vav, .NunFinal],
    [.Vav, .Qof, .Nun, .He],
    [.Ayin, .Dalet],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Resh, .Bet, .He]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 28 ∧ verseTotal .Hebrew v1_97 = 1256 := ⟨rfl, rfl⟩

/-- Joshua 19:29 (Pym 60, 3142). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.He, .Resh, .Mem, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.Tsadi, .Resh],
    [.Vav, .Shin, .Bet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Het, .Samekh, .He],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Tav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.He, .Yod, .Mem, .He],
    [.Mem, .Het, .Bet, .Lamed],
    [.Alef, .Kaf, .Zayin, .Yod, .Bet, .He]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 60 ∧ verseTotal .Hebrew v1_98 = 3142 := ⟨rfl, rfl⟩

/-- Joshua 19:30 (Pym 33, 2589). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .He],
    [.Vav, .Alef, .Pe, .Qof],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 33 ∧ verseTotal .Hebrew v1_99 = 2589 := ⟨rfl, rfl⟩

/-- Joshua 19:31 (Pym 39, 3146). -/
def v1_100 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 39 ∧ verseTotal .Hebrew v1_100 = 3146 := ⟨rfl, rfl⟩

/-- Joshua 19:32 (Pym 37, 3182). -/
def v1_101 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.He, .Shin, .Shin, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 37 ∧ verseTotal .Hebrew v1_101 = 3182 := ⟨rfl, rfl⟩

/-- Joshua 19:33 (Pym 61, 2483). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.Mem, .Het, .Lamed, .PeFinal],
    [.Mem, .Alef, .Lamed, .Vav, .NunFinal],
    [.Bet, .Tsadi, .Ayin, .Nun, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Mem, .Yod],
    [.He, .Nun, .Qof, .Bet],
    [.Vav, .Yod, .Bet, .Nun, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Lamed, .Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Tav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 61 ∧ verseTotal .Hebrew v1_102 = 2483 := ⟨rfl, rfl⟩

/-- Joshua 19:34 (Pym 77, 4497). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Mem, .He],
    [.Alef, .Zayin, .Nun, .Vav, .Tav],
    [.Tav, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .MemFinal],
    [.Het, .Vav, .Qof, .Qof, .He],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Bet, .Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Vav, .Bet, .Alef, .Shin, .Resh],
    [.Pe, .Gimel, .Ayin],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 77 ∧ verseTotal .Hebrew v1_103 = 4497 := ⟨rfl, rfl⟩

/-- Joshua 19:35 (Pym 27, 2887). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Yod],
    [.Mem, .Bet, .Tsadi, .Resh],
    [.He, .Tsadi, .Dalet, .Yod, .MemFinal],
    [.Tsadi, .Resh],
    [.Vav, .Het, .Mem, .Tav],
    [.Resh, .Qof, .Tav],
    [.Vav, .Kaf, .Nun, .Resh, .Tav]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 27 ∧ verseTotal .Hebrew v1_104 = 2887 := ⟨rfl, rfl⟩

/-- Joshua 19:36 (Pym 15, 622). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Mem, .He],
    [.Vav, .He, .Resh, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Vav, .Resh]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 15 ∧ verseTotal .Hebrew v1_105 = 622 := ⟨rfl, rfl⟩

/-- Joshua 19:37 (Pym 18, 1141). -/
def v1_106 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Dalet, .Resh, .Ayin, .Yod],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Het, .Tsadi, .Vav, .Resh]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 18 ∧ verseTotal .Hebrew v1_106 = 1141 := ⟨rfl, rfl⟩

/-- Joshua 19:38 (Pym 48, 4665). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav, .NunFinal],
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed],
    [.Alef, .Lamed],
    [.Het, .Resh, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Ayin, .Nun, .Tav],
    [.Vav, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 48 ∧ verseTotal .Hebrew v1_107 = 4665 := ⟨rfl, rfl⟩

/-- Joshua 19:39 (Pym 37, 3174). -/
def v1_108 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 37 ∧ verseTotal .Hebrew v1_108 = 3174 := ⟨rfl, rfl⟩

/-- Joshua 19:40 (Pym 30, 1840). -/
def v1_109 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 30 ∧ verseTotal .Hebrew v1_109 = 1840 := ⟨rfl, rfl⟩

/-- Joshua 19:41 (Pym 31, 2635). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Shin, .Tav, .Alef, .Vav, .Lamed],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Shin, .Mem, .Shin]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 31 ∧ verseTotal .Hebrew v1_110 = 2635 := ⟨rfl, rfl⟩

/-- Joshua 19:42 (Pym 18, 1022). -/
def v1_111 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Lamed, .Bet, .Yod, .NunFinal],
    [.Vav, .Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Tav, .Lamed, .He]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 18 ∧ verseTotal .Hebrew v1_111 = 1022 := ⟨rfl, rfl⟩

/-- Joshua 19:43 (Pym 18, 1436). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.Vav, .Tav, .Mem, .Nun, .Tav, .He],
    [.Vav, .Ayin, .Qof, .Resh, .Vav, .NunFinal]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 18 ∧ verseTotal .Hebrew v1_112 = 1436 := ⟨rfl, rfl⟩

/-- Joshua 19:44 (Pym 17, 1517). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Tav, .Qof, .He],
    [.Vav, .Gimel, .Bet, .Tav, .Vav, .NunFinal],
    [.Vav, .Bet, .Ayin, .Lamed, .Tav]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 17 ∧ verseTotal .Hebrew v1_113 = 1517 := ⟨rfl, rfl⟩

/-- Joshua 19:45 (Pym 18, 1100). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Dalet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Resh, .Qof],
    [.Vav, .Gimel, .Tav],
    [.Resh, .Mem, .Vav, .NunFinal]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 18 ∧ verseTotal .Hebrew v1_114 = 1100 := ⟨rfl, rfl⟩

/-- Joshua 19:46 (Pym 28, 1122). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.He, .Yod, .Resh, .Qof, .Vav, .NunFinal],
    [.Vav, .He, .Resh, .Qof, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Yod, .Pe, .Vav]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 28 ∧ verseTotal .Hebrew v1_115 = 1122 := ⟨rfl, rfl⟩

/-- Joshua 19:47 (Pym 99, 4953). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Mem, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .MemFinal],
    [.Lamed, .Shin, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Lamed, .Shin, .MemFinal],
    [.Dalet, .NunFinal],
    [.Kaf, .Shin, .MemFinal],
    [.Dalet, .NunFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 99 ∧ verseTotal .Hebrew v1_116 = 4953 := ⟨rfl, rfl⟩

/-- Joshua 19:48 (Pym 38, 2699). -/
def v1_117 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 38 ∧ verseTotal .Hebrew v1_117 = 2699 := ⟨rfl, rfl⟩

/-- Joshua 19:49 (Pym 56, 3588). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .Nun, .Het, .Lamed],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Gimel, .Bet, .Vav, .Lamed, .Tav, .Yod, .He],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Het, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 56 ∧ verseTotal .Hebrew v1_118 = 3588 := ⟨rfl, rfl⟩

/-- Joshua 19:50 (Pym 60, 5457). -/
def v1_119 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Tav, .Mem, .Nun, .Tav],
    [.Samekh, .Resh, .Het],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .He]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 60 ∧ verseTotal .Hebrew v1_119 = 5457 := ⟨rfl, rfl⟩

/-- Joshua 19:51 (Pym 100, 6451). -/
def v1_120 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Nun, .Het, .Lamed, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Het, .Lamed, .Vav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Mem, .Tet, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Bet, .Shin, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Tav, .Het],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Kaf, .Lamed, .Vav],
    [.Mem, .Het, .Lamed, .Qof],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 100 ∧ verseTotal .Hebrew v1_120 = 6451 := ⟨rfl, rfl⟩

/-- Joshua 20:1 (Pym 20, 941). -/
def v1_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 20 ∧ verseTotal .Hebrew v1_121 = 941 := ⟨rfl, rfl⟩

/-- Joshua 20:2 (Pym 52, 4101). -/
def v1_122 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tav, .Nun, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Qof, .Lamed, .Tet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 52 ∧ verseTotal .Hebrew v1_122 = 4101 := ⟨rfl, rfl⟩

/-- Joshua 20:3 (Pym 48, 2570). -/
def v1_123 : VerseOf .Hebrew := [
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Shin, .Mem, .He],
    [.Resh, .Vav, .Tsadi, .Het],
    [.Mem, .Kaf, .He],
    [.Nun, .Pe, .Shin],
    [.Bet, .Shin, .Gimel, .Gimel, .He],
    [.Bet, .Bet, .Lamed, .Yod],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Qof, .Lamed, .Tet],
    [.Mem, .Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 48 ∧ verseTotal .Hebrew v1_123 = 2570 := ⟨rfl, rfl⟩

/-- Joshua 20:4 (Pym 96, 5941). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.Mem, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Ayin, .Yod, .Resh, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Mem, .MemFinal]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 96 ∧ verseTotal .Hebrew v1_124 = 5941 := ⟨rfl, rfl⟩

/-- Joshua 20:5 (Pym 75, 4568). -/
def v1_125 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Resh, .Dalet, .PeFinal],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Gimel, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Tsadi, .Het],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Bet, .Lamed, .Yod],
    [.Dalet, .Ayin, .Tav],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Nun, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Vav],
    [.Mem, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 75 ∧ verseTotal .Hebrew v1_125 = 4568 := ⟨rfl, rfl⟩

/-- Joshua 20:6 (Pym 101, 5582). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .He, .Yod, .Alef],
    [.Ayin, .Dalet],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Dalet],
    [.Mem, .Vav, .Tav],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Alef, .Zayin],
    [.Yod, .Shin, .Vav, .Bet],
    [.He, .Resh, .Vav, .Tsadi, .Het],
    [.Vav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Samekh],
    [.Mem, .Shin, .MemFinal]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 101 ∧ verseTotal .Hebrew v1_126 = 5582 := ⟨rfl, rfl⟩

/-- Joshua 20:7 (Pym 65, 5297). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Dalet, .Shin, .Vav],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Gimel, .Lamed, .Yod, .Lamed],
    [.Bet, .He, .Resh],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Alef, .Tav],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Yod, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.He, .Yod, .Alef],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Bet, .He, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 65 ∧ verseTotal .Hebrew v1_127 = 5297 := ⟨rfl, rfl⟩

/-- Joshua 20:8 (Pym 85, 6055). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Bet, .Tsadi, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Mem, .Yod, .Shin, .Resh],
    [.Mem, .Mem, .Tet, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Mem, .Tav],
    [.Bet, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Mem, .Mem, .Tet, .He],
    [.Gimel, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Lamed, .Vav, .NunFinal],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Mem, .Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 85 ∧ verseTotal .Hebrew v1_128 = 6055 := ⟨rfl, rfl⟩

/-- Joshua 20:9 (Pym 88, 4454). -/
def v1_129 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .Yod, .Vav],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Vav, .Ayin, .Dalet, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Shin, .Mem, .He],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .He],
    [.Nun, .Pe, .Shin],
    [.Bet, .Shin, .Gimel, .Gimel, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 88 ∧ verseTotal .Hebrew v1_129 = 4454 := ⟨rfl, rfl⟩

/-- Joshua 21:1 (Pym 67, 4391). -/
def v1_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 67 ∧ verseTotal .Hebrew v1_130 = 4391 := ⟨rfl, rfl⟩

/-- Joshua 21:2 (Pym 69, 5008). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Shin, .Lamed, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Vav, .Mem, .Gimel, .Resh, .Shin, .Yod, .He, .NunFinal],
    [.Lamed, .Bet, .He, .Mem, .Tav, .Nun, .Vav]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 69 ∧ verseTotal .Hebrew v1_131 = 5008 := ⟨rfl, rfl⟩

/-- Joshua 21:3 (Pym 53, 3688). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He, .NunFinal]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 53 ∧ verseTotal .Hebrew v1_132 = 3688 := ⟨rfl, rfl⟩

/-- Joshua 21:4 (Pym 89, 5086). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.He, .Shin, .Mem, .Ayin, .Nun, .Yod],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 89 ∧ verseTotal .Hebrew v1_133 = 5086 := ⟨rfl, rfl⟩

/-- Joshua 21:5 (Pym 60, 4455). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Mem, .Tet, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Dalet, .NunFinal],
    [.Vav, .Mem, .Het, .Tsadi, .Yod],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 60 ∧ verseTotal .Hebrew v1_134 = 4455 := ⟨rfl, rfl⟩

/-- Joshua 21:6 (Pym 75, 6409). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Mem, .Tet, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Mem, .Het, .Tsadi, .Yod],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 75 ∧ verseTotal .Hebrew v1_135 = 6409 := ⟨rfl, rfl⟩

/-- Joshua 21:7 (Pym 53, 3740). -/
def v1_136 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Mem, .Mem, .Tet, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Gimel, .Dalet],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 53 ∧ verseTotal .Hebrew v1_136 = 3740 := ⟨rfl, rfl⟩

/-- Joshua 21:8 (Pym 61, 4223). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 61 ∧ verseTotal .Hebrew v1_137 = 4223 := ⟨rfl, rfl⟩

/-- Joshua 21:9 (Pym 55, 3663). -/
def v1_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Mem, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav, .He, .NunFinal],
    [.Bet, .Shin, .MemFinal]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 55 ∧ verseTotal .Hebrew v1_138 = 3663 := ⟨rfl, rfl⟩

/-- Joshua 21:10 (Pym 50, 2856). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Qof, .He, .Tav, .Yod],
    [.Mem, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .He, .MemFinal],
    [.He, .Yod, .He],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Resh, .Yod, .Alef, .Shin, .Nun, .He]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 50 ∧ verseTotal .Hebrew v1_139 = 2856 := ⟨rfl, rfl⟩

/-- Joshua 21:11 (Pym 57, 4138). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Resh, .Yod, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Bet, .Yod],
    [.He, .Ayin, .Nun, .Vav, .Qof],
    [.He, .Yod, .Alef],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Bet, .He, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .He]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 57 ∧ verseTotal .Hebrew v1_140 = 4138 := ⟨rfl, rfl⟩

/-- Joshua 21:12 (Pym 38, 2930). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Dalet, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Het, .Tsadi, .Resh, .Yod, .He],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.Bet, .Alef, .Het, .Zayin, .Tav, .Vav]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 38 ∧ verseTotal .Hebrew v1_141 = 2930 := ⟨rfl, rfl⟩

/-- Joshua 21:13 (Pym 60, 5174). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet],
    [.He, .Resh, .Tsadi, .Het],
    [.Alef, .Tav],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Bet, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 60 ∧ verseTotal .Hebrew v1_142 = 5174 := ⟨rfl, rfl⟩

/-- Joshua 21:14 (Pym 30, 4145). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Tav, .Mem, .Ayin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 30 ∧ verseTotal .Hebrew v1_143 = 4145 := ⟨rfl, rfl⟩

/-- Joshua 21:15 (Pym 28, 3018). -/
def v1_144 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Lamed, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 28 ∧ verseTotal .Hebrew v1_144 = 3018 := ⟨rfl, rfl⟩

/-- Joshua 21:16 (Pym 67, 7584). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tet, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Shin, .Bet, .Tet, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 67 ∧ verseTotal .Hebrew v1_145 = 7584 := ⟨rfl, rfl⟩

/-- Joshua 21:17 (Pym 38, 3170). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Ayin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 38 ∧ verseTotal .Hebrew v1_146 = 3170 := ⟨rfl, rfl⟩

/-- Joshua 21:18 (Pym 39, 4433). -/
def v1_147 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Lamed, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 39 ∧ verseTotal .Hebrew v1_147 = 4433 := ⟨rfl, rfl⟩

/-- Joshua 21:19 (Pym 37, 2917). -/
def v1_148 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Gimel, .Resh, .Shin, .Yod, .He, .NunFinal]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 37 ∧ verseTotal .Hebrew v1_148 = 2917 := ⟨rfl, rfl⟩

/-- Joshua 21:20 (Pym 54, 3861). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Resh, .Yod],
    [.Gimel, .Vav, .Resh, .Lamed, .MemFinal],
    [.Mem, .Mem, .Tet, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 54 ∧ verseTotal .Hebrew v1_149 = 3861 := ⟨rfl, rfl⟩

/-- Joshua 21:21 (Pym 56, 5536). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet],
    [.He, .Resh, .Tsadi, .Het],
    [.Alef, .Tav],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 56 ∧ verseTotal .Hebrew v1_150 = 5536 := ⟨rfl, rfl⟩

/-- Joshua 21:22 (Pym 42, 4235). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Qof, .Bet, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 42 ∧ verseTotal .Hebrew v1_151 = 4235 := ⟨rfl, rfl⟩

/-- Joshua 21:23 (Pym 37, 3859). -/
def v1_152 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Dalet, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Tav, .Qof, .Alef],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Tav, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 37 ∧ verseTotal .Hebrew v1_152 = 3859 := ⟨rfl, rfl⟩

/-- Joshua 21:24 (Pym 39, 4101). -/
def v1_153 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Gimel, .Tav],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 39 ∧ verseTotal .Hebrew v1_153 = 4101 := ⟨rfl, rfl⟩

/-- Joshua 21:25 (Pym 53, 6070). -/
def v1_154 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Het, .Tsadi, .Yod, .Tav],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Tav],
    [.Tav, .Ayin, .Nun, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Tav],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 53 ∧ verseTotal .Hebrew v1_154 = 6070 := ⟨rfl, rfl⟩

/-- Joshua 21:26 (Pym 37, 3696). -/
def v1_155 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Mem, .Gimel, .Resh, .Shin, .Yod, .He, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 37 ∧ verseTotal .Hebrew v1_155 = 3696 := ⟨rfl, rfl⟩

/-- Joshua 21:27 (Pym 88, 8584). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Het, .Tsadi, .Yod],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet],
    [.He, .Resh, .Tsadi, .Het],
    [.Alef, .Tav],
    [.Gimel, .Lamed, .Vav, .NunFinal],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Ayin, .Shin, .Tav, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 88 ∧ verseTotal .Hebrew v1_156 = 8584 := ⟨rfl, rfl⟩

/-- Joshua 21:28 (Pym 39, 4714). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Qof, .Shin, .Yod, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 39 ∧ verseTotal .Hebrew v1_157 = 4714 := ⟨rfl, rfl⟩

/-- Joshua 21:29 (Pym 40, 4194). -/
def v1_158 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.Gimel, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 40 ∧ verseTotal .Hebrew v1_158 = 4194 := ⟨rfl, rfl⟩

/-- Joshua 21:30 (Pym 37, 3816). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Mem, .Shin, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 37 ∧ verseTotal .Hebrew v1_159 = 3816 := ⟨rfl, rfl⟩

/-- Joshua 21:31 (Pym 36, 4059). -/
def v1_160 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Het, .Lamed, .Qof, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Resh, .Het, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 36 ∧ verseTotal .Hebrew v1_160 = 4059 := ⟨rfl, rfl⟩

/-- Joshua 21:32 (Pym 80, 8745). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet],
    [.He, .Resh, .Tsadi, .Het],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Bet, .Gimel, .Lamed, .Yod, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Tav],
    [.Dalet, .Alef, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Tav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 80 ∧ verseTotal .Hebrew v1_161 = 8745 := ⟨rfl, rfl⟩

/-- Joshua 21:33 (Pym 36, 3895). -/
def v1_162 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Mem, .Gimel, .Resh, .Shin, .Yod, .He, .NunFinal]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 36 ∧ verseTotal .Hebrew v1_162 = 3895 := ⟨rfl, rfl⟩

/-- Joshua 21:34 (Pym 67, 6461). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Mem, .Tet, .He],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Qof, .Nun, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Qof, .Resh, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 67 ∧ verseTotal .Hebrew v1_163 = 6461 := ⟨rfl, rfl⟩

/-- Joshua 21:35 (Pym 36, 3519). -/
def v1_164 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Dalet, .Mem, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Nun, .He, .Lamed, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 36 ∧ verseTotal .Hebrew v1_164 = 3519 := ⟨rfl, rfl⟩

/-- Joshua 21:36 (Pym 38, 3479). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Tsadi, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Tsadi, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 38 ∧ verseTotal .Hebrew v1_165 = 3479 := ⟨rfl, rfl⟩

/-- Joshua 21:37 (Pym 39, 4461). -/
def v1_166 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Qof, .Dalet, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Pe, .Ayin, .Tav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 39 ∧ verseTotal .Hebrew v1_166 = 4461 := ⟨rfl, rfl⟩

/-- Joshua 21:38 (Pym 54, 4885). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Tet, .He],
    [.Gimel, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Lamed, .Tet],
    [.He, .Resh, .Tsadi, .Het],
    [.Alef, .Tav],
    [.Resh, .Mem, .Tav],
    [.Bet, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Het, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 54 ∧ verseTotal .Hebrew v1_167 = 4885 := ⟨rfl, rfl⟩

/-- Joshua 21:39 (Pym 39, 4008). -/
def v1_168 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 39 ∧ verseTotal .Hebrew v1_168 = 4008 := ⟨rfl, rfl⟩

/-- Joshua 21:40 (Pym 62, 5446). -/
def v1_169 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Vav, .Resh, .Lamed, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 62 ∧ verseTotal .Hebrew v1_169 = 5446 := ⟨rfl, rfl⟩

/-- Joshua 21:41 (Pym 49, 3526). -/
def v1_170 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Zayin, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Vav, .Mem, .Gimel, .Resh, .Shin, .Yod, .He, .NunFinal]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 49 ∧ verseTotal .Hebrew v1_170 = 3526 := ⟨rfl, rfl⟩

/-- Joshua 21:42 (Pym 49, 2975). -/
def v1_171 : VerseOf .Hebrew := [
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Yod, .Resh],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Mem, .Gimel, .Resh, .Shin, .Yod, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .He],
    [.Kaf, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 49 ∧ verseTotal .Hebrew v1_171 = 2975 := ⟨rfl, rfl⟩

/-- Joshua 21:43 (Pym 51, 4900). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 51 ∧ verseTotal .Hebrew v1_172 = 4900 := ⟨rfl, rfl⟩

/-- Joshua 21:44 (Pym 77, 3669). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Bet, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .MemFinal]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 77 ∧ verseTotal .Hebrew v1_173 = 3669 := ⟨rfl, rfl⟩

/-- Joshua 21:45 (Pym 44, 2495). -/
def v1_174 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Kaf, .Lamed],
    [.Bet, .Alef]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 44 ∧ verseTotal .Hebrew v1_174 = 2495 := ⟨rfl, rfl⟩

/-- Joshua 22:1 (Pym 35, 1655). -/
def v1_175 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Gimel, .Dalet, .Yod],
    [.Vav, .Lamed, .Het, .Tsadi, .Yod],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 35 ∧ verseTotal .Hebrew v1_175 = 1655 := ⟨rfl, rfl⟩

/-- Joshua 22:2 (Pym 68, 6253). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 68 ∧ verseTotal .Hebrew v1_176 = 6253 := ⟨rfl, rfl⟩

/-- Joshua 22:3 (Pym 60, 4581). -/
def v1_177 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Zayin, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 60 ∧ verseTotal .Hebrew v1_177 = 4581 := ⟨rfl, rfl⟩

/-- Joshua 22:4 (Pym 94, 5381). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Pe, .Nun, .Vav],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Zayin, .Tav, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 94 ∧ verseTotal .Hebrew v1_178 = 5381 := ⟨rfl, rfl⟩

/-- Joshua 22:5 (Pym 121, 8226). -/
def v1_179 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Shin, .Mem, .Resh, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Dalet, .Bet, .Qof, .He],
    [.Bet, .Vav],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 121 ∧ verseTotal .Hebrew v1_179 = 8226 := ⟨rfl, rfl⟩

/-- Joshua 22:6 (Pym 30, 1257). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 30 ∧ verseTotal .Hebrew v1_180 = 1257 := ⟨rfl, rfl⟩

/-- Joshua 22:7 (Pym 84, 5153). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Vav, .Lamed, .Het, .Tsadi, .Yod, .Vav],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Mem, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Mem, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .MemFinal]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 84 ∧ verseTotal .Hebrew v1_181 = 5153 := ⟨rfl, rfl⟩

/-- Joshua 22:8 (Pym 102, 4963). -/
def v1_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Nun, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Mem, .Qof, .Nun, .He],
    [.Resh, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Zayin, .He, .Bet],
    [.Vav, .Bet, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Bet, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Bet, .Shin, .Lamed, .Mem, .Vav, .Tav],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Het, .Lamed, .Qof, .Vav],
    [.Shin, .Lamed, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 102 ∧ verseTotal .Hebrew v1_182 = 4963 := ⟨rfl, rfl⟩

/-- Joshua 22:9 (Pym 110, 6869). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Shin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Alef, .Het, .Zayin, .Vav],
    [.Bet, .He],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 110 ∧ verseTotal .Hebrew v1_183 = 6869 := ⟨rfl, rfl⟩

/-- Joshua 22:10 (Pym 86, 4225). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Lamed, .Yod, .Lamed, .Vav, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Ayin, .Lamed],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Mem, .Resh, .Alef, .He]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 86 ∧ verseTotal .Hebrew v1_184 = 4225 := ⟨rfl, rfl⟩

/-- Joshua 22:11 (Pym 95, 5381). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Bet, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Lamed],
    [.Gimel, .Lamed, .Yod, .Lamed, .Vav, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 95 ∧ verseTotal .Hebrew v1_185 = 5381 := ⟨rfl, rfl⟩

/-- Joshua 22:12 (Pym 50, 3468). -/
def v1_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .He, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .He],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 50 ∧ verseTotal .Hebrew v1_186 = 3468 := ⟨rfl, rfl⟩

/-- Joshua 22:13 (Pym 73, 3755). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Tav],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 73 ∧ verseTotal .Hebrew v1_187 = 3755 := ⟨rfl, rfl⟩

/-- Joshua 22:14 (Pym 73, 5788). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Resh, .He],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Nun, .Shin, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Nun, .Shin, .Yod, .Alef],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Tet, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Yod, .Shin],
    [.Resh, .Alef, .Shin],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.He, .Mem, .He],
    [.Lamed, .Alef, .Lamed, .Pe, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 73 ∧ verseTotal .Hebrew v1_188 = 5788 := ⟨rfl, rfl⟩

/-- Joshua 22:15 (Pym 59, 2708). -/
def v1_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 59 ∧ verseTotal .Hebrew v1_189 = 2708 := ⟨rfl, rfl⟩

/-- Joshua 22:16 (Pym 88, 4473). -/
def v1_190 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .He],
    [.He, .Mem, .Ayin, .Lamed],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Tav, .MemFinal],
    [.Bet, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Shin, .Vav, .Bet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Bet, .Nun, .Vav, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Mem, .Resh, .Dalet, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 88 ∧ verseTotal .Hebrew v1_190 = 4473 := ⟨rfl, rfl⟩

/-- Joshua 22:17 (Pym 56, 2859). -/
def v1_191 : VerseOf .Hebrew := [
    [.He, .Mem, .Ayin, .Tet],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Tet, .He, .Resh, .Nun, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Nun, .Gimel, .PeFinal],
    [.Bet, .Ayin, .Dalet, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 56 ∧ verseTotal .Hebrew v1_191 = 2859 := ⟨rfl, rfl⟩

/-- Joshua 22:18 (Pym 62, 4337). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Shin, .Bet, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Mem, .Resh, .Dalet, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Het, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Qof, .Tsadi, .PeFinal]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 62 ∧ verseTotal .Hebrew v1_192 = 4337 := ⟨rfl, rfl⟩

/-- Joshua 22:19 (Pym 124, 7047). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Alef, .KafFinal],
    [.Alef, .MemFinal],
    [.Tet, .Mem, .Alef, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Zayin, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Zayin, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Kaf, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Alef, .Het, .Zayin, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .Nun, .Vav],
    [.Vav, .Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Resh, .Dalet, .Vav],
    [.Vav, .Alef, .Tav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Resh, .Dalet, .Vav],
    [.Bet, .Bet, .Nun, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 124 ∧ verseTotal .Hebrew v1_193 = 7047 := ⟨rfl, rfl⟩

/-- Joshua 22:20 (Pym 61, 3026). -/
def v1_194 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Ayin, .Kaf, .NunFinal],
    [.Bet, .NunFinal],
    [.Zayin, .Resh, .Het],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Het, .Resh, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .He],
    [.Qof, .Tsadi, .PeFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Alef],
    [.Gimel, .Vav, .Ayin],
    [.Bet, .Ayin, .Vav, .Nun, .Vav]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 61 ∧ verseTotal .Hebrew v1_194 = 3026 := ⟨rfl, rfl⟩

/-- Joshua 22:21 (Pym 52, 3165). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 52 ∧ verseTotal .Hebrew v1_195 = 3165 := ⟨rfl, rfl⟩

/-- Joshua 22:22 (Pym 74, 2480). -/
def v1_196 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .MemFinal],
    [.Bet, .Mem, .Resh, .Dalet],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Mem, .Ayin, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 74 ∧ verseTotal .Hebrew v1_196 = 2480 := ⟨rfl, rfl⟩

/-- Joshua 22:23 (Pym 79, 4044). -/
def v1_197 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Zayin, .Bet, .Het, .Yod],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Qof, .Shin]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 79 ∧ verseTotal .Hebrew v1_197 = 4044 := ⟨rfl, rfl⟩

/-- Joshua 22:24 (Pym 71, 3723). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Dalet, .Alef, .Gimel, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Het, .Resh],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 71 ∧ verseTotal .Hebrew v1_198 = 3723 := ⟨rfl, rfl⟩

/-- Joshua 22:25 (Pym 92, 4692). -/
def v1_199 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Het, .Lamed, .Qof],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Bet, .Yod, .Tav, .Vav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Nun, .Vav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 92 ∧ verseTotal .Hebrew v1_199 = 4692 := ⟨rfl, rfl⟩

/-- Joshua 22:26 (Pym 40, 2066). -/
def v1_200 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Nun, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Alef],
    [.Lamed, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Zayin, .Bet, .Het]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 40 ∧ verseTotal .Hebrew v1_200 = 2066 := ⟨rfl, rfl⟩

/-- Joshua 22:27 (Pym 116, 4824). -/
def v1_201 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Dalet],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Dalet, .Resh, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Zayin, .Bet, .Het, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Shin, .Lamed, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Mem, .Het, .Resh],
    [.Lamed, .Bet, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Het, .Lamed, .Qof],
    [.Bet, .Yod, .He, .Vav, .He]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 116 ∧ verseTotal .Hebrew v1_201 = 4824 := ⟨rfl, rfl⟩

/-- Joshua 22:28 (Pym 104, 5508). -/
def v1_202 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Mem, .Resh],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Dalet, .Resh, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Het, .Resh],
    [.Vav, .Alef, .Mem, .Resh, .Nun, .Vav],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Lamed, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Kaf, .Yod],
    [.Ayin, .Dalet],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 104 ∧ verseTotal .Hebrew v1_202 = 5508 := ⟨rfl, rfl⟩

/-- Joshua 22:29 (Pym 92, 3511). -/
def v1_203 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Lamed, .Mem, .Resh, .Dalet],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Shin, .Vav, .Bet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Lamed, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Zayin, .Bet, .Het],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .Kaf, .Nun, .Vav]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 92 ∧ verseTotal .Hebrew v1_203 = 3511 := ⟨rfl, rfl⟩

/-- Joshua 22:30 (Pym 93, 5720). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 93 ∧ verseTotal .Hebrew v1_204 = 5720 := ⟨rfl, rfl⟩

/-- Joshua 22:31 (Pym 116, 5557). -/
def v1_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Ayin, .Lamed, .Tav, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.He, .Mem, .Ayin, .Lamed],
    [.He, .Zayin, .He],
    [.Alef, .Zayin],
    [.He, .Tsadi, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 116 ∧ verseTotal .Hebrew v1_205 = 5557 := ⟨rfl, rfl⟩

/-- Joshua 22:32 (Pym 88, 5232). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 88 ∧ verseTotal .Hebrew v1_206 = 5232 := ⟨rfl, rfl⟩

/-- Joshua 22:33 (Pym 96, 5725). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Lamed, .Shin, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .He]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 96 ∧ verseTotal .Hebrew v1_207 = 5725 := ⟨rfl, rfl⟩

/-- Joshua 22:34 (Pym 51, 1597). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Yod],
    [.Ayin, .Dalet],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 51 ∧ verseTotal .Hebrew v1_208 = 1597 := ⟨rfl, rfl⟩

/-- Joshua 23:1 (Pym 64, 2744). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Alef],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 64 ∧ verseTotal .Hebrew v1_209 = 2744 := ⟨rfl, rfl⟩

/-- Joshua 23:2 (Pym 71, 4563). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Zayin, .Qof, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Resh, .Alef, .Shin, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Tet, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Zayin, .Qof, .Nun, .Tav, .Yod],
    [.Bet, .Alef, .Tav, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 71 ∧ verseTotal .Hebrew v1_210 = 4563 := ⟨rfl, rfl⟩

/-- Joshua 23:3 (Pym 70, 3379). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Nun, .Lamed, .Het, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 70 ∧ verseTotal .Hebrew v1_211 = 3379 := ⟨rfl, rfl⟩

/-- Joshua 23:4 (Pym 81, 4858). -/
def v1_212 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav],
    [.He, .Pe, .Lamed, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 81 ∧ verseTotal .Hebrew v1_212 = 4858 := ⟨rfl, rfl⟩

/-- Joshua 23:5 (Pym 73, 4404). -/
def v1_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Dalet, .Pe, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 73 ∧ verseTotal .Hebrew v1_213 = 4404 := ⟨rfl, rfl⟩

/-- Joshua 23:6 (Pym 61, 5932). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Het, .Zayin, .Qof, .Tav, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 61 ∧ verseTotal .Hebrew v1_214 = 5932 := ⟨rfl, rfl⟩

/-- Joshua 23:7 (Pym 80, 5420). -/
def v1_215 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Bet, .Vav, .Alef],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Bet, .Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Yod, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Yod, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 80 ∧ verseTotal .Hebrew v1_215 = 5420 := ⟨rfl, rfl⟩

/-- Joshua 23:8 (Pym 38, 2210). -/
def v1_216 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Tav, .Dalet, .Bet, .Qof, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 38 ∧ verseTotal .Hebrew v1_216 = 2210 := ⟨rfl, rfl⟩

/-- Joshua 23:9 (Pym 58, 2453). -/
def v1_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Resh, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Bet, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 58 ∧ verseTotal .Hebrew v1_217 = 2453 := ⟨rfl, rfl⟩

/-- Joshua 23:10 (Pym 49, 2043). -/
def v1_218 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Mem, .Kaf, .MemFinal],
    [.Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Nun, .Lamed, .Het, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 49 ∧ verseTotal .Hebrew v1_218 = 2043 := ⟨rfl, rfl⟩

/-- Joshua 23:11 (Pym 35, 2587). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 35 ∧ verseTotal .Hebrew v1_219 = 2587 := ⟨rfl, rfl⟩

/-- Joshua 23:12 (Pym 71, 5435). -/
def v1_220 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Shin, .Vav, .Bet],
    [.Tav, .Shin, .Vav, .Bet, .Vav],
    [.Vav, .Dalet, .Bet, .Qof, .Tav, .MemFinal],
    [.Bet, .Yod, .Tav, .Resh],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Tav, .Het, .Tav, .Nun, .Tav, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Vav, .Bet, .Alef, .Tav, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Bet, .Kaf, .MemFinal]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 71 ∧ verseTotal .Hebrew v1_220 = 5435 := ⟨rfl, rfl⟩

/-- Joshua 23:13 (Pym 135, 5970). -/
def v1_221 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Vav, .Ayin],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Het],
    [.Vav, .Lamed, .Mem, .Vav, .Qof, .Shin],
    [.Vav, .Lamed, .Shin, .Tet, .Tet],
    [.Bet, .Tsadi, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Tsadi, .Nun, .Nun, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Bet, .Dalet, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.He, .Tet, .Vav, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 135 ∧ verseTotal .Hebrew v1_221 = 5970 := ⟨rfl, rfl⟩

/-- Joshua 23:14 (Pym 122, 4637). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Vav, .Lamed, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Het, .Dalet],
    [.Mem, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.He, .Kaf, .Lamed],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 122 ∧ verseTotal .Hebrew v1_222 = 4637 := ⟨rfl, rfl⟩

/-- Joshua 23:15 (Pym 121, 5933). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Bet, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Resh, .Ayin],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Vav, .Tav, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.He, .Tet, .Vav, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 121 ∧ verseTotal .Hebrew v1_223 = 5933 := ⟨rfl, rfl⟩

/-- Joshua 23:16 (Pym 110, 7805). -/
def v1_224 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Bet, .Resh, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Het, .Resh, .He],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Alef, .Bet, .Dalet, .Tav, .MemFinal],
    [.Mem, .He, .Resh, .He],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 110 ∧ verseTotal .Hebrew v1_224 = 7805 := ⟨rfl, rfl⟩

/-- Joshua 24:1 (Pym 80, 5621). -/
def v1_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Kaf, .Mem, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Resh, .Alef, .Shin, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Tet, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 80 ∧ verseTotal .Hebrew v1_225 = 5621 := ⟨rfl, rfl⟩

/-- Joshua 24:2 (Pym 94, 4835). -/
def v1_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Yod, .Shin, .Bet, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Resh, .Het],
    [.Alef, .Bet, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Alef, .Bet, .Yod],
    [.Nun, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 94 ∧ verseTotal .Hebrew v1_226 = 4835 := ⟨rfl, rfl⟩

/-- Joshua 24:3 (Pym 67, 4814). -/
def v1_227 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Mem, .Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Alef, .Vav, .Lamed, .KafFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Alef, .Resh, .Bet],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 67 ∧ verseTotal .Hebrew v1_227 = 4814 := ⟨rfl, rfl⟩

/-- Joshua 24:4 (Pym 64, 6315). -/
def v1_228 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 64 ∧ verseTotal .Hebrew v1_228 = 6315 := ⟨rfl, rfl⟩

/-- Joshua 24:5 (Pym 56, 5434). -/
def v1_229 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Gimel, .PeFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Alef, .Het, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 56 ∧ verseTotal .Hebrew v1_229 = 5434 := ⟨rfl, rfl⟩

/-- Joshua 24:6 (Pym 68, 4331). -/
def v1_230 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Bet, .Alef, .Vav],
    [.He, .Yod, .Mem, .He],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 68 ∧ verseTotal .Hebrew v1_230 = 4331 := ⟨rfl, rfl⟩

/-- Joshua 24:7 (Pym 102, 6389). -/
def v1_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Mem, .Alef, .Pe, .Lamed],
    [.Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Samekh, .He, .Vav],
    [.Vav, .Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Bet, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 102 ∧ verseTotal .Hebrew v1_231 = 6389 := ⟨rfl, rfl⟩

/-- Joshua 24:8 (Pym 81, 5756). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Alef, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Tav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Vav, .Alef, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 81 ∧ verseTotal .Hebrew v1_232 = 5756 := ⟨rfl, rfl⟩

/-- Joshua 24:9 (Pym 60, 3316). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Bet, .Lamed, .Qof],
    [.Bet, .NunFinal],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Lamed, .Qof, .Lamed, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 60 ∧ verseTotal .Hebrew v1_233 = 3316 := ⟨rfl, rfl⟩

/-- Joshua 24:10 (Pym 42, 2647). -/
def v1_234 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Yod, .Tav, .Yod],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Lamed, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet, .Vav]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 42 ∧ verseTotal .Hebrew v1_234 = 2647 := ⟨rfl, rfl⟩

/-- Joshua 24:11 (Pym 97, 5381). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Bet, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Het, .Tav, .Yod],
    [.Vav, .He, .Gimel, .Resh, .Gimel, .Shin, .Yod],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 97 ∧ verseTotal .Hebrew v1_235 = 5381 := ⟨rfl, rfl⟩

/-- Joshua 24:12 (Pym 60, 4780). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Tav, .Gimel, .Resh, .Shin],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh, .Bet, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Qof, .Shin, .Tav, .KafFinal]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 60 ∧ verseTotal .Hebrew v1_236 = 4780 := ⟨rfl, rfl⟩

/-- Joshua 24:13 (Pym 73, 6407). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Ayin, .Tav],
    [.Bet, .He],
    [.Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Nun, .Yod, .Tav, .MemFinal],
    [.Vav, .Tav, .Shin, .Bet, .Vav],
    [.Bet, .He, .MemFinal],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Tet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 73 ∧ verseTotal .Hebrew v1_237 = 6407 := ⟨rfl, rfl⟩

/-- Joshua 24:14 (Pym 85, 5834). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Tav, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Mem, .Tav],
    [.Vav, .He, .Samekh, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 85 ∧ verseTotal .Hebrew v1_238 = 5834 := ⟨rfl, rfl⟩

/-- Joshua 24:15 (Pym 127, 8482). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Het, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Alef, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Bet, .Yod, .Tav, .Yod],
    [.Nun, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 127 ∧ verseTotal .Hebrew v1_239 = 8482 := ⟨rfl, rfl⟩

/-- Joshua 24:16 (Pym 44, 1674). -/
def v1_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 44 ∧ verseTotal .Hebrew v1_240 = 1674 := ⟨rfl, rfl⟩

/-- Joshua 24:17 (Pym 129, 8666). -/
def v1_241 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.He, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Tav, .Vav, .Tav],
    [.He, .Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Mem, .Resh, .Nun, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Nun, .Vav],
    [.Bet, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Bet, .Qof, .Resh, .Bet, .MemFinal]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 129 ∧ verseTotal .Hebrew v1_241 = 8666 := ⟨rfl, rfl⟩

/-- Joshua 24:18 (Pym 67, 3523). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Resh, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Yod, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 67 ∧ verseTotal .Hebrew v1_242 = 3523 := ⟨rfl, rfl⟩

/-- Joshua 24:19 (Pym 77, 4014). -/
def v1_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Qof, .Nun, .Vav, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Lamed, .Pe, .Shin, .Ayin, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Het, .Tet, .Alef, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 77 ∧ verseTotal .Hebrew v1_243 = 4014 := ⟨rfl, rfl⟩

/-- Joshua 24:20 (Pym 59, 3827). -/
def v1_244 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Vav, .Shin, .Bet],
    [.Vav, .He, .Resh, .Ayin],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Tet, .Yod, .Bet],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 59 ∧ verseTotal .Hebrew v1_244 = 3827 := ⟨rfl, rfl⟩

/-- Joshua 24:21 (Pym 29, 1408). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Ayin, .Bet, .Dalet]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 29 ∧ verseTotal .Hebrew v1_245 = 1408 := ⟨rfl, rfl⟩

/-- Joshua 24:22 (Pym 62, 3965). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Het, .Resh, .Tav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 62 ∧ verseTotal .Hebrew v1_246 = 3965 := ⟨rfl, rfl⟩

/-- Joshua 24:23 (Pym 54, 3514). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Samekh, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Nun, .Kaf, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Vav, .He, .Tet, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 54 ∧ verseTotal .Hebrew v1_247 = 3514 := ⟨rfl, rfl⟩

/-- Joshua 24:24 (Pym 42, 2065). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Nun, .Ayin, .Bet, .Dalet],
    [.Vav, .Bet, .Qof, .Vav, .Lamed, .Vav],
    [.Nun, .Shin, .Mem, .Ayin]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 42 ∧ verseTotal .Hebrew v1_248 = 2065 := ⟨rfl, rfl⟩

/-- Joshua 24:25 (Pym 42, 3151). -/
def v1_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Lamed, .Vav],
    [.Het, .Qof],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Bet, .Shin, .Kaf, .MemFinal]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 42 ∧ verseTotal .Hebrew v1_249 = 3151 := ⟨rfl, rfl⟩

/-- Joshua 24:26 (Pym 74, 5524). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Resh, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Bet, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Qof, .Yod, .Mem, .He],
    [.Shin, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Qof, .Dalet, .Shin],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 74 ∧ verseTotal .Hebrew v1_250 = 5524 := ⟨rfl, rfl⟩

/-- Joshua 24:27 (Pym 97, 5643). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .He],
    [.He, .Alef, .Bet, .NunFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Lamed, .Ayin, .Dalet, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Alef],
    [.Shin, .Mem, .Ayin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Mem, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Dalet, .He],
    [.Pe, .NunFinal],
    [.Tav, .Kaf, .Het, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 97 ∧ verseTotal .Hebrew v1_251 = 5643 := ⟨rfl, rfl⟩

/-- Joshua 24:28 (Pym 24, 2096). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 24 ∧ verseTotal .Hebrew v1_252 = 2096 := ⟨rfl, rfl⟩

/-- Joshua 24:29 (Pym 52, 2733). -/
def v1_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Mem, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 52 ∧ verseTotal .Hebrew v1_253 = 2733 := ⟨rfl, rfl⟩

/-- Joshua 24:30 (Pym 49, 4341). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Bet, .Tav, .Mem, .Nun, .Tav],
    [.Samekh, .Resh, .Het],
    [.Alef, .Shin, .Resh],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .He, .Resh],
    [.Gimel, .Ayin, .Shin]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 49 ∧ verseTotal .Hebrew v1_254 = 4341 := ⟨rfl, rfl⟩

/-- Joshua 24:31 (Pym 92, 6278). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Alef, .Resh, .Yod, .Kaf, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 92 ∧ verseTotal .Hebrew v1_255 = 6278 := ⟨rfl, rfl⟩

/-- Joshua 24:32 (Pym 103, 7176). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Qof, .Bet, .Resh, .Vav],
    [.Bet, .Shin, .Kaf, .MemFinal],
    [.Bet, .Het, .Lamed, .Qof, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Qof, .Nun, .He],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Bet, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .Mem, .Alef, .He],
    [.Qof, .Shin, .Yod, .Tet, .He],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Nun, .Het, .Lamed, .He]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 103 ∧ verseTotal .Hebrew v1_256 = 7176 := ⟨rfl, rfl⟩

/-- Joshua 24:33 (Pym 52, 4111). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Mem, .Tav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Gimel, .Bet, .Ayin, .Tav],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 52 ∧ verseTotal .Hebrew v1_257 = 4111 := ⟨rfl, rfl⟩
