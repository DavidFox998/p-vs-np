/-!
# The Tapestry — Tanakh 14-Ezek, part 4 of 4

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


/-- Ezekiel 46:10 (Pym 30, 1556). -/
def v3_0 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Shin, .Yod, .Alef],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Bet, .Bet, .Vav, .Alef, .MemFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v3_0_pair : verseCount .Hebrew v3_0 = 30 ∧ verseTotal .Hebrew v3_0 = 1556 := ⟨rfl, rfl⟩

/-- Ezekiel 46:11 (Pym 64, 3209). -/
def v3_1 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Het, .Gimel, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.He, .Mem, .Nun, .Het, .He],
    [.Alef, .Yod, .Pe, .He],
    [.Lamed, .Pe, .Resh],
    [.Vav, .Alef, .Yod, .Pe, .He],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Mem, .Tav, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.He, .Yod, .NunFinal],
    [.Lamed, .Alef, .Yod, .Pe, .He]
  ]
theorem v3_1_pair : verseCount .Hebrew v3_1 = 64 ∧ verseTotal .Hebrew v3_1 = 3209 := ⟨rfl, rfl⟩

/-- Ezekiel 46:12 (Pym 112, 9123). -/
def v3_2 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Nun, .Dalet, .Bet, .He],
    [.Ayin, .Vav, .Lamed, .He],
    [.Alef, .Vav],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Nun, .Dalet, .Bet, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Pe, .Tav, .Het],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.He, .Pe, .Nun, .He],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Samekh, .Gimel, .Resh],
    [.Alef, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Tsadi, .Alef, .Tav, .Vav]
  ]
theorem v3_2_pair : verseCount .Hebrew v3_2 = 112 ∧ verseTotal .Hebrew v3_2 = 9123 := ⟨rfl, rfl⟩

/-- Ezekiel 46:13 (Pym 46, 4444). -/
def v3_3 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Shin],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .Tav, .Vav],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v3_3_pair : verseCount .Hebrew v3_3 = 46 ∧ verseTotal .Hebrew v3_3 = 4444 := ⟨rfl, rfl⟩

/-- Ezekiel 46:14 (Pym 74, 6694). -/
def v3_4 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Shin, .Shin, .Yod, .Tav],
    [.He, .Alef, .Yod, .Pe, .He],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Shin, .Lamed, .Yod, .Shin, .Yod, .Tav],
    [.He, .He, .Yod, .NunFinal],
    [.Lamed, .Resh, .Samekh],
    [.Alef, .Tav],
    [.He, .Samekh, .Lamed, .Tav],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Het, .Qof, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v3_4_pair : verseCount .Hebrew v3_4 = 74 ∧ verseTotal .Hebrew v3_4 = 6694 := ⟨rfl, rfl⟩

/-- Ezekiel 46:15 (Pym 41, 3995). -/
def v3_5 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Mem, .NunFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Ayin, .Vav, .Lamed, .Tav],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v3_5_pair : verseCount .Hebrew v3_5 = 41 ∧ verseTotal .Hebrew v3_5 = 3995 := ⟨rfl, rfl⟩

/-- Ezekiel 46:16 (Pym 66, 3752). -/
def v3_6 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Mem, .Tav, .Nun, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Yod, .Vav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.He, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.He, .Yod, .Alef],
    [.Bet, .Nun, .Het, .Lamed, .He]
  ]
theorem v3_6_pair : verseCount .Hebrew v3_6 = 66 ∧ verseTotal .Hebrew v3_6 = 3752 := ⟨rfl, rfl⟩

/-- Ezekiel 46:17 (Pym 70, 5578). -/
def v3_7 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Tav, .Nun, .He],
    [.Mem, .Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.He, .Dalet, .Resh, .Vav, .Resh],
    [.Vav, .Shin, .Bet, .Tav],
    [.Lamed, .Nun, .Shin, .Yod, .Alef],
    [.Alef, .KafFinal],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Tav, .He, .Yod, .He]
  ]
theorem v3_7_pair : verseCount .Hebrew v3_7 = 70 ∧ verseTotal .Hebrew v3_7 = 5578 := ⟨rfl, rfl⟩

/-- Ezekiel 46:18 (Pym 72, 5021). -/
def v3_8 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Het],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Mem, .Nun, .Het, .Lamed, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .He, .Vav, .Nun, .Tav, .MemFinal],
    [.Mem, .Alef, .Het, .Zayin, .Tav, .MemFinal],
    [.Mem, .Alef, .Het, .Zayin, .Tav, .Vav],
    [.Yod, .Nun, .Het, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Tsadi, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Het, .Zayin, .Tav, .Vav]
  ]
theorem v3_8_pair : verseCount .Hebrew v3_8 = 72 ∧ verseTotal .Hebrew v3_8 = 5021 := ⟨rfl, rfl⟩

/-- Ezekiel 46:19 (Pym 73, 5269). -/
def v3_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Bet, .Mem, .Bet, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Pe, .Nun, .Vav, .Tav],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .He, .Nun, .He],
    [.Shin, .MemFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Bet, .Yod, .Resh, .Kaf, .Tav, .MemFinal],
    [.Yod, .Mem, .He]
  ]
theorem v3_9_pair : verseCount .Hebrew v3_9 = 73 ∧ verseTotal .Hebrew v3_9 = 5269 := ⟨rfl, rfl⟩

/-- Ezekiel 46:20 (Pym 91, 6546). -/
def v3_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Zayin, .He],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Shin, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Pe, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v3_10_pair : verseCount .Hebrew v3_10 = 91 ∧ verseTotal .Hebrew v3_10 = 6546 := ⟨rfl, rfl⟩

/-- Ezekiel 46:21 (Pym 73, 4238). -/
def v3_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Yod, .Resh, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Mem, .Qof, .Tsadi, .Vav, .Ayin, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Het, .Tsadi, .Resh],
    [.Bet, .Mem, .Qof, .Tsadi, .Ayin],
    [.He, .Het, .Tsadi, .Resh],
    [.Het, .Tsadi, .Resh],
    [.Bet, .Mem, .Qof, .Tsadi, .Ayin],
    [.He, .Het, .Tsadi, .Resh]
  ]
theorem v3_11_pair : verseCount .Hebrew v3_11 = 73 ∧ verseTotal .Hebrew v3_11 = 4238 := ⟨rfl, rfl⟩

/-- Ezekiel 46:22 (Pym 64, 6455). -/
def v3_12 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Mem, .Qof, .Tsadi, .Ayin, .Vav, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Qof, .Tet, .Resh, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Resh, .Het, .Bet],
    [.Mem, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .MemFinal],
    [.Mem, .He, .Qof, .Tsadi, .Ayin, .Vav, .Tav]
  ]
theorem v3_12_pair : verseCount .Hebrew v3_12 = 64 ∧ verseTotal .Hebrew v3_12 = 6455 := ⟨rfl, rfl⟩

/-- Ezekiel 46:23 (Pym 47, 3881). -/
def v3_13 : VerseOf .Hebrew := [
    [.Vav, .Tet, .Vav, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Bet, .He, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .Tav, .MemFinal],
    [.Vav, .Mem, .Bet, .Shin, .Lamed, .Vav, .Tav],
    [.Ayin, .Shin, .Vav, .Yod],
    [.Mem, .Tav, .Het, .Tav],
    [.He, .Tet, .Yod, .Resh, .Vav, .Tav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v3_13_pair : verseCount .Hebrew v3_13 = 47 ∧ verseTotal .Hebrew v3_13 = 3881 := ⟨rfl, rfl⟩

/-- Ezekiel 46:24 (Pym 48, 4262). -/
def v3_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Bet, .Shin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Shin, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het],
    [.He, .Ayin, .MemFinal]
  ]
theorem v3_14_pair : verseCount .Hebrew v3_14 = 48 ∧ verseTotal .Hebrew v3_14 = 4262 := ⟨rfl, rfl⟩

/-- Ezekiel 47:1 (Pym 94, 7223). -/
def v3_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Mem, .Pe, .Tav, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Kaf, .Yod],
    [.Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Mem, .Kaf, .Tav, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Lamed, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v3_15_pair : verseCount .Hebrew v3_15 = 94 ∧ verseTotal .Hebrew v3_15 = 7223 := ⟨rfl, rfl⟩

/-- Ezekiel 47:2 (Pym 75, 4354). -/
def v3_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Yod, .Samekh, .Bet, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Het, .Vav, .TsadiFinal],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Vav, .TsadiFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Pe, .Vav, .Nun, .He],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Pe, .Kaf, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Tav, .PeFinal],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav]
  ]
theorem v3_16_pair : verseCount .Hebrew v3_16 = 75 ∧ verseTotal .Hebrew v3_16 = 4354 := ⟨rfl, rfl⟩

/-- Ezekiel 47:3 (Pym 48, 1997). -/
def v3_17 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Qof, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Lamed, .PeFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Nun, .Yod],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Alef, .Pe, .Samekh, .Yod, .MemFinal]
  ]
theorem v3_17_pair : verseCount .Hebrew v3_17 = 48 ∧ verseTotal .Hebrew v3_17 = 1997 := ⟨rfl, rfl⟩

/-- Ezekiel 47:4 (Pym 47, 2082). -/
def v3_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Nun, .Yod],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Nun, .Yod],
    [.Mem, .Yod],
    [.Mem, .Tav, .Nun, .Yod, .MemFinal]
  ]
theorem v3_18_pair : verseCount .Hebrew v3_18 = 47 ∧ verseTotal .Hebrew v3_18 = 2082 := ⟨rfl, rfl⟩

/-- Ezekiel 47:5 (Pym 49, 2551). -/
def v3_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Lamed, .PeFinal],
    [.Nun, .Het, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Gimel, .Alef, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Shin, .Het, .Vav],
    [.Nun, .Het, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh]
  ]
theorem v3_19_pair : verseCount .Hebrew v3_19 = 49 ∧ verseTotal .Hebrew v3_19 = 2551 := ⟨rfl, rfl⟩

/-- Ezekiel 47:6 (Pym 38, 2394). -/
def v3_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Resh, .Alef, .Yod, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Vav, .Lamed, .Kaf, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Bet, .Nun, .Yod],
    [.Shin, .Pe, .Tav],
    [.He, .Nun, .Het, .Lamed]
  ]
theorem v3_20_pair : verseCount .Hebrew v3_20 = 38 ∧ verseTotal .Hebrew v3_20 = 2394 := ⟨rfl, rfl⟩

/-- Ezekiel 47:7 (Pym 33, 1857). -/
def v3_21 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Nun, .Het, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Resh, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He]
  ]
theorem v3_21_pair : verseCount .Hebrew v3_21 = 33 ∧ verseTotal .Hebrew v3_21 = 1857 := ⟨rfl, rfl⟩

/-- Ezekiel 47:8 (Pym 80, 2319). -/
def v3_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Yod, .Vav, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Gimel, .Lamed, .Yod, .Lamed, .He],
    [.He, .Qof, .Dalet, .Mem, .Vav, .Nun, .He],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Vav, .Bet, .Alef, .Vav],
    [.He, .Yod, .Mem, .He],
    [.Alef, .Lamed],
    [.He, .Yod, .Mem, .He],
    [.He, .Mem, .Vav, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Vav, .Nun, .Resh, .Pe, .Alef, .Vav],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v3_22_pair : verseCount .Hebrew v3_22 = 80 ∧ verseTotal .Hebrew v3_22 = 2319 := ⟨rfl, rfl⟩

/-- Ezekiel 47:9 (Pym 96, 4892). -/
def v3_23 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Het, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh, .TsadiFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Shin, .MemFinal],
    [.Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Yod, .Het, .Yod, .He],
    [.Vav, .He, .Yod, .He],
    [.He, .Dalet, .Gimel, .He],
    [.Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Vav],
    [.Shin, .Mem, .He],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Resh, .Pe, .Alef, .Vav],
    [.Vav, .Het, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Shin, .Mem, .He],
    [.He, .Nun, .Het, .Lamed]
  ]
theorem v3_23_pair : verseCount .Hebrew v3_23 = 96 ∧ verseTotal .Hebrew v3_23 = 4892 := ⟨rfl, rfl⟩

/-- Ezekiel 47:10 (Pym 82, 3391). -/
def v3_24 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Dalet, .Vav, .Gimel, .Yod, .MemFinal],
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Gimel, .Dalet, .Yod],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Yod, .NunFinal],
    [.Ayin, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Mem, .Shin, .Tet, .Vav, .Het],
    [.Lamed, .Het, .Resh, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Tav, .He, .Yod, .He],
    [.Dalet, .Gimel, .Tav, .MemFinal],
    [.Kaf, .Dalet, .Gimel, .Tav],
    [.He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v3_24_pair : verseCount .Hebrew v3_24 = 82 ∧ verseTotal .Hebrew v3_24 = 3391 := ⟨rfl, rfl⟩

/-- Ezekiel 47:11 (Pym 27, 1475). -/
def v3_25 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Alef, .Tav, .Vav],
    [.Vav, .Gimel, .Bet, .Alef, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Pe, .Alef, .Vav],
    [.Lamed, .Mem, .Lamed, .Het],
    [.Nun, .Tav, .Nun, .Vav]
  ]
theorem v3_25_pair : verseCount .Hebrew v3_25 = 27 ∧ verseTotal .Hebrew v3_25 = 1475 := ⟨rfl, rfl⟩

/-- Ezekiel 47:12 (Pym 109, 5338). -/
def v3_26 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Nun, .Het, .Lamed],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Vav],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Lamed],
    [.Ayin, .Lamed, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .MemFinal],
    [.Pe, .Resh, .Yod, .Vav],
    [.Lamed, .Het, .Dalet, .Shin, .Yod, .Vav],
    [.Yod, .Bet, .Kaf, .Resh],
    [.Kaf, .Yod],
    [.Mem, .Yod, .Mem, .Yod, .Vav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.He, .Mem, .He],
    [.Yod, .Vav, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Pe, .Resh, .Yod, .Vav],
    [.Lamed, .Mem, .Alef, .Kaf, .Lamed],
    [.Vav, .Ayin, .Lamed, .He, .Vav],
    [.Lamed, .Tav, .Resh, .Vav, .Pe, .He]
  ]
theorem v3_26_pair : verseCount .Hebrew v3_26 = 109 ∧ verseTotal .Hebrew v3_26 = 5338 := ⟨rfl, rfl⟩

/-- Ezekiel 47:13 (Pym 59, 4566). -/
def v3_27 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .He],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .Nun, .Het, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Het, .Bet, .Lamed, .Yod, .MemFinal]
  ]
theorem v3_27_pair : verseCount .Hebrew v3_27 = 59 ∧ verseTotal .Hebrew v3_27 = 4566 := ⟨rfl, rfl⟩

/-- Ezekiel 47:14 (Pym 63, 5392). -/
def v3_28 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .He],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Alef, .Het, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Tav, .Tav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Pe, .Lamed, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .He]
  ]
theorem v3_28_pair : verseCount .Hebrew v3_28 = 63 ∧ verseTotal .Hebrew v3_28 = 5392 := ⟨rfl, rfl⟩

/-- Ezekiel 47:15 (Pym 46, 2149). -/
def v3_29 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Mem, .NunFinal],
    [.He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Het, .Tav, .Lamed, .NunFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Tsadi, .Dalet, .Dalet, .He]
  ]
theorem v3_29_pair : verseCount .Hebrew v3_29 = 46 ∧ verseTotal .Hebrew v3_29 = 2149 := ⟨rfl, rfl⟩

/-- Ezekiel 47:16 (Pym 60, 4604). -/
def v3_30 : VerseOf .Hebrew := [
    [.Het, .Mem, .Tav],
    [.Bet, .Resh, .Vav, .Tav, .He],
    [.Samekh, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Het, .Mem, .Tav],
    [.Het, .Tsadi, .Resh],
    [.He, .Tav, .Yod, .Kaf, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Het, .Vav, .Resh, .NunFinal]
  ]
theorem v3_30_pair : verseCount .Hebrew v3_30 = 60 ∧ verseTotal .Hebrew v3_30 = 4604 := ⟨rfl, rfl⟩

/-- Ezekiel 47:17 (Pym 57, 3253). -/
def v3_31 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Yod, .MemFinal],
    [.Het, .Tsadi, .Resh],
    [.Ayin, .Yod, .Nun, .Vav, .NunFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Het, .Mem, .Tav],
    [.Vav, .Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v3_31_pair : verseCount .Hebrew v3_31 = 57 ∧ verseTotal .Hebrew v3_31 = 3253 := ⟨rfl, rfl⟩

/-- Ezekiel 47:18 (Pym 85, 4936). -/
def v3_32 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Het, .Vav, .Resh, .NunFinal],
    [.Vav, .Mem, .Bet, .Yod, .NunFinal],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Mem, .Bet, .Yod, .NunFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Mem, .Bet, .Yod, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.He, .Qof, .Dalet, .Mem, .Vav, .Nun, .Yod],
    [.Tav, .Mem, .Dalet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .Mem, .He]
  ]
theorem v3_32_pair : verseCount .Hebrew v3_32 = 85 ∧ verseTotal .Hebrew v3_32 = 4936 := ⟨rfl, rfl⟩

/-- Ezekiel 47:19 (Pym 58, 4593). -/
def v3_33 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Tav, .Yod, .Mem, .Nun, .He],
    [.Mem, .Tav, .Mem, .Resh],
    [.Ayin, .Dalet],
    [.Mem, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .Vav, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Nun, .Het, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Tav, .Yod, .Mem, .Nun, .He],
    [.Nun, .Gimel, .Bet, .He]
  ]
theorem v3_33_pair : verseCount .Hebrew v3_33 = 58 ∧ verseTotal .Hebrew v3_33 = 4593 := ⟨rfl, rfl⟩

/-- Ezekiel 47:20 (Pym 39, 2299). -/
def v3_34 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Alef, .Tav],
    [.Yod, .MemFinal],
    [.He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Dalet],
    [.Nun, .Kaf, .Het],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Pe, .Alef, .Tav],
    [.Yod, .MemFinal]
  ]
theorem v3_34_pair : verseCount .Hebrew v3_34 = 39 ∧ verseTotal .Hebrew v3_34 = 2299 := ⟨rfl, rfl⟩

/-- Ezekiel 47:21 (Pym 29, 2676). -/
def v3_35 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .Qof, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_35_pair : verseCount .Hebrew v3_35 = 29 ∧ verseTotal .Hebrew v3_35 = 2676 := ⟨rfl, rfl⟩

/-- Ezekiel 47:22 (Pym 103, 6251). -/
def v3_36 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Tav, .Pe, .Lamed, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .He, .Gimel, .Resh, .Yod, .MemFinal],
    [.He, .Gimel, .Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Lamed, .Dalet, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Zayin, .Resh, .Het],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_36_pair : verseCount .Hebrew v3_36 = 103 ∧ verseTotal .Hebrew v3_36 = 6251 := ⟨rfl, rfl⟩

/-- Ezekiel 47:23 (Pym 41, 3530). -/
def v3_37 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Shin, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Alef, .Tav, .Vav],
    [.Shin, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_37_pair : verseCount .Hebrew v3_37 = 41 ∧ verseTotal .Hebrew v3_37 = 3530 := ⟨rfl, rfl⟩

/-- Ezekiel 48:1 (Pym 89, 5371). -/
def v3_38 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Shin, .Bet, .Tet, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.Yod, .Dalet],
    [.Dalet, .Resh, .KafFinal],
    [.Het, .Tav, .Lamed, .NunFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Tav],
    [.Het, .Tsadi, .Resh],
    [.Ayin, .Yod, .Nun, .NunFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.Yod, .Dalet],
    [.Het, .Mem, .Tav],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.He, .Yod, .MemFinal],
    [.Dalet, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_38_pair : verseCount .Hebrew v3_38 = 89 ∧ verseTotal .Hebrew v3_38 = 5371 := ⟨rfl, rfl⟩

/-- Ezekiel 48:2 (Pym 31, 2000). -/
def v3_39 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Dalet, .NunFinal],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_39_pair : verseCount .Hebrew v3_39 = 31 ∧ verseTotal .Hebrew v3_39 = 2000 := ⟨rfl, rfl⟩

/-- Ezekiel 48:3 (Pym 36, 2527). -/
def v3_40 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Vav, .Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_40_pair : verseCount .Hebrew v3_40 = 36 ∧ verseTotal .Hebrew v3_40 = 2527 := ⟨rfl, rfl⟩

/-- Ezekiel 48:4 (Pym 35, 2405). -/
def v3_41 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_41_pair : verseCount .Hebrew v3_41 = 35 ∧ verseTotal .Hebrew v3_41 = 2405 := ⟨rfl, rfl⟩

/-- Ezekiel 48:5 (Pym 35, 2166). -/
def v3_42 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Nun, .Shin, .He],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_42_pair : verseCount .Hebrew v3_42 = 35 ∧ verseTotal .Hebrew v3_42 = 2166 := ⟨rfl, rfl⟩

/-- Ezekiel 48:6 (Pym 37, 2041). -/
def v3_43 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_43_pair : verseCount .Hebrew v3_43 = 37 ∧ verseTotal .Hebrew v3_43 = 2041 := ⟨rfl, rfl⟩

/-- Ezekiel 48:7 (Pym 36, 1734). -/
def v3_44 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_44_pair : verseCount .Hebrew v3_44 = 36 ∧ verseTotal .Hebrew v3_44 = 1734 := ⟨rfl, rfl⟩

/-- Ezekiel 48:8 (Pym 107, 7647). -/
def v3_45 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Het, .Bet],
    [.Vav, .Alef, .Resh, .KafFinal],
    [.Kaf, .Alef, .Het, .Dalet],
    [.He, .Het, .Lamed, .Qof, .Yod, .MemFinal],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Vav, .He, .Yod, .He],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Bet, .Tav, .Vav, .Kaf, .Vav]
  ]
theorem v3_45_pair : verseCount .Hebrew v3_45 = 107 ∧ verseTotal .Hebrew v3_45 = 7647 := ⟨rfl, rfl⟩

/-- Ezekiel 48:9 (Pym 48, 4527). -/
def v3_46 : VerseOf .Hebrew := [
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v3_46_pair : verseCount .Hebrew v3_46 = 48 ∧ verseTotal .Hebrew v3_46 = 4527 := ⟨rfl, rfl⟩

/-- Ezekiel 48:10 (Pym 114, 8638). -/
def v3_47 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Lamed, .He],
    [.Tav, .He, .Yod, .He],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Yod, .Mem, .He],
    [.Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Qof, .Dalet, .Yod, .Mem, .He],
    [.Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Nun, .Gimel, .Bet, .He],
    [.Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .He, .Yod, .He],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Vav, .Kaf, .Vav]
  ]
theorem v3_47_pair : verseCount .Hebrew v3_47 = 114 ∧ verseTotal .Hebrew v3_47 = 8638 := ⟨rfl, rfl⟩

/-- Ezekiel 48:11 (Pym 65, 6520). -/
def v3_48 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Resh, .Vav],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Vav],
    [.Bet, .Tav, .Ayin, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v3_48_pair : verseCount .Hebrew v3_48 = 65 ∧ verseTotal .Hebrew v3_48 = 6520 := ⟨rfl, rfl⟩

/-- Ezekiel 48:12 (Pym 43, 3565). -/
def v3_49 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Tav, .Resh, .Vav, .Mem, .Yod, .He],
    [.Mem, .Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v3_49_pair : verseCount .Hebrew v3_49 = 43 ∧ verseTotal .Hebrew v3_49 = 3565 := ⟨rfl, rfl⟩

/-- Ezekiel 48:13 (Pym 80, 6174). -/
def v3_50 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v3_50_pair : verseCount .Hebrew v3_50 = 80 ∧ verseTotal .Hebrew v3_50 = 6174 := ⟨rfl, rfl⟩

/-- Ezekiel 48:14 (Pym 45, 2758). -/
def v3_51 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Kaf, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Vav, .Resh],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v3_51_pair : verseCount .Hebrew v3_51 = 45 ∧ verseTotal .Hebrew v3_51 = 2758 := ⟨rfl, rfl⟩

/-- Ezekiel 48:15 (Pym 71, 5579). -/
def v3_52 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh],
    [.Bet, .Resh, .Het, .Bet],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Het, .Lamed],
    [.He, .Vav, .Alef],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Lamed, .Mem, .Vav, .Shin, .Bet],
    [.Vav, .Lamed, .Mem, .Gimel, .Resh, .Shin],
    [.Vav, .He, .Yod, .Tav, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v3_52_pair : verseCount .Hebrew v3_52 = 71 ∧ verseTotal .Hebrew v3_52 = 5579 := ⟨rfl, rfl⟩

/-- Ezekiel 48:16 (Pym 115, 9867). -/
def v3_53 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Dalet, .Vav, .Tav, .Yod, .He],
    [.Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Het, .Mem, .Shin],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v3_53_pair : verseCount .Hebrew v3_53 = 115 ∧ verseTotal .Hebrew v3_53 = 9867 := ⟨rfl, rfl⟩

/-- Ezekiel 48:17 (Pym 76, 4982). -/
def v3_54 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Mem, .Gimel, .Resh, .Shin],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Nun, .Gimel, .Bet, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Qof, .Dalet, .Yod, .Mem, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v3_54_pair : verseCount .Hebrew v3_54 = 76 ∧ verseTotal .Hebrew v3_54 = 4982 := ⟨rfl, rfl⟩

/-- Ezekiel 48:18 (Pym 91, 9137). -/
def v3_55 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Bet, .Alef, .Resh, .KafFinal],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Yod, .Mem, .He],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He],
    [.Lamed, .Lamed, .Het, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v3_55_pair : verseCount .Hebrew v3_55 = 91 ∧ verseTotal .Hebrew v3_55 = 9137 := ⟨rfl, rfl⟩

/-- Ezekiel 48:19 (Pym 28, 1427). -/
def v3_56 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Bet, .Dalet],
    [.He, .Ayin, .Yod, .Resh],
    [.Yod, .Ayin, .Bet, .Dalet, .Vav, .He, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_56_pair : verseCount .Hebrew v3_56 = 28 ∧ verseTotal .Hebrew v3_56 = 1427 := ⟨rfl, rfl⟩

/-- Ezekiel 48:20 (Pym 67, 6824). -/
def v3_57 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Zayin, .Tav],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v3_57_pair : verseCount .Hebrew v3_57 = 67 ∧ verseTotal .Hebrew v3_57 = 6824 := ⟨rfl, rfl⟩

/-- Ezekiel 48:21 (Pym 145, 11463). -/
def v3_58 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Vav, .Tav, .Resh],
    [.Lamed, .Nun, .Shin, .Yod, .Alef],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Lamed, .Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Lamed, .Alef, .Het, .Zayin, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Vav, .Yod, .Mem, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Mem, .He],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Het, .Lamed, .Qof, .Yod, .MemFinal],
    [.Lamed, .Nun, .Shin, .Yod, .Alef],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Mem, .Qof, .Dalet, .Shin],
    [.He, .Bet, .Yod, .Tav],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v3_58_pair : verseCount .Hebrew v3_58 = 145 ∧ verseTotal .Hebrew v3_58 = 11463 := ⟨rfl, rfl⟩

/-- Ezekiel 48:22 (Pym 71, 3465). -/
def v3_59 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Het, .Zayin, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Het, .Zayin, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Nun, .Shin, .Yod, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Yod, .NunFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Nun, .Shin, .Yod, .Alef],
    [.Yod, .He, .Yod, .He]
  ]
theorem v3_59_pair : verseCount .Hebrew v3_59 = 71 ∧ verseTotal .Hebrew v3_59 = 3465 := ⟨rfl, rfl⟩

/-- Ezekiel 48:23 (Pym 35, 2437). -/
def v3_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.He, .Shin, .Bet, .Tet, .Yod, .MemFinal],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_60_pair : verseCount .Hebrew v3_60 = 35 ∧ verseTotal .Hebrew v3_60 = 2437 := ⟨rfl, rfl⟩

/-- Ezekiel 48:24 (Pym 37, 2068). -/
def v3_61 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_61_pair : verseCount .Hebrew v3_61 = 37 ∧ verseTotal .Hebrew v3_61 = 2068 := ⟨rfl, rfl⟩

/-- Ezekiel 48:25 (Pym 37, 2746). -/
def v3_62 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_62_pair : verseCount .Hebrew v3_62 = 37 ∧ verseTotal .Hebrew v3_62 = 2746 := ⟨rfl, rfl⟩

/-- Ezekiel 48:26 (Pym 37, 2375). -/
def v3_63 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_63_pair : verseCount .Hebrew v3_63 = 37 ∧ verseTotal .Hebrew v3_63 = 2375 := ⟨rfl, rfl⟩

/-- Ezekiel 48:27 (Pym 33, 1542). -/
def v3_64 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Ayin, .Dalet],
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Gimel, .Dalet],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_64_pair : verseCount .Hebrew v3_64 = 33 ∧ verseTotal .Hebrew v3_64 = 1542 := ⟨rfl, rfl⟩

/-- Ezekiel 48:28 (Pym 58, 3375). -/
def v3_65 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Gimel, .Dalet],
    [.Alef, .Lamed],
    [.Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Tav, .Yod, .Mem, .Nun, .He],
    [.Vav, .He, .Yod, .He],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Tav, .Mem, .Resh],
    [.Mem, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Nun, .Het, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v3_65_pair : verseCount .Hebrew v3_65 = 58 ∧ verseTotal .Hebrew v3_65 = 3375 := ⟨rfl, rfl⟩

/-- Ezekiel 48:29 (Pym 52, 3604). -/
def v3_66 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Pe, .Yod, .Lamed, .Vav],
    [.Mem, .Nun, .Het, .Lamed, .He],
    [.Lamed, .Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_66_pair : verseCount .Hebrew v3_66 = 52 ∧ verseTotal .Hebrew v3_66 = 3604 := ⟨rfl, rfl⟩

/-- Ezekiel 48:30 (Pym 42, 3655). -/
def v3_67 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tav, .Vav, .Tsadi, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Mem, .Dalet, .He]
  ]
theorem v3_67_pair : verseCount .Hebrew v3_67 = 42 ∧ verseTotal .Hebrew v3_67 = 3655 := ⟨rfl, rfl⟩

/-- Ezekiel 48:31 (Pym 70, 6155). -/
def v3_68 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Resh, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Vav, .Tav],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .Shin, .He],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Shin, .Ayin, .Resh],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Lamed, .Vav, .Yod],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_68_pair : verseCount .Hebrew v3_68 = 70 ∧ verseTotal .Hebrew v3_68 = 6155 := ⟨rfl, rfl⟩

/-- Ezekiel 48:32 (Pym 69, 5690). -/
def v3_69 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Shin, .Ayin, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Dalet, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_69_pair : verseCount .Hebrew v3_69 = 69 ∧ verseTotal .Hebrew v3_69 = 5690 := ⟨rfl, rfl⟩

/-- Ezekiel 48:33 (Pym 72, 6632). -/
def v3_70 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet, .He],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Mem, .Dalet, .He],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Shin, .Ayin, .Resh],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_70_pair : verseCount .Hebrew v3_70 = 72 ∧ verseTotal .Hebrew v3_70 = 6632 := ⟨rfl, rfl⟩

/-- Ezekiel 48:34 (Pym 62, 6258). -/
def v3_71 : VerseOf .Hebrew := [
    [.Pe, .Alef, .Tav],
    [.Yod, .Mem, .He],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Shin, .Ayin, .Resh],
    [.Gimel, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Het, .Dalet]
  ]
theorem v3_71_pair : verseCount .Hebrew v3_71 = 62 ∧ verseTotal .Hebrew v3_71 = 6258 := ⟨rfl, rfl⟩

/-- Ezekiel 48:35 (Pym 32, 2248). -/
def v3_72 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Yod, .Bet],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .He]
  ]
theorem v3_72_pair : verseCount .Hebrew v3_72 = 32 ∧ verseTotal .Hebrew v3_72 = 2248 := ⟨rfl, rfl⟩
