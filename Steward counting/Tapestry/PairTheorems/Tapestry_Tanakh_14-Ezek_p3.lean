/-!
# The Tapestry — Tanakh 14-Ezek, part 3 of 4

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


/-- Ezekiel 32:17 (Pym 44, 3504). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 44 ∧ verseTotal .Hebrew v2_0 = 3504 := ⟨rfl, rfl⟩

/-- Ezekiel 32:18 (Pym 64, 4535). -/
def v2_1 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Nun, .He, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Resh, .Dalet, .He, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Dalet, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav, .Tav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 64 ∧ verseTotal .Hebrew v2_1 = 4535 := ⟨rfl, rfl⟩

/-- Ezekiel 32:19 (Pym 23, 1948). -/
def v2_2 : VerseOf .Hebrew := [
    [.Mem, .Mem, .Yod],
    [.Nun, .Ayin, .Mem, .Tav],
    [.Resh, .Dalet, .He],
    [.Vav, .He, .Shin, .Kaf, .Bet, .He],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 23 ∧ verseTotal .Hebrew v2_2 = 1948 := ⟨rfl, rfl⟩

/-- Ezekiel 32:20 (Pym 39, 2507). -/
def v2_3 : VerseOf .Hebrew := [
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Het, .Resh, .Bet],
    [.Nun, .Tav, .Nun, .He],
    [.Mem, .Shin, .Kaf, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .Yod, .He]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 39 ∧ verseTotal .Hebrew v2_3 = 2507 := ⟨rfl, rfl⟩

/-- Ezekiel 32:21 (Pym 52, 3248). -/
def v2_4 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .Resh, .Yod, .Vav],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Shin, .Kaf, .Bet, .Vav],
    [.He, .Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 52 ∧ verseTotal .Hebrew v2_4 = 3248 := ⟨rfl, rfl⟩

/-- Ezekiel 32:22 (Pym 45, 2892). -/
def v2_5 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Qof, .He, .Lamed, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Qof, .Bet, .Resh, .Tav, .Yod, .Vav],
    [.Kaf, .Lamed, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 45 ∧ verseTotal .Hebrew v2_5 = 2892 := ⟨rfl, rfl⟩

/-- Ezekiel 32:23 (Pym 77, 6748). -/
def v2_6 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Qof, .Bet, .Resh, .Tav, .Yod, .He],
    [.Bet, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Bet, .Vav, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .He, .Lamed, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Qof, .Bet, .Resh, .Tav, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Het, .Tav, .Yod, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 77 ∧ verseTotal .Hebrew v2_6 = 6748 := ⟨rfl, rfl⟩

/-- Ezekiel 32:24 (Pym 106, 9009). -/
def v2_7 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Qof, .Bet, .Resh, .Tav, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Het, .Tav, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Kaf, .Lamed, .Mem, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 106 ∧ verseTotal .Hebrew v2_7 = 9009 := ⟨rfl, rfl⟩

/-- Ezekiel 32:25 (Pym 105, 8025). -/
def v2_8 : VerseOf .Hebrew := [
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Mem, .Shin, .Kaf, .Bet],
    [.Lamed, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Qof, .Bet, .Resh, .Tav, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Het, .Tav, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Kaf, .Lamed, .Mem, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 105 ∧ verseTotal .Hebrew v2_8 = 8025 := ⟨rfl, rfl⟩

/-- Ezekiel 32:26 (Pym 66, 5036). -/
def v2_9 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Mem, .Shin, .KafFinal],
    [.Tav, .Bet, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Qof, .Bet, .Resh, .Vav, .Tav, .Yod, .He],
    [.Kaf, .Lamed, .MemFinal],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Mem, .Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Nun, .Vav],
    [.Het, .Tav, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 66 ∧ verseTotal .Hebrew v2_9 = 5036 := ⟨rfl, rfl⟩

/-- Ezekiel 32:27 (Pym 107, 9411). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Kaf, .Bet, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Het, .Resh, .Bet, .Vav, .Tav, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Vav, .Nun, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Tav, .Yod, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 107 ∧ verseTotal .Hebrew v2_10 = 9411 := ⟨rfl, rfl⟩

/-- Ezekiel 32:28 (Pym 31, 3509). -/
def v2_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Tav, .Shin, .Bet, .Resh],
    [.Vav, .Tav, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 31 ∧ verseTotal .Hebrew v2_11 = 3509 := ⟨rfl, rfl⟩

/-- Ezekiel 32:29 (Pym 69, 5260). -/
def v2_12 : VerseOf .Hebrew := [
    [.Shin, .Mem, .He],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.He, .Mem, .He],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Yod, .Shin, .Kaf, .Bet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 69 ∧ verseTotal .Hebrew v2_12 = 5260 := ⟨rfl, rfl⟩

/-- Ezekiel 32:30 (Pym 94, 7245). -/
def v2_13 : VerseOf .Hebrew := [
    [.Shin, .Mem, .He],
    [.Nun, .Samekh, .Yod, .Kaf, .Yod],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Dalet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Bet, .Het, .Tav, .Yod, .Tav, .MemFinal],
    [.Mem, .Gimel, .Bet, .Vav, .Resh, .Tav, .MemFinal],
    [.Bet, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Bet, .Vav],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Kaf, .Lamed, .Mem, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .Dalet, .Yod],
    [.Bet, .Vav, .Resh]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 94 ∧ verseTotal .Hebrew v2_13 = 7245 := ⟨rfl, rfl⟩

/-- Ezekiel 32:31 (Pym 54, 2313). -/
def v2_14 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 54 ∧ verseTotal .Hebrew v2_14 = 2313 := ⟨rfl, rfl⟩

/-- Ezekiel 32:32 (Pym 67, 4975). -/
def v2_15 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Het, .Tav, .Yod, .Tav, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Kaf, .Bet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 67 ∧ verseTotal .Hebrew v2_15 = 4975 := ⟨rfl, rfl⟩

/-- Ezekiel 33:1 (Pym 18, 575). -/
def v2_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 18 ∧ verseTotal .Hebrew v2_16 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 33:2 (Pym 80, 4283). -/
def v2_17 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He],
    [.Het, .Resh, .Bet],
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Mem, .Qof, .Tsadi, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Tsadi, .Pe, .He]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 80 ∧ verseTotal .Hebrew v2_17 = 4283 := ⟨rfl, rfl⟩

/-- Ezekiel 33:3 (Pym 39, 3145). -/
def v2_18 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Bet, .Alef, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Qof, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .He, .Zayin, .He, .Yod, .Resh],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 39 ∧ verseTotal .Hebrew v2_18 = 3145 := ⟨rfl, rfl⟩

/-- Ezekiel 33:4 (Pym 51, 3997). -/
def v2_19 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin],
    [.He, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Zayin, .He, .Resh],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Het, .Resh, .Bet],
    [.Vav, .Tav, .Qof, .Het, .He, .Vav],
    [.Dalet, .Mem, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 51 ∧ verseTotal .Hebrew v2_19 = 3997 := ⟨rfl, rfl⟩

/-- Ezekiel 33:5 (Pym 44, 2720). -/
def v2_20 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Shin, .Vav, .Pe, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Zayin, .He, .Resh],
    [.Dalet, .Mem, .Vav],
    [.Bet, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Zayin, .He, .Resh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Mem, .Lamed, .Tet]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 44 ∧ verseTotal .Hebrew v2_20 = 2720 := ⟨rfl, rfl⟩

/-- Ezekiel 33:6 (Pym 86, 5448). -/
def v2_21 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Pe, .He],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Bet, .Alef, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Zayin, .He, .Resh],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Het, .Resh, .Bet],
    [.Vav, .Tav, .Qof, .Het],
    [.Mem, .He, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.He, .Vav, .Alef],
    [.Bet, .Ayin, .Vav, .Nun, .Vav],
    [.Nun, .Lamed, .Qof, .Het],
    [.Vav, .Dalet, .Mem, .Vav],
    [.Mem, .Yod, .Dalet],
    [.He, .Tsadi, .Pe, .He],
    [.Alef, .Dalet, .Resh, .Shin]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 86 ∧ verseTotal .Hebrew v2_21 = 5448 := ⟨rfl, rfl⟩

/-- Ezekiel 33:7 (Pym 50, 4903). -/
def v2_22 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Tsadi, .Pe, .He],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Mem, .Pe, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Vav, .He, .Zayin, .He, .Resh, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 50 ∧ verseTotal .Hebrew v2_22 = 4903 := ⟨rfl, rfl⟩

/-- Ezekiel 33:8 (Pym 67, 6160). -/
def v2_23 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .He, .Zayin, .He, .Yod, .Resh],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Vav, .Alef],
    [.Resh, .Shin, .Ayin],
    [.Bet, .Ayin, .Vav, .Nun, .Vav],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Dalet, .Mem, .Vav],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Alef, .Bet, .Qof, .Shin]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 67 ∧ verseTotal .Hebrew v2_23 = 6160 := ⟨rfl, rfl⟩

/-- Ezekiel 33:9 (Pym 61, 4970). -/
def v2_24 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.He, .Zayin, .He, .Resh, .Tav],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Bet],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Vav, .Alef],
    [.Bet, .Ayin, .Vav, .Nun, .Vav],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.He, .Tsadi, .Lamed, .Tav]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 61 ∧ verseTotal .Hebrew v2_24 = 4970 := ⟨rfl, rfl⟩

/-- Ezekiel 33:10 (Pym 75, 4471). -/
def v2_25 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Pe, .Shin, .Ayin, .Yod, .Nun, .Vav],
    [.Vav, .Het, .Tet, .Alef, .Tav, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Mem, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Nun, .Het, .Yod, .He]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 75 ∧ verseTotal .Hebrew v2_25 = 4471 := ⟨rfl, rfl⟩

/-- Ezekiel 33:11 (Pym 95, 6254). -/
def v2_26 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Alef, .Het, .Pe, .TsadiFinal],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Resh, .Shin, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Shin, .Vav, .Bet],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Het, .Yod, .He],
    [.Shin, .Vav, .Bet, .Vav],
    [.Shin, .Vav, .Bet, .Vav],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Tav, .Mem, .Vav, .Tav, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 95 ∧ verseTotal .Hebrew v2_26 = 6254 := ⟨rfl, rfl⟩

/-- Ezekiel 33:12 (Pym 102, 7094). -/
def v2_27 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Tav],
    [.He, .Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Pe, .Shin, .Ayin, .Vav],
    [.Vav, .Resh, .Shin, .Ayin, .Tav],
    [.He, .Resh, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Shin, .Lamed],
    [.Bet, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Vav, .Bet, .Vav],
    [.Mem, .Resh, .Shin, .Ayin, .Vav],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Het, .Yod, .Vav, .Tav],
    [.Bet, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Het, .Tet, .Alef, .Tav, .Vav]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 102 ∧ verseTotal .Hebrew v2_27 = 7094 := ⟨rfl, rfl⟩

/-- Ezekiel 33:13 (Pym 71, 4590). -/
def v2_28 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Tsadi, .Dalet, .Yod, .Qof],
    [.Het, .Yod, .He],
    [.Yod, .Het, .Yod, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Tet, .Het],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Lamed],
    [.Kaf, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh, .Nun, .He],
    [.Vav, .Bet, .Ayin, .Vav, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Vav],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 71 ∧ verseTotal .Hebrew v2_28 = 4590 := ⟨rfl, rfl⟩

/-- Ezekiel 33:14 (Pym 39, 3938). -/
def v2_29 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Shin, .Bet],
    [.Mem, .Het, .Tet, .Alef, .Tav, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 39 ∧ verseTotal .Hebrew v2_29 = 3938 := ⟨rfl, rfl⟩

/-- Ezekiel 33:15 (Pym 56, 3899). -/
def v2_30 : VerseOf .Hebrew := [
    [.Het, .Bet, .Lamed],
    [.Yod, .Shin, .Yod, .Bet],
    [.Resh, .Shin, .Ayin],
    [.Gimel, .Zayin, .Lamed, .He],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Bet, .Het, .Qof, .Vav, .Tav],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed],
    [.Het, .Yod, .Vav],
    [.Yod, .Het, .Yod, .He],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 56 ∧ verseTotal .Hebrew v2_30 = 3899 := ⟨rfl, rfl⟩

/-- Ezekiel 33:16 (Pym 42, 2808). -/
def v2_31 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Resh, .Nun, .He],
    [.Lamed, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Ayin, .Shin, .He],
    [.Het, .Yod, .Vav],
    [.Yod, .Het, .Yod, .He]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 42 ∧ verseTotal .Hebrew v2_31 = 2808 := ⟨rfl, rfl⟩

/-- Ezekiel 33:17 (Pym 38, 2076). -/
def v2_32 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .NunFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .He, .Mem, .He],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .NunFinal]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 38 ∧ verseTotal .Hebrew v2_32 = 2076 := ⟨rfl, rfl⟩

/-- Ezekiel 33:18 (Pym 27, 2134). -/
def v2_33 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Vav, .Bet],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Mem, .Tsadi, .Dalet, .Qof, .Tav, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Lamed],
    [.Vav, .Mem, .Tav],
    [.Bet, .He, .MemFinal]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 27 ∧ verseTotal .Hebrew v2_33 = 2134 := ⟨rfl, rfl⟩

/-- Ezekiel 33:19 (Pym 39, 3117). -/
def v2_34 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Vav, .Bet],
    [.Resh, .Shin, .Ayin],
    [.Mem, .Resh, .Shin, .Ayin, .Tav, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Het, .Yod, .He]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 39 ∧ verseTotal .Hebrew v2_34 = 3117 := ⟨rfl, rfl⟩

/-- Ezekiel 33:20 (Pym 45, 3868). -/
def v2_35 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Kaf, .NunFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Alef, .Shin, .Pe, .Vav, .Tet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 45 ∧ verseTotal .Hebrew v2_35 = 3868 := ⟨rfl, rfl⟩

/-- Ezekiel 33:21 (Pym 65, 5267). -/
def v2_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .Ayin, .Shin, .Resh, .Yod],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Lamed, .Gimel, .Lamed, .Vav, .Tav, .Nun, .Vav],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.He, .Pe, .Lamed, .Yod, .Tet],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Kaf, .Tav, .He],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 65 ∧ verseTotal .Hebrew v2_36 = 5267 := ⟨rfl, rfl⟩

/-- Ezekiel 33:22 (Pym 70, 3759). -/
def v2_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Vav, .Alef],
    [.He, .Pe, .Lamed, .Yod, .Tet],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Pe, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Alef, .Lamed, .Mem, .Tav, .Yod],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 70 ∧ verseTotal .Hebrew v2_37 = 3759 := ⟨rfl, rfl⟩

/-- Ezekiel 33:23 (Pym 18, 575). -/
def v2_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 18 ∧ verseTotal .Hebrew v2_38 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 33:24 (Pym 88, 6074). -/
def v2_39 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Het, .Resh, .Bet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Dalet],
    [.He, .Yod, .He],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Nun, .Tav, .Nun, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Mem, .Vav, .Resh, .Shin, .He]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 88 ∧ verseTotal .Hebrew v2_39 = 6074 := ⟨rfl, rfl⟩

/-- Ezekiel 33:25 (Pym 71, 4537). -/
def v2_40 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Ayin, .Yod, .Nun, .Kaf, .MemFinal],
    [.Tav, .Shin, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Dalet, .MemFinal],
    [.Tav, .Shin, .Pe, .Kaf, .Vav],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Yod, .Resh, .Shin, .Vav]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 71 ∧ verseTotal .Hebrew v2_40 = 4537 := ⟨rfl, rfl⟩

/-- Ezekiel 33:26 (Pym 50, 5645). -/
def v2_41 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Dalet, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Het, .Resh, .Bet, .Kaf, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .NunFinal],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Tet, .Mem, .Alef, .Tav, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Yod, .Resh, .Shin, .Vav]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 50 ∧ verseTotal .Hebrew v2_41 = 5645 := ⟨rfl, rfl⟩

/-- Ezekiel 33:27 (Pym 102, 7217). -/
def v2_42 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Het, .Yod, .He],
    [.Nun, .Tav, .Tav, .Yod, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Mem, .Tsadi, .Dalet, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Ayin, .Resh, .Vav, .Tav],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .Mem, .Vav, .Tav, .Vav]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 102 ∧ verseTotal .Hebrew v2_42 = 7217 := ⟨rfl, rfl⟩

/-- Ezekiel 33:28 (Pym 53, 4766). -/
def v2_43 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Mem, .Shin, .Mem, .He],
    [.Vav, .Nun, .Shin, .Bet, .Tav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Ayin, .Zayin, .He],
    [.Vav, .Shin, .Mem, .Mem, .Vav],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Bet, .Resh]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 53 ∧ verseTotal .Hebrew v2_43 = 4766 := ⟨rfl, rfl⟩

/-- Ezekiel 33:29 (Pym 49, 4443). -/
def v2_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Mem, .Shin, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 49 ∧ verseTotal .Hebrew v2_44 = 4443 := ⟨rfl, rfl⟩

/-- Ezekiel 33:30 (Pym 96, 5802). -/
def v2_45 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Nun, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .KafFinal],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Qof, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Pe, .Tav, .Het, .Yod],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Het, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef, .Vav],
    [.Nun, .Alef],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Mem, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Yod, .Vav, .Tsadi, .Alef],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 96 ∧ verseTotal .Hebrew v2_45 = 5802 := ⟨rfl, rfl⟩

/-- Ezekiel 33:31 (Pym 86, 4144). -/
def v2_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Mem, .Bet, .Vav, .Alef],
    [.Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Gimel, .Bet, .Yod, .MemFinal],
    [.Bet, .Pe, .Yod, .He, .MemFinal],
    [.He, .Mem, .He],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Tsadi, .Ayin, .MemFinal],
    [.Lamed, .Bet, .MemFinal],
    [.He, .Lamed, .KafFinal]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 86 ∧ verseTotal .Hebrew v2_46 = 4144 := ⟨rfl, rfl⟩

/-- Ezekiel 33:32 (Pym 54, 3235). -/
def v2_47 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .KafFinal],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Shin, .Yod, .Resh],
    [.Ayin, .Gimel, .Bet, .Yod, .MemFinal],
    [.Yod, .Pe, .He],
    [.Qof, .Vav, .Lamed],
    [.Vav, .Mem, .Tet, .Bet],
    [.Nun, .Gimel, .NunFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 54 ∧ verseTotal .Hebrew v2_47 = 3235 := ⟨rfl, rfl⟩

/-- Ezekiel 33:33 (Pym 30, 761). -/
def v2_48 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Alef, .He],
    [.He, .Nun, .He],
    [.Bet, .Alef, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Yod, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 30 ∧ verseTotal .Hebrew v2_48 = 761 := ⟨rfl, rfl⟩

/-- Ezekiel 34:1 (Pym 18, 575). -/
def v2_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 18 ∧ verseTotal .Hebrew v2_49 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 34:2 (Pym 94, 5510). -/
def v2_50 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Resh, .Vav, .Ayin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Bet, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Ayin, .Yod, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Yod],
    [.Resh, .Ayin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Yod, .Resh, .Ayin, .Vav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 94 ∧ verseTotal .Hebrew v2_50 = 5510 := ⟨rfl, rfl⟩

/-- Ezekiel 34:3 (Pym 44, 3882). -/
def v2_51 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Bet],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Mem, .Resh],
    [.Tav, .Lamed, .Bet, .Shin, .Vav],
    [.He, .Bet, .Resh, .Yod, .Alef, .He],
    [.Tav, .Zayin, .Bet, .Het, .Vav],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Ayin, .Vav]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 44 ∧ verseTotal .Hebrew v2_51 = 3882 := ⟨rfl, rfl⟩

/-- Ezekiel 34:4 (Pym 93, 9343). -/
def v2_52 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Nun, .Het, .Lamed, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Het, .Zayin, .Qof, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Vav, .Lamed, .He],
    [.Lamed, .Alef],
    [.Resh, .Pe, .Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Nun, .Shin, .Bet, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Het, .Bet, .Shin, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Dalet, .Het, .Tav],
    [.Lamed, .Alef],
    [.He, .Shin, .Bet, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Bet, .Dalet, .Tav],
    [.Lamed, .Alef],
    [.Bet, .Qof, .Shin, .Tav, .MemFinal],
    [.Vav, .Bet, .Het, .Zayin, .Qof, .He],
    [.Resh, .Dalet, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Bet, .Pe, .Resh, .KafFinal]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 93 ∧ verseTotal .Hebrew v2_52 = 9343 := ⟨rfl, rfl⟩

/-- Ezekiel 34:5 (Pym 45, 3035). -/
def v2_53 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Vav, .Tsadi, .Yod, .Nun, .He],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Resh, .Ayin, .He],
    [.Vav, .Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .Alef, .Kaf, .Lamed, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Tav, .Pe, .Vav, .Tsadi, .Yod, .Nun, .He]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 45 ∧ verseTotal .Hebrew v2_53 = 3035 := ⟨rfl, rfl⟩

/-- Ezekiel 34:6 (Pym 64, 3318). -/
def v2_54 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Gimel, .Vav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Ayin, .He],
    [.Resh, .Mem, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Pe, .Tsadi, .Vav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Dalet, .Vav, .Resh, .Shin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Bet, .Qof, .Shin]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 64 ∧ verseTotal .Hebrew v2_54 = 3318 := ⟨rfl, rfl⟩

/-- Ezekiel 34:7 (Pym 20, 1469). -/
def v2_55 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 20 ∧ verseTotal .Hebrew v2_55 = 1469 := ⟨rfl, rfl⟩

/-- Ezekiel 34:8 (Pym 109, 6293). -/
def v2_56 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .NunFinal],
    [.He, .Yod, .Vav, .Tav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Lamed, .Bet, .Zayin],
    [.Vav, .Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Lamed, .Alef, .Kaf, .Lamed, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Resh, .Shin, .Vav],
    [.Resh, .Ayin, .Yod],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Vav, .Yod, .Resh, .Ayin, .Vav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Resh, .Ayin, .Vav]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 109 ∧ verseTotal .Hebrew v2_56 = 6293 := ⟨rfl, rfl⟩

/-- Ezekiel 34:9 (Pym 19, 1073). -/
def v2_57 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 19 ∧ verseTotal .Hebrew v2_57 = 1073 := ⟨rfl, rfl⟩

/-- Ezekiel 34:10 (Pym 105, 6729). -/
def v2_58 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Dalet, .Resh, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Mem, .Yod, .Dalet, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .MemFinal],
    [.Mem, .Resh, .Ayin, .Vav, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Ayin, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Mem, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 105 ∧ verseTotal .Hebrew v2_58 = 6729 := ⟨rfl, rfl⟩

/-- Ezekiel 34:11 (Pym 41, 2793). -/
def v2_59 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Dalet, .Resh, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Vav, .Bet, .Qof, .Resh, .Tav, .Yod, .MemFinal]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 41 ∧ verseTotal .Hebrew v2_59 = 2793 := ⟨rfl, rfl⟩

/-- Ezekiel 34:12 (Pym 87, 7647). -/
def v2_60 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Qof, .Resh, .Tav],
    [.Resh, .Ayin, .He],
    [.Ayin, .Dalet, .Resh, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Yod, .Vav, .Tav, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Tsadi, .Alef, .Nun, .Vav],
    [.Nun, .Pe, .Resh, .Shin, .Vav, .Tav],
    [.Kaf, .NunFinal],
    [.Alef, .Bet, .Qof, .Resh],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .He, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Vav, .Mem, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Tsadi, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Ayin, .Nun, .NunFinal],
    [.Vav, .Ayin, .Resh, .Pe, .Lamed]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 87 ∧ verseTotal .Hebrew v2_60 = 7647 := ⟨rfl, rfl⟩

/-- Ezekiel 34:13 (Pym 82, 5721). -/
def v2_61 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .He, .Bet, .Yod, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Vav, .Resh, .Ayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Pe, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 82 ∧ verseTotal .Hebrew v2_61 = 5721 := ⟨rfl, rfl⟩

/-- Ezekiel 34:14 (Pym 76, 5632). -/
def v2_62 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Resh, .Ayin, .He],
    [.Tet, .Vav, .Bet],
    [.Alef, .Resh, .Ayin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Bet, .He, .Resh, .Yod],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Vav, .He, .MemFinal],
    [.Shin, .MemFinal],
    [.Tav, .Resh, .Bet, .Tsadi, .Nun, .He],
    [.Bet, .Nun, .Vav, .He],
    [.Tet, .Vav, .Bet],
    [.Vav, .Mem, .Resh, .Ayin, .He],
    [.Shin, .Mem, .NunFinal],
    [.Tav, .Resh, .Ayin, .Yod, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 76 ∧ verseTotal .Hebrew v2_62 = 5632 := ⟨rfl, rfl⟩

/-- Ezekiel 34:15 (Pym 32, 1080). -/
def v2_63 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .Resh, .Ayin, .He],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Resh, .Bet, .Yod, .Tsadi, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 32 ∧ verseTotal .Hebrew v2_63 = 1080 := ⟨rfl, rfl⟩

/-- Ezekiel 34:16 (Pym 77, 6730). -/
def v2_64 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Dalet, .Tav],
    [.Alef, .Bet, .Qof, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Dalet, .Het, .Tav],
    [.Alef, .Shin, .Yod, .Bet],
    [.Vav, .Lamed, .Nun, .Shin, .Bet, .Resh, .Tav],
    [.Alef, .Het, .Bet, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Vav, .Lamed, .He],
    [.Alef, .Het, .Zayin, .Qof],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Mem, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Zayin, .Qof, .He],
    [.Alef, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Resh, .Ayin, .Nun, .He],
    [.Bet, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 77 ∧ verseTotal .Hebrew v2_64 = 6730 := ⟨rfl, rfl⟩

/-- Ezekiel 34:17 (Pym 51, 2863). -/
def v2_65 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Pe, .Tet],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .He],
    [.Lamed, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Lamed, .Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 51 ∧ verseTotal .Hebrew v2_65 = 2863 := ⟨rfl, rfl⟩

/-- Ezekiel 34:18 (Pym 77, 7420). -/
def v2_66 : VerseOf .Hebrew := [
    [.He, .Mem, .Ayin, .Tet],
    [.Mem, .Kaf, .MemFinal],
    [.He, .Mem, .Resh, .Ayin, .He],
    [.He, .Tet, .Vav, .Bet],
    [.Tav, .Resh, .Ayin, .Vav],
    [.Vav, .Yod, .Tav, .Resh],
    [.Mem, .Resh, .Ayin, .Yod, .Kaf, .MemFinal],
    [.Tav, .Resh, .Mem, .Samekh, .Vav],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Shin, .Qof, .Ayin],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Tav, .Resh, .Pe, .Shin, .Vav, .NunFinal]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 77 ∧ verseTotal .Hebrew v2_66 = 7420 := ⟨rfl, rfl⟩

/-- Ezekiel 34:19 (Pym 38, 3629). -/
def v2_67 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Alef, .Nun, .Yod],
    [.Mem, .Resh, .Mem, .Samekh],
    [.Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Tav, .Resh, .Ayin, .Yod, .Nun, .He],
    [.Vav, .Mem, .Resh, .Pe, .Shin],
    [.Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Tav, .Shin, .Tav, .Yod, .Nun, .He]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 38 ∧ verseTotal .Hebrew v2_67 = 3629 := ⟨rfl, rfl⟩

/-- Ezekiel 34:20 (Pym 52, 2693). -/
def v2_68 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Shin, .Pe, .Tet, .Tav, .Yod],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .He],
    [.Bet, .Resh, .Yod, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Shin, .He],
    [.Resh, .Zayin, .He]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 52 ∧ verseTotal .Hebrew v2_68 = 2693 := ⟨rfl, rfl⟩

/-- Ezekiel 34:21 (Pym 61, 4486). -/
def v2_69 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Bet, .Tsadi, .Dalet],
    [.Vav, .Bet, .Kaf, .Tav, .PeFinal],
    [.Tav, .He, .Dalet, .Pe, .Vav],
    [.Vav, .Bet, .Qof, .Resh, .Nun, .Yod, .Kaf, .MemFinal],
    [.Tav, .Nun, .Gimel, .Het, .Vav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Het, .Lamed, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Yod, .Tsadi, .Vav, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Het, .Vav, .Tsadi, .He]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 61 ∧ verseTotal .Hebrew v2_69 = 4486 := ⟨rfl, rfl⟩

/-- Ezekiel 34:22 (Pym 41, 3121). -/
def v2_70 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Shin, .Ayin, .Tav, .Yod],
    [.Lamed, .Tsadi, .Alef, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Bet, .Zayin],
    [.Vav, .Shin, .Pe, .Tet, .Tav, .Yod],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .He],
    [.Lamed, .Shin, .He]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 41 ∧ verseTotal .Hebrew v2_70 = 3121 := ⟨rfl, rfl⟩

/-- Ezekiel 34:23 (Pym 60, 3428). -/
def v2_71 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Alef, .Het, .Dalet],
    [.Vav, .Resh, .Ayin, .He],
    [.Alef, .Tav, .He, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Vav, .Alef],
    [.Yod, .Resh, .Ayin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .He, .NunFinal],
    [.Lamed, .Resh, .Ayin, .He]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 60 ∧ verseTotal .Hebrew v2_71 = 3428 := ⟨rfl, rfl⟩

/-- Ezekiel 34:24 (Pym 50, 1943). -/
def v2_72 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Nun, .Shin, .Yod, .Alef],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 50 ∧ verseTotal .Hebrew v2_72 = 1943 := ⟨rfl, rfl⟩

/-- Ezekiel 34:25 (Pym 59, 4431). -/
def v2_73 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Het, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Yod, .Shin, .Nun, .Vav],
    [.Bet, .Yod, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 59 ∧ verseTotal .Hebrew v2_73 = 4431 := ⟨rfl, rfl⟩

/-- Ezekiel 34:26 (Pym 52, 4579). -/
def v2_74 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Gimel, .Bet, .Ayin, .Tav, .Yod],
    [.Bet, .Resh, .Kaf, .He],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav, .Yod],
    [.He, .Gimel, .Shin, .MemFinal],
    [.Bet, .Ayin, .Tav, .Vav],
    [.Gimel, .Shin, .Mem, .Yod],
    [.Bet, .Resh, .Kaf, .He],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 52 ∧ verseTotal .Hebrew v2_74 = 4579 := ⟨rfl, rfl⟩

/-- Ezekiel 34:27 (Pym 91, 6079). -/
def v2_75 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .TsadiFinal],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod, .Vav],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Tav, .NunFinal],
    [.Yod, .Bet, .Vav, .Lamed, .He],
    [.Vav, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Bet, .Resh, .Yod],
    [.Alef, .Tav],
    [.Mem, .Tet, .Vav, .Tav],
    [.Ayin, .Lamed, .MemFinal],
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.He, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Bet, .He, .MemFinal]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 91 ∧ verseTotal .Hebrew v2_75 = 6079 := ⟨rfl, rfl⟩

/-- Ezekiel 34:28 (Pym 50, 2190). -/
def v2_76 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Zayin],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Het, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 50 ∧ verseTotal .Hebrew v2_76 = 2190 := ⟨rfl, rfl⟩

/-- Ezekiel 34:29 (Pym 55, 2977). -/
def v2_77 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Tet, .Ayin],
    [.Lamed, .Shin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Samekh, .Pe, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Alef, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Lamed, .Mem, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 55 ∧ verseTotal .Hebrew v2_77 = 2977 := ⟨rfl, rfl⟩

/-- Ezekiel 34:30 (Pym 49, 2056). -/
def v2_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 49 ∧ verseTotal .Hebrew v2_78 = 2056 := ⟨rfl, rfl⟩

/-- Ezekiel 34:31 (Pym 43, 2314). -/
def v2_79 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Tsadi, .Alef, .Nun, .Yod],
    [.Tsadi, .Alef, .NunFinal],
    [.Mem, .Resh, .Ayin, .Yod, .Tav, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 43 ∧ verseTotal .Hebrew v2_79 = 2314 := ⟨rfl, rfl⟩

/-- Ezekiel 35:1 (Pym 18, 575). -/
def v2_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 18 ∧ verseTotal .Hebrew v2_80 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 35:2 (Pym 29, 1672). -/
def v2_81 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 29 ∧ verseTotal .Hebrew v2_81 = 1672 := ⟨rfl, rfl⟩

/-- Ezekiel 35:3 (Pym 62, 4302). -/
def v2_82 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Vav, .Nun, .Tet, .Yod, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Mem, .Shin, .Mem, .He]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 62 ∧ verseTotal .Hebrew v2_82 = 4302 := ⟨rfl, rfl⟩

/-- Ezekiel 35:4 (Pym 38, 2690). -/
def v2_83 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Yod, .KafFinal],
    [.Het, .Resh, .Bet, .He],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Shin, .Mem, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 38 ∧ verseTotal .Hebrew v2_83 = 2690 := ⟨rfl, rfl⟩

/-- Ezekiel 35:5 (Pym 54, 4422). -/
def v2_84 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.He, .Yod, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Bet, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Tav, .Gimel, .Resh],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Het, .Resh, .Bet],
    [.Bet, .Ayin, .Tav],
    [.Alef, .Yod, .Dalet, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Qof, .TsadiFinal]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 54 ∧ verseTotal .Hebrew v2_84 = 4422 := ⟨rfl, rfl⟩

/-- Ezekiel 35:6 (Pym 54, 2451). -/
def v2_85 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Dalet, .MemFinal],
    [.Alef, .Ayin, .Shin, .KafFinal],
    [.Vav, .Dalet, .MemFinal],
    [.Yod, .Resh, .Dalet, .Pe, .KafFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Dalet, .MemFinal],
    [.Shin, .Nun, .Alef, .Tav],
    [.Vav, .Dalet, .MemFinal],
    [.Yod, .Resh, .Dalet, .Pe, .KafFinal]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 54 ∧ verseTotal .Hebrew v2_85 = 2451 := ⟨rfl, rfl⟩

/-- Ezekiel 35:7 (Pym 39, 4215). -/
def v2_86 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Lamed, .Shin, .Mem, .Mem, .He],
    [.Vav, .Shin, .Mem, .Mem, .He],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Bet, .Resh],
    [.Vav, .Shin, .Bet]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 39 ∧ verseTotal .Hebrew v2_86 = 4215 := ⟨rfl, rfl⟩

/-- Ezekiel 35:8 (Pym 54, 2888). -/
def v2_87 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Resh, .Yod, .Vav],
    [.Het, .Lamed, .Lamed, .Yod, .Vav],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Gimel, .Alef, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Pe, .Yod, .Qof, .Yod, .KafFinal],
    [.Het, .Lamed, .Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 54 ∧ verseTotal .Hebrew v2_87 = 2888 := ⟨rfl, rfl⟩

/-- Ezekiel 35:9 (Pym 41, 3154). -/
def v2_88 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Mem, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Tav, .Nun, .KafFinal],
    [.Vav, .Ayin, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Shin, .Bet, .Nun, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 41 ∧ verseTotal .Hebrew v2_88 = 3154 := ⟨rfl, rfl⟩

/-- Ezekiel 35:10 (Pym 54, 4524). -/
def v2_89 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Mem, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Lamed, .Yod],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Vav, .Yod, .Resh, .Shin, .Nun, .Vav, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Shin, .MemFinal],
    [.He, .Yod, .He]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 54 ∧ verseTotal .Hebrew v2_89 = 4524 := ⟨rfl, rfl⟩

/-- Ezekiel 35:11 (Pym 71, 5543). -/
def v2_90 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .Alef, .Pe, .KafFinal],
    [.Vav, .Kaf, .Qof, .Nun, .Alef, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .He],
    [.Mem, .Shin, .Nun, .Alef, .Tav, .Yod, .KafFinal],
    [.Bet, .MemFinal],
    [.Vav, .Nun, .Vav, .Dalet, .Ayin, .Tav, .Yod],
    [.Bet, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Shin, .Pe, .Tet, .KafFinal]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 71 ∧ verseTotal .Hebrew v2_90 = 5543 := ⟨rfl, rfl⟩

/-- Ezekiel 35:12 (Pym 67, 5787). -/
def v2_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Alef, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Mem, .He],
    [.Lamed, .Nun, .Vav],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 67 ∧ verseTotal .Hebrew v2_91 = 5787 := ⟨rfl, rfl⟩

/-- Ezekiel 35:13 (Pym 39, 3109). -/
def v2_92 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Dalet, .Yod, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Pe, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Ayin, .Tav, .Resh, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 39 ∧ verseTotal .Hebrew v2_92 = 3109 := ⟨rfl, rfl⟩

/-- Ezekiel 35:14 (Pym 33, 1882). -/
def v2_93 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Shin, .Mem, .Het],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 33 ∧ verseTotal .Hebrew v2_93 = 1882 := ⟨rfl, rfl⟩

/-- Ezekiel 35:15 (Pym 74, 5706). -/
def v2_94 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Mem, .Het, .Tav, .KafFinal],
    [.Lamed, .Nun, .Het, .Lamed, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Mem, .He],
    [.Kaf, .NunFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 74 ∧ verseTotal .Hebrew v2_94 = 5706 := ⟨rfl, rfl⟩

/-- Ezekiel 36:1 (Pym 47, 3405). -/
def v2_95 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 47 ∧ verseTotal .Hebrew v2_95 = 3405 := ⟨rfl, rfl⟩

/-- Ezekiel 36:2 (Pym 54, 2623). -/
def v2_96 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.He, .Alef, .Vav, .Yod, .Bet],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.He, .Alef, .Het],
    [.Vav, .Bet, .Mem, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Vav, .Resh, .Shin, .He],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Nun, .Vav]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 54 ∧ verseTotal .Hebrew v2_96 = 2623 := ⟨rfl, rfl⟩

/-- Ezekiel 36:3 (Pym 92, 7499). -/
def v2_97 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Bet, .Yod, .Ayin, .NunFinal],
    [.Shin, .Mem, .Vav, .Tav],
    [.Vav, .Shin, .Alef, .PeFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .He, .Yod, .Vav, .Tav, .Kaf, .MemFinal],
    [.Mem, .Vav, .Resh, .Shin, .He],
    [.Lamed, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Tav, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Vav, .Dalet, .Bet, .Tav],
    [.Ayin, .MemFinal]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 92 ∧ verseTotal .Hebrew v2_97 = 7499 := ⟨rfl, rfl⟩

/-- Ezekiel 36:4 (Pym 124, 8114). -/
def v2_98 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Lamed, .Alef, .Pe, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Alef, .Yod, .Vav, .Tav],
    [.Vav, .Lamed, .Het, .Resh, .Bet, .Vav, .Tav],
    [.He, .Shin, .Mem, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Nun, .Ayin, .Zayin, .Bet, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Bet, .Zayin],
    [.Vav, .Lamed, .Lamed, .Ayin, .Gimel],
    [.Lamed, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 124 ∧ verseTotal .Hebrew v2_98 = 8114 := ⟨rfl, rfl⟩

/-- Ezekiel 36:5 (Pym 106, 8010). -/
def v2_99 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Alef, .Shin],
    [.Qof, .Nun, .Alef, .Tav, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Kaf, .Lamed, .Alef],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Vav, .Resh, .Shin, .He],
    [.Bet, .Shin, .Mem, .Het, .Tav],
    [.Kaf, .Lamed],
    [.Lamed, .Bet, .Bet],
    [.Bet, .Shin, .Alef, .Tet],
    [.Nun, .Pe, .Shin],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Mem, .Gimel, .Resh, .Shin, .He],
    [.Lamed, .Bet, .Zayin]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 106 ∧ verseTotal .Hebrew v2_99 = 8010 := ⟨rfl, rfl⟩

/-- Ezekiel 36:6 (Pym 99, 7007). -/
def v2_100 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Lamed, .Alef, .Pe, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Alef, .Yod, .Vav, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Bet, .Qof, .Nun, .Alef, .Tav, .Yod],
    [.Vav, .Bet, .Het, .Mem, .Tav, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.Kaf, .Lamed, .Mem, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Tav, .MemFinal]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 99 ∧ verseTotal .Hebrew v2_100 = 7007 := ⟨rfl, rfl⟩

/-- Ezekiel 36:7 (Pym 61, 3442). -/
def v2_101 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Nun, .Yod],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.He, .Mem, .He],
    [.Kaf, .Lamed, .Mem, .Tav, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 61 ∧ verseTotal .Hebrew v2_101 = 3442 := ⟨rfl, rfl⟩

/-- Ezekiel 36:8 (Pym 50, 4450). -/
def v2_102 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Nun, .Pe, .Kaf, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Vav, .Pe, .Resh, .Yod, .Kaf, .MemFinal],
    [.Tav, .Shin, .Alef, .Vav],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Bet, .Vav],
    [.Lamed, .Bet, .Vav, .Alef]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 50 ∧ verseTotal .Hebrew v2_102 = 4450 := ⟨rfl, rfl⟩

/-- Ezekiel 36:9 (Pym 36, 2248). -/
def v2_103 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Pe, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Vav, .Nun, .Zayin, .Resh, .Ayin, .Tav, .MemFinal]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 36 ∧ verseTotal .Hebrew v2_103 = 2248 := ⟨rfl, rfl⟩

/-- Ezekiel 36:10 (Pym 51, 3739). -/
def v2_104 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed, .He],
    [.Vav, .Nun, .Shin, .Bet, .Vav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Tav, .Bet, .Nun, .Yod, .Nun, .He]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 51 ∧ verseTotal .Hebrew v2_104 = 3739 := ⟨rfl, rfl⟩

/-- Ezekiel 36:11 (Pym 77, 5332). -/
def v2_105 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Vav, .Resh, .Bet, .Vav],
    [.Vav, .Pe, .Resh, .Vav],
    [.Vav, .He, .Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .Qof, .Dalet, .Mem, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Tet, .Bet, .Tav, .Yod],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 77 ∧ verseTotal .Hebrew v2_105 = 5332 := ⟨rfl, rfl⟩

/-- Ezekiel 36:12 (Pym 59, 4008). -/
def v2_106 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Lamed, .Kaf, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Shin, .Vav, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Shin, .Kaf, .Lamed, .MemFinal]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 59 ∧ verseTotal .Hebrew v2_106 = 4008 := ⟨rfl, rfl⟩

/-- Ezekiel 36:13 (Pym 48, 3035). -/
def v2_107 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .Mem, .Shin, .Kaf, .Lamed, .Tav],
    [.Gimel, .Vav, .Yod, .KafFinal],
    [.He, .Yod, .Yod, .Tav]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 48 ∧ verseTotal .Hebrew v2_107 = 3035 := ⟨rfl, rfl⟩

/-- Ezekiel 36:14 (Pym 42, 1815). -/
def v2_108 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Gimel, .Vav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Shin, .Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 42 ∧ verseTotal .Hebrew v2_108 = 1815 := ⟨rfl, rfl⟩

/-- Ezekiel 36:15 (Pym 68, 3927). -/
def v2_109 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Mem, .Yod, .Ayin],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Lamed, .Mem, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .Pe, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Alef, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Gimel, .Vav, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Shin, .Lamed, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 68 ∧ verseTotal .Hebrew v2_109 = 3927 := ⟨rfl, rfl⟩

/-- Ezekiel 36:16 (Pym 18, 575). -/
def v2_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 18 ∧ verseTotal .Hebrew v2_110 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 36:17 (Pym 70, 4729). -/
def v2_111 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Vav, .Yod, .Tet, .Mem, .Alef, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Bet, .Dalet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Bet, .Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .MemFinal],
    [.Kaf, .Tet, .Mem, .Alef, .Tav],
    [.He, .Nun, .Dalet, .He],
    [.He, .Yod, .Tav, .He],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 70 ∧ verseTotal .Hebrew v2_111 = 4729 := ⟨rfl, rfl⟩

/-- Ezekiel 36:18 (Pym 46, 2665). -/
def v2_112 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Pe, .KafFinal],
    [.Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Tet, .Mem, .Alef, .Vav, .He]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 46 ∧ verseTotal .Hebrew v2_112 = 2665 := ⟨rfl, rfl⟩

/-- Ezekiel 36:19 (Pym 44, 3352). -/
def v2_113 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Pe, .Yod, .TsadiFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Zayin, .Resh, .Vav],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Kaf, .Dalet, .Resh, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Ayin, .Lamed, .Yod, .Lamed, .Vav, .Tav, .MemFinal],
    [.Shin, .Pe, .Tet, .Tav, .Yod, .MemFinal]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 44 ∧ verseTotal .Hebrew v2_113 = 3352 := ⟨rfl, rfl⟩

/-- Ezekiel 36:20 (Pym 60, 3155). -/
def v2_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Het, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He],
    [.Vav, .Mem, .Alef, .Resh, .Tsadi, .Vav],
    [.Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 60 ∧ verseTotal .Hebrew v2_114 = 3155 := ⟨rfl, rfl⟩

/-- Ezekiel 36:21 (Pym 44, 3394). -/
def v2_115 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Mem, .Lamed],
    [.Ayin, .Lamed],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .Lamed, .Vav, .He, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Shin, .Mem, .He]
  ]
theorem v2_115_pair : verseCount .Hebrew v2_115 = 44 ∧ verseTotal .Hebrew v2_115 = 3394 := ⟨rfl, rfl⟩

/-- Ezekiel 36:22 (Pym 83, 6560). -/
def v2_116 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Lamed, .Mem, .Ayin, .Nun, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .Lamed, .Tav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 83 ∧ verseTotal .Hebrew v2_116 = 6560 := ⟨rfl, rfl⟩

/-- Ezekiel 36:23 (Pym 85, 4427). -/
def v2_117 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Mem, .Het, .Lamed, .Lamed],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .Lamed, .Tav, .MemFinal],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 85 ∧ verseTotal .Hebrew v2_117 = 4427 := ⟨rfl, rfl⟩

/-- Ezekiel 36:24 (Pym 54, 4451). -/
def v2_118 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Kaf, .MemFinal]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 54 ∧ verseTotal .Hebrew v2_118 = 4451 := ⟨rfl, rfl⟩

/-- Ezekiel 36:25 (Pym 56, 3440). -/
def v2_119 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Resh, .Qof, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Yod, .MemFinal],
    [.Tet, .He, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Tet, .He, .Resh, .Tav, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Tet, .Mem, .Alef, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tet, .He, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 56 ∧ verseTotal .Hebrew v2_119 = 3440 := ⟨rfl, rfl⟩

/-- Ezekiel 36:26 (Pym 63, 5916). -/
def v2_120 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Het, .Dalet, .Shin],
    [.Vav, .Resh, .Vav, .Het],
    [.Het, .Dalet, .Shin, .He],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Vav, .He, .Samekh, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.He, .Alef, .Bet, .NunFinal],
    [.Mem, .Bet, .Shin, .Resh, .Kaf, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Bet, .Shin, .Resh]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 63 ∧ verseTotal .Hebrew v2_120 = 5916 := ⟨rfl, rfl⟩

/-- Ezekiel 36:27 (Pym 52, 5937). -/
def v2_121 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Resh, .Vav, .Het, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Qof, .Yod],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 52 ∧ verseTotal .Hebrew v2_121 = 5937 := ⟨rfl, rfl⟩

/-- Ezekiel 36:28 (Pym 53, 3880). -/
def v2_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 53 ∧ verseTotal .Hebrew v2_122 = 3880 := ⟨rfl, rfl⟩

/-- Ezekiel 36:29 (Pym 58, 4654). -/
def v2_123 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Shin, .Ayin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Tet, .Mem, .Alef, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Dalet, .Gimel, .NunFinal],
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Resh, .Ayin, .Bet]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 58 ∧ verseTotal .Hebrew v2_123 = 4654 := ⟨rfl, rfl⟩

/-- Ezekiel 36:30 (Pym 53, 5004). -/
def v2_124 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Resh, .Yod],
    [.He, .Ayin, .TsadiFinal],
    [.Vav, .Tav, .Nun, .Vav, .Bet, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Resh, .Pe, .Tav],
    [.Resh, .Ayin, .Bet],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 53 ∧ verseTotal .Hebrew v2_124 = 5004 := ⟨rfl, rfl⟩

/-- Ezekiel 36:31 (Pym 70, 5101). -/
def v2_125 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Nun, .Qof, .Tet, .Tav, .MemFinal],
    [.Bet, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 70 ∧ verseTotal .Hebrew v2_125 = 5101 := ⟨rfl, rfl⟩

/-- Ezekiel 36:32 (Pym 57, 2787). -/
def v2_126 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Lamed, .Mem, .Ayin, .Nun, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Vav, .Shin, .Vav],
    [.Vav, .He, .Kaf, .Lamed, .Mem, .Vav],
    [.Mem, .Dalet, .Resh, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 57 ∧ verseTotal .Hebrew v2_126 = 2787 := ⟨rfl, rfl⟩

/-- Ezekiel 36:33 (Pym 61, 3982). -/
def v2_127 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tet, .He, .Resh, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Vav, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Vav, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Bet, .Nun, .Vav],
    [.He, .Het, .Resh, .Bet, .Vav, .Tav]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 61 ∧ verseTotal .Hebrew v2_127 = 3982 := ⟨rfl, rfl⟩

/-- Ezekiel 36:34 (Pym 39, 3790). -/
def v2_128 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .Shin, .Mem, .He],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Shin, .Mem, .Mem, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Bet, .Resh]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 39 ∧ verseTotal .Hebrew v2_128 = 3790 := ⟨rfl, rfl⟩

/-- Ezekiel 36:35 (Pym 65, 5127). -/
def v2_129 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Lamed, .Zayin, .Vav],
    [.He, .Nun, .Shin, .Mem, .He],
    [.He, .Yod, .Tav, .He],
    [.Kaf, .Gimel, .NunFinal],
    [.Ayin, .Dalet, .NunFinal],
    [.Vav, .He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Vav, .He, .Nun, .Shin, .Mem, .Vav, .Tav],
    [.Vav, .He, .Nun, .He, .Resh, .Samekh, .Vav, .Tav],
    [.Bet, .Tsadi, .Vav, .Resh, .Vav, .Tav],
    [.Yod, .Shin, .Bet, .Vav]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 65 ∧ verseTotal .Hebrew v2_129 = 5127 := ⟨rfl, rfl⟩

/-- Ezekiel 36:36 (Pym 76, 5481). -/
def v2_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef, .Resh, .Vav],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Yod, .Tav, .Yod],
    [.He, .Nun, .He, .Resh, .Samekh, .Vav, .Tav],
    [.Nun, .Tet, .Ayin, .Tav, .Yod],
    [.He, .Nun, .Shin, .Mem, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 76 ∧ verseTotal .Hebrew v2_130 = 5481 := ⟨rfl, rfl⟩

/-- Ezekiel 36:37 (Pym 54, 4069). -/
def v2_131 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Dalet],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Dalet, .Resh, .Shin],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .He],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 54 ∧ verseTotal .Hebrew v2_131 = 4069 := ⟨rfl, rfl⟩

/-- Ezekiel 36:38 (Pym 70, 3871). -/
def v2_132 : VerseOf .Hebrew := [
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Tsadi, .Alef, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Mem, .Vav, .Ayin, .Dalet, .Yod, .He],
    [.Kaf, .NunFinal],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Mem, .Lamed, .Alef, .Vav, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 70 ∧ verseTotal .Hebrew v2_132 = 3871 := ⟨rfl, rfl⟩

/-- Ezekiel 37:1 (Pym 57, 2443). -/
def v2_133 : VerseOf .Hebrew := [
    [.He, .Yod, .Tav, .He],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Vav, .Tsadi, .Alef, .Nun, .Yod],
    [.Bet, .Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Nun, .Yod, .Het, .Nun, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Bet, .Qof, .Ayin, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Lamed, .Alef, .He],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 57 ∧ verseTotal .Hebrew v2_133 = 2443 := ⟨rfl, rfl⟩

/-- Ezekiel 37:2 (Pym 54, 2626). -/
def v2_134 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Bet, .Yod, .Resh, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Bet, .Vav, .Tav],
    [.Mem, .Alef, .Dalet],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Bet, .Qof, .Ayin, .He],
    [.Vav, .He, .Nun, .He],
    [.Yod, .Bet, .Shin, .Vav, .Tav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 54 ∧ verseTotal .Hebrew v2_134 = 2626 := ⟨rfl, rfl⟩

/-- Ezekiel 37:3 (Pym 49, 2763). -/
def v2_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Tav, .Het, .Yod, .Yod, .Nun, .He],
    [.He, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 49 ∧ verseTotal .Hebrew v2_135 = 2763 := ⟨rfl, rfl⟩

/-- Ezekiel 37:4 (Pym 57, 3823). -/
def v2_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.He, .Yod, .Bet, .Shin, .Vav, .Tav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 57 ∧ verseTotal .Hebrew v2_136 = 3823 := ⟨rfl, rfl⟩

/-- Ezekiel 37:5 (Pym 45, 1958). -/
def v2_137 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Bet, .Kaf, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Vav, .Het, .Yod, .Yod, .Tav, .MemFinal]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 45 ∧ verseTotal .Hebrew v2_137 = 1958 := ⟨rfl, rfl⟩

/-- Ezekiel 37:6 (Pym 74, 5751). -/
def v2_138 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Lamed, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.Vav, .Qof, .Resh, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Vav, .Het, .Yod, .Yod, .Tav, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 74 ∧ verseTotal .Hebrew v2_138 = 5751 := ⟨rfl, rfl⟩

/-- Ezekiel 37:7 (Pym 55, 4154). -/
def v2_139 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Alef, .Tav, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .Vav, .Lamed],
    [.Kaf, .He, .Nun, .Bet, .Alef, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Ayin, .Shin],
    [.Vav, .Tav, .Qof, .Resh, .Bet, .Vav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Ayin, .Tsadi, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 55 ∧ verseTotal .Hebrew v2_139 = 4154 := ⟨rfl, rfl⟩

/-- Ezekiel 37:8 (Pym 55, 2848). -/
def v2_140 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Shin, .Resh],
    [.Ayin, .Lamed, .He],
    [.Vav, .Yod, .Qof, .Resh, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Vav, .Resh],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Resh, .Vav, .Het],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .He, .MemFinal]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 55 ∧ verseTotal .Hebrew v2_140 = 2848 := ⟨rfl, rfl⟩

/-- Ezekiel 37:9 (Pym 88, 3631). -/
def v2_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Nun, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Resh, .Vav, .Het],
    [.He, .Nun, .Bet, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.He, .Resh, .Vav, .Het],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Vav, .Het, .Vav, .Tav],
    [.Bet, .Alef, .Yod],
    [.He, .Resh, .Vav, .Het],
    [.Vav, .Pe, .Het, .Yod],
    [.Bet, .He, .Resh, .Vav, .Gimel, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Het, .Yod, .Vav]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 88 ∧ verseTotal .Hebrew v2_141 = 3631 := ⟨rfl, rfl⟩

/-- Ezekiel 37:10 (Pym 59, 2577). -/
def v2_142 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Bet, .Alef, .Tav, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Nun, .Yod],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Bet, .He, .MemFinal],
    [.He, .Resh, .Vav, .Het],
    [.Vav, .Yod, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Het, .Yod, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 59 ∧ verseTotal .Hebrew v2_142 = 2577 := ⟨rfl, rfl⟩

/-- Ezekiel 37:11 (Pym 76, 4823). -/
def v2_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .He],
    [.He, .Nun, .He],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Yod, .Bet, .Shin, .Vav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Bet, .Dalet, .He],
    [.Tav, .Qof, .Vav, .Tav, .Nun, .Vav],
    [.Nun, .Gimel, .Zayin, .Resh, .Nun, .Vav],
    [.Lamed, .Nun, .Vav]
  ]
theorem v2_143_pair : verseCount .Hebrew v2_143 = 76 ∧ verseTotal .Hebrew v2_143 = 4823 := ⟨rfl, rfl⟩

/-- Ezekiel 37:12 (Pym 93, 6868). -/
def v2_144 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Qof, .Bet, .Resh, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Qof, .Bet, .Resh, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Mem, .Yod],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_144_pair : verseCount .Hebrew v2_144 = 93 ∧ verseTotal .Hebrew v2_144 = 6868 := ⟨rfl, rfl⟩

/-- Ezekiel 37:13 (Pym 54, 4254). -/
def v2_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Pe, .Tav, .Het, .Yod],
    [.Alef, .Tav],
    [.Qof, .Bet, .Resh, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .He, .Ayin, .Lamed, .Vav, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Qof, .Bet, .Resh, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Mem, .Yod]
  ]
theorem v2_145_pair : verseCount .Hebrew v2_145 = 54 ∧ verseTotal .Hebrew v2_145 = 4254 := ⟨rfl, rfl⟩

/-- Ezekiel 37:14 (Pym 69, 5347). -/
def v2_146 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Resh, .Vav, .Het, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Het, .Yod, .Yod, .Tav, .MemFinal],
    [.Vav, .He, .Nun, .Het, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Kaf, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_146_pair : verseCount .Hebrew v2_146 = 69 ∧ verseTotal .Hebrew v2_146 = 5347 := ⟨rfl, rfl⟩

/-- Ezekiel 37:15 (Pym 18, 575). -/
def v2_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_147_pair : verseCount .Hebrew v2_147 = 18 ∧ verseTotal .Hebrew v2_147 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 37:16 (Pym 91, 5068). -/
def v2_148 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Ayin, .TsadiFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Bet, .Resh, .Vav],
    [.Vav, .Lamed, .Qof, .Het],
    [.Ayin, .TsadiFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Kaf, .Tav, .Vav, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .TsadiFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Bet, .Resh, .Vav]
  ]
theorem v2_148_pair : verseCount .Hebrew v2_148 = 91 ∧ verseTotal .Hebrew v2_148 = 5068 := ⟨rfl, rfl⟩

/-- Ezekiel 37:17 (Pym 37, 1215). -/
def v2_149 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Bet],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Lamed, .KafFinal],
    [.Lamed, .Ayin, .TsadiFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Het, .Dalet, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v2_149_pair : verseCount .Hebrew v2_149 = 37 ∧ verseTotal .Hebrew v2_149 = 1215 := ⟨rfl, rfl⟩

/-- Ezekiel 37:18 (Pym 42, 1984). -/
def v2_150 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Gimel, .Yod, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Mem, .He],
    [.Alef, .Lamed, .He],
    [.Lamed, .KafFinal]
  ]
theorem v2_150_pair : verseCount .Hebrew v2_150 = 42 ∧ verseTotal .Hebrew v2_150 = 1984 := ⟨rfl, rfl⟩

/-- Ezekiel 37:19 (Pym 107, 6662). -/
def v2_151 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Ayin, .TsadiFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Bet, .Resh, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Ayin, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Ayin, .TsadiFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .He, .Yod, .Vav],
    [.Alef, .Het, .Dalet],
    [.Bet, .Yod, .Dalet, .Yod]
  ]
theorem v2_151_pair : verseCount .Hebrew v2_151 = 107 ∧ verseTotal .Hebrew v2_151 = 6662 := ⟨rfl, rfl⟩

/-- Ezekiel 37:20 (Pym 32, 1971). -/
def v2_152 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_152_pair : verseCount .Hebrew v2_152 = 32 ∧ verseTotal .Hebrew v2_152 = 1971 := ⟨rfl, rfl⟩

/-- Ezekiel 37:21 (Pym 90, 5536). -/
def v2_153 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal]
  ]
theorem v2_153_pair : verseCount .Hebrew v2_153 = 90 ∧ verseTotal .Hebrew v2_153 = 5536 := ⟨rfl, rfl⟩

/-- Ezekiel 37:22 (Pym 89, 4912). -/
def v2_154 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Alef, .Het, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Tsadi, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Shin, .Tav, .Yod],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v2_154_pair : verseCount .Hebrew v2_154 = 89 ∧ verseTotal .Hebrew v2_154 = 4912 := ⟨rfl, rfl⟩

/-- Ezekiel 37:23 (Pym 105, 5697). -/
def v2_155 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tet, .Mem, .Alef, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Shin, .Qof, .Vav, .Tsadi, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod, .He, .MemFinal],
    [.Vav, .He, .Vav, .Shin, .Ayin, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav],
    [.Bet, .He, .MemFinal],
    [.Vav, .Tet, .He, .Resh, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_155_pair : verseCount .Hebrew v2_155 = 105 ∧ verseTotal .Hebrew v2_155 = 5697 := ⟨rfl, rfl⟩

/-- Ezekiel 37:24 (Pym 61, 3223). -/
def v2_156 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Resh, .Vav, .Ayin, .He],
    [.Alef, .Het, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Bet, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Het, .Qof, .Tav, .Yod],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v2_156_pair : verseCount .Hebrew v2_156 = 61 ∧ verseTotal .Hebrew v2_156 = 3223 := ⟨rfl, rfl⟩

/-- Ezekiel 37:25 (Pym 97, 5429). -/
def v2_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .He],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.He, .Mem, .He],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_157_pair : verseCount .Hebrew v2_157 = 97 ∧ verseTotal .Hebrew v2_157 = 5429 := ⟨rfl, rfl⟩

/-- Ezekiel 37:26 (Pym 71, 7285). -/
def v2_158 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_158_pair : verseCount .Hebrew v2_158 = 71 ∧ verseTotal .Hebrew v2_158 = 7285 := ⟨rfl, rfl⟩

/-- Ezekiel 37:27 (Pym 42, 1500). -/
def v2_159 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Mem, .Shin, .Kaf, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal]
  ]
theorem v2_159_pair : verseCount .Hebrew v2_159 = 42 ∧ verseTotal .Hebrew v2_159 = 1500 := ⟨rfl, rfl⟩

/-- Ezekiel 37:28 (Pym 50, 3184). -/
def v2_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_160_pair : verseCount .Hebrew v2_160 = 50 ∧ verseTotal .Hebrew v2_160 = 3184 := ⟨rfl, rfl⟩

/-- Ezekiel 38:1 (Pym 18, 575). -/
def v2_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_161_pair : verseCount .Hebrew v2_161 = 18 ∧ verseTotal .Hebrew v2_161 = 575 := ⟨rfl, rfl⟩

/-- Ezekiel 38:2 (Pym 48, 2838). -/
def v2_162 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Gimel],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Mem, .Gimel, .Vav, .Gimel],
    [.Nun, .Shin, .Yod, .Alef],
    [.Resh, .Alef, .Shin],
    [.Mem, .Shin, .KafFinal],
    [.Vav, .Tav, .Bet, .Lamed],
    [.Vav, .He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v2_162_pair : verseCount .Hebrew v2_162 = 48 ∧ verseTotal .Hebrew v2_162 = 2838 := ⟨rfl, rfl⟩

/-- Ezekiel 38:3 (Pym 43, 2852). -/
def v2_163 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Gimel, .Vav, .Gimel],
    [.Nun, .Shin, .Yod, .Alef],
    [.Resh, .Alef, .Shin],
    [.Mem, .Shin, .KafFinal],
    [.Vav, .Tav, .Bet, .Lamed]
  ]
theorem v2_163_pair : verseCount .Hebrew v2_163 = 43 ∧ verseTotal .Hebrew v2_163 = 2852 := ⟨rfl, rfl⟩

/-- Ezekiel 38:4 (Pym 90, 6675). -/
def v2_164 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Vav, .Bet, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Het, .Het, .Yod, .MemFinal],
    [.Bet, .Lamed, .Het, .Yod, .Yod, .KafFinal],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .KafFinal],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Shin, .Yod],
    [.Mem, .Kaf, .Lamed, .Vav, .Lamed],
    [.Kaf, .Lamed, .MemFinal],
    [.Qof, .He, .Lamed],
    [.Resh, .Bet],
    [.Tsadi, .Nun, .He],
    [.Vav, .Mem, .Gimel, .NunFinal],
    [.Tav, .Pe, .Shin, .Yod],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v2_164_pair : verseCount .Hebrew v2_164 = 90 ∧ verseTotal .Hebrew v2_164 = 6675 := ⟨rfl, rfl⟩

/-- Ezekiel 38:5 (Pym 24, 1495). -/
def v2_165 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Samekh],
    [.Kaf, .Vav, .Shin],
    [.Vav, .Pe, .Vav, .Tet],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Mem, .Gimel, .NunFinal],
    [.Vav, .Kaf, .Vav, .Bet, .Ayin]
  ]
theorem v2_165_pair : verseCount .Hebrew v2_165 = 24 ∧ verseTotal .Hebrew v2_165 = 1495 := ⟨rfl, rfl⟩

/-- Ezekiel 38:6 (Pym 50, 3720). -/
def v2_166 : VerseOf .Hebrew := [
    [.Gimel, .Mem, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Gimel, .Pe, .Yod, .He],
    [.Bet, .Yod, .Tav],
    [.Tav, .Vav, .Gimel, .Resh, .Mem, .He],
    [.Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Gimel, .Pe, .Yod, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v2_166_pair : verseCount .Hebrew v2_166 = 50 ∧ verseTotal .Hebrew v2_166 = 3720 := ⟨rfl, rfl⟩

/-- Ezekiel 38:7 (Pym 43, 2309). -/
def v2_167 : VerseOf .Hebrew := [
    [.He, .Kaf, .NunFinal],
    [.Vav, .He, .Kaf, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Qof, .He, .Lamed, .KafFinal],
    [.He, .Nun, .Qof, .He, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Shin, .Mem, .Resh]
  ]
theorem v2_167_pair : verseCount .Hebrew v2_167 = 43 ∧ verseTotal .Hebrew v2_167 = 2309 := ⟨rfl, rfl⟩

/-- Ezekiel 38:8 (Pym 108, 7686). -/
def v2_168 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Tav, .Pe, .Qof, .Dalet],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Shin, .Vav, .Bet, .Bet, .Tav],
    [.Mem, .Het, .Resh, .Bet],
    [.Mem, .Qof, .Bet, .Tsadi, .Tav],
    [.Mem, .Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Het, .Resh, .Bet, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Tsadi, .Alef, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Bet, .Tet, .Het],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v2_168_pair : verseCount .Hebrew v2_168 = 108 ∧ verseTotal .Hebrew v2_168 = 7686 := ⟨rfl, rfl⟩

/-- Ezekiel 38:9 (Pym 54, 4094). -/
def v2_169 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Yod, .Tav],
    [.Kaf, .Shin, .Alef, .He],
    [.Tav, .Bet, .Vav, .Alef],
    [.Kaf, .Ayin, .Nun, .NunFinal],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Gimel, .Pe, .Yod, .KafFinal],
    [.Vav, .Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .KafFinal]
  ]
theorem v2_169_pair : verseCount .Hebrew v2_169 = 54 ∧ verseTotal .Hebrew v2_169 = 4094 := ⟨rfl, rfl⟩

/-- Ezekiel 38:10 (Pym 53, 2725). -/
def v2_170 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Het, .Shin, .Bet, .Tav],
    [.Mem, .Het, .Shin, .Bet, .Tav],
    [.Resh, .Ayin, .He]
  ]
theorem v2_170_pair : verseCount .Hebrew v2_170 = 53 ∧ verseTotal .Hebrew v2_170 = 2725 := ⟨rfl, rfl⟩

/-- Ezekiel 38:11 (Pym 70, 4108). -/
def v2_171 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Resh, .Zayin, .Vav, .Tav],
    [.Alef, .Bet, .Vav, .Alef],
    [.He, .Shin, .Qof, .Tet, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod],
    [.Lamed, .Bet, .Tet, .Het],
    [.Kaf, .Lamed, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .NunFinal],
    [.Het, .Vav, .Mem, .He],
    [.Vav, .Bet, .Resh, .Yod, .Het],
    [.Vav, .Dalet, .Lamed, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v2_171_pair : verseCount .Hebrew v2_171 = 70 ∧ verseTotal .Hebrew v2_171 = 4108 := ⟨rfl, rfl⟩

/-- Ezekiel 38:12 (Pym 73, 4807). -/
def v2_172 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Shin, .Lamed, .Lamed],
    [.Vav, .Lamed, .Bet, .Zayin],
    [.Bet, .Zayin],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Nun, .Vav, .Shin, .Bet, .Tav],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Mem, .Alef, .Samekh, .PeFinal],
    [.Mem, .Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Mem, .Qof, .Nun, .He],
    [.Vav, .Qof, .Nun, .Yod, .NunFinal],
    [.Yod, .Shin, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Tet, .Bet, .Vav, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_172_pair : verseCount .Hebrew v2_172 = 73 ∧ verseTotal .Hebrew v2_172 = 4807 := ⟨rfl, rfl⟩

/-- Ezekiel 38:13 (Pym 95, 7104). -/
def v2_173 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Alef],
    [.Vav, .Dalet, .Dalet, .NunFinal],
    [.Vav, .Samekh, .Het, .Resh, .Yod],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Pe, .Resh, .Yod, .He],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .KafFinal],
    [.He, .Lamed, .Shin, .Lamed, .Lamed],
    [.Shin, .Lamed, .Lamed],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.He, .Lamed, .Bet, .Zayin],
    [.Bet, .Zayin],
    [.He, .Qof, .He, .Lamed, .Tav],
    [.Qof, .He, .Lamed, .KafFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Lamed, .Qof, .Het, .Tav],
    [.Mem, .Qof, .Nun, .He],
    [.Vav, .Qof, .Nun, .Yod, .NunFinal],
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Shin, .Lamed, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v2_173_pair : verseCount .Hebrew v2_173 = 95 ∧ verseTotal .Hebrew v2_173 = 7104 := ⟨rfl, rfl⟩

/-- Ezekiel 38:14 (Pym 65, 3306). -/
def v2_174 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Gimel, .Vav, .Gimel],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Shin, .Bet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Tet, .Het],
    [.Tav, .Dalet, .Ayin]
  ]
theorem v2_174_pair : verseCount .Hebrew v2_174 = 65 ∧ verseTotal .Hebrew v2_174 = 3306 := ⟨rfl, rfl⟩

/-- Ezekiel 38:15 (Pym 60, 3738). -/
def v2_175 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Tav],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .KafFinal],
    [.Mem, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav, .KafFinal],
    [.Resh, .Kaf, .Bet, .Yod],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Qof, .He, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Het, .Yod, .Lamed],
    [.Resh, .Bet]
  ]
theorem v2_175_pair : verseCount .Hebrew v2_175 = 60 ∧ verseTotal .Hebrew v2_175 = 3738 := ⟨rfl, rfl⟩

/-- Ezekiel 38:16 (Pym 90, 6085). -/
def v2_176 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Ayin, .Nun, .NunFinal],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Vav, .He, .Bet, .Alef, .Vav, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Ayin, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Bet, .He, .Qof, .Dalet, .Shin, .Yod],
    [.Bet, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Gimel, .Vav, .Gimel]
  ]
theorem v2_176_pair : verseCount .Hebrew v2_176 = 90 ∧ verseTotal .Hebrew v2_176 = 6085 := ⟨rfl, rfl⟩

/-- Ezekiel 38:17 (Pym 88, 4249). -/
def v2_177 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Qof, .Dalet, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Nun, .Bet, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v2_177_pair : verseCount .Hebrew v2_177 = 88 ∧ verseTotal .Hebrew v2_177 = 4249 := ⟨rfl, rfl⟩

/-- Ezekiel 38:18 (Pym 56, 2504). -/
def v2_178 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Bet, .Vav, .Alef],
    [.Gimel, .Vav, .Gimel],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Ayin, .Lamed, .He],
    [.Het, .Mem, .Tav, .Yod],
    [.Bet, .Alef, .Pe, .Yod]
  ]
theorem v2_178_pair : verseCount .Hebrew v2_178 = 56 ∧ verseTotal .Hebrew v2_178 = 2504 := ⟨rfl, rfl⟩

/-- Ezekiel 38:19 (Pym 54, 4046). -/
def v2_179 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Nun, .Alef, .Tav, .Yod],
    [.Bet, .Alef, .Shin],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Resh, .Ayin, .Shin],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_179_pair : verseCount .Hebrew v2_179 = 54 ∧ verseTotal .Hebrew v2_179 = 4046 := ⟨rfl, rfl⟩

/-- Ezekiel 38:20 (Pym 108, 6701). -/
def v2_180 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Ayin, .Shin, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Dalet, .Gimel, .Yod],
    [.He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Resh, .Mem, .Shin],
    [.He, .Resh, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Nun, .He, .Resh, .Samekh, .Vav],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Pe, .Lamed, .Vav],
    [.He, .Mem, .Dalet, .Resh, .Gimel, .Vav, .Tav],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Vav, .Mem, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Pe, .Vav, .Lamed]
  ]
theorem v2_180_pair : verseCount .Hebrew v2_180 = 108 ∧ verseTotal .Hebrew v2_180 = 6701 := ⟨rfl, rfl⟩

/-- Ezekiel 38:21 (Pym 45, 2488). -/
def v2_181 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Resh, .Yod],
    [.Het, .Resh, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Resh, .Bet],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Tav, .He, .Yod, .He]
  ]
theorem v2_181_pair : verseCount .Hebrew v2_181 = 45 ∧ verseTotal .Hebrew v2_181 = 2488 := ⟨rfl, rfl⟩

/-- Ezekiel 38:22 (Pym 79, 5689). -/
def v2_182 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Pe, .Tet, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Vav, .Bet, .Dalet, .MemFinal],
    [.Vav, .Gimel, .Shin, .MemFinal],
    [.Shin, .Vav, .Tet, .PeFinal],
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Gimel, .Bet, .Yod, .Shin],
    [.Alef, .Shin],
    [.Vav, .Gimel, .Pe, .Resh, .Yod, .Tav],
    [.Alef, .Mem, .Tet, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Gimel, .Pe, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_182_pair : verseCount .Hebrew v2_182 = 79 ∧ verseTotal .Hebrew v2_182 = 5689 := ⟨rfl, rfl⟩

/-- Ezekiel 38:23 (Pym 50, 3323). -/
def v2_183 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Gimel, .Dalet, .Lamed, .Tav, .Yod],
    [.Vav, .He, .Tav, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Vav, .Nun, .Vav, .Dalet, .Ayin, .Tav, .Yod],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_183_pair : verseCount .Hebrew v2_183 = 50 ∧ verseTotal .Hebrew v2_183 = 3323 := ⟨rfl, rfl⟩

/-- Ezekiel 39:1 (Pym 61, 3531). -/
def v2_184 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Gimel, .Vav, .Gimel],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Gimel, .Vav, .Gimel],
    [.Nun, .Shin, .Yod, .Alef],
    [.Resh, .Alef, .Shin],
    [.Mem, .Shin, .KafFinal],
    [.Vav, .Tav, .Bet, .Lamed]
  ]
theorem v2_184_pair : verseCount .Hebrew v2_184 = 61 ∧ verseTotal .Hebrew v2_184 = 3531 := ⟨rfl, rfl⟩

/-- Ezekiel 39:2 (Pym 49, 4530). -/
def v2_185 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Shin, .Shin, .Alef, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .Yod, .KafFinal],
    [.Mem, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .He, .Bet, .Alef, .Vav, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_185_pair : verseCount .Hebrew v2_185 = 49 ∧ verseTotal .Hebrew v2_185 = 4530 := ⟨rfl, rfl⟩

/-- Ezekiel 39:3 (Pym 36, 2161). -/
def v2_186 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod],
    [.Qof, .Shin, .Tav, .KafFinal],
    [.Mem, .Yod, .Dalet],
    [.Shin, .Mem, .Alef, .Vav, .Lamed, .KafFinal],
    [.Vav, .Het, .Tsadi, .Yod, .KafFinal],
    [.Mem, .Yod, .Dalet],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Alef, .Pe, .Yod, .Lamed]
  ]
theorem v2_186_pair : verseCount .Hebrew v2_186 = 36 ∧ verseTotal .Hebrew v2_186 = 2161 := ⟨rfl, rfl⟩

/-- Ezekiel 39:4 (Pym 67, 5435). -/
def v2_187 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Pe, .Vav, .Lamed],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Gimel, .Pe, .Yod, .KafFinal],
    [.Vav, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Tet],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Kaf, .Nun, .PeFinal],
    [.Vav, .Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v2_187_pair : verseCount .Hebrew v2_187 = 67 ∧ verseTotal .Hebrew v2_187 = 5435 := ⟨rfl, rfl⟩

/-- Ezekiel 39:5 (Pym 34, 1959). -/
def v2_188 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Tav, .Pe, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_188_pair : verseCount .Hebrew v2_188 = 34 ∧ verseTotal .Hebrew v2_188 = 1959 := ⟨rfl, rfl⟩

/-- Ezekiel 39:6 (Pym 42, 1767). -/
def v2_189 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Mem, .Gimel, .Vav, .Gimel],
    [.Vav, .Bet, .Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Yod, .Yod, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_189_pair : verseCount .Hebrew v2_189 = 42 ∧ verseTotal .Hebrew v2_189 = 1767 := ⟨rfl, rfl⟩

/-- Ezekiel 39:7 (Pym 72, 4882). -/
def v2_190 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Alef, .Vav, .Dalet, .Yod, .Ayin],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Het, .Lamed],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_190_pair : verseCount .Hebrew v2_190 = 72 ∧ verseTotal .Hebrew v2_190 = 4882 := ⟨rfl, rfl⟩

/-- Ezekiel 39:8 (Pym 38, 1916). -/
def v2_191 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Bet, .Alef, .He],
    [.Vav, .Nun, .He, .Yod, .Tav, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v2_191_pair : verseCount .Hebrew v2_191 = 38 ∧ verseTotal .Hebrew v2_191 = 1916 := ⟨rfl, rfl⟩

/-- Ezekiel 39:9 (Pym 79, 5479). -/
def v2_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Ayin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Ayin, .Resh, .Vav],
    [.Vav, .He, .Shin, .Yod, .Qof, .Vav],
    [.Bet, .Nun, .Shin, .Qof],
    [.Vav, .Mem, .Gimel, .NunFinal],
    [.Vav, .Tsadi, .Nun, .He],
    [.Bet, .Qof, .Shin, .Tav],
    [.Vav, .Bet, .Het, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Qof, .Lamed],
    [.Yod, .Dalet],
    [.Vav, .Bet, .Resh, .Mem, .Het],
    [.Vav, .Bet, .Ayin, .Resh, .Vav],
    [.Bet, .He, .MemFinal],
    [.Alef, .Shin],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v2_192_pair : verseCount .Hebrew v2_192 = 79 ∧ verseTotal .Hebrew v2_192 = 5479 := ⟨rfl, rfl⟩

/-- Ezekiel 39:10 (Pym 83, 4406). -/
def v2_193 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Alef, .Vav],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Tet, .Bet, .Vav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Shin, .Qof],
    [.Yod, .Bet, .Ayin, .Resh, .Vav],
    [.Alef, .Shin],
    [.Vav, .Shin, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Zayin, .Zayin, .Vav],
    [.Alef, .Tav],
    [.Bet, .Zayin, .Zayin, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_193_pair : verseCount .Hebrew v2_193 = 83 ∧ verseTotal .Hebrew v2_193 = 4406 := ⟨rfl, rfl⟩

/-- Ezekiel 39:11 (Pym 102, 6232). -/
def v2_194 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Gimel, .Vav, .Gimel],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Shin, .MemFinal],
    [.Qof, .Bet, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Qof, .Dalet, .Mem, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Het, .Samekh, .Mem, .Tav],
    [.He, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Qof, .Bet, .Resh, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Gimel, .Vav, .Gimel],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Gimel, .Yod, .Alef],
    [.He, .Mem, .Vav, .NunFinal],
    [.Gimel, .Vav, .Gimel]
  ]
theorem v2_194_pair : verseCount .Hebrew v2_194 = 102 ∧ verseTotal .Hebrew v2_194 = 6232 := ⟨rfl, rfl⟩

/-- Ezekiel 39:12 (Pym 36, 3147). -/
def v2_195 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Bet, .Resh, .Vav, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tet, .He, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_195_pair : verseCount .Hebrew v2_195 = 36 ∧ verseTotal .Hebrew v2_195 = 3147 := ⟨rfl, rfl⟩

/-- Ezekiel 39:13 (Pym 42, 1520). -/
def v2_196 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Bet, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.He, .Kaf, .Bet, .Dalet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_196_pair : verseCount .Hebrew v2_196 = 42 ∧ verseTotal .Hebrew v2_196 = 1520 := ⟨rfl, rfl⟩

/-- Ezekiel 39:14 (Pym 79, 5813). -/
def v2_197 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Yod, .Bet, .Dalet, .Yod, .Lamed, .Vav],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Tet, .He, .Resh, .He],
    [.Mem, .Qof, .Tsadi, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Yod, .Het, .Qof, .Resh, .Vav]
  ]
theorem v2_197_pair : verseCount .Hebrew v2_197 = 79 ∧ verseTotal .Hebrew v2_197 = 5813 := ⟨rfl, rfl⟩

/-- Ezekiel 39:15 (Pym 65, 3051). -/
def v2_198 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh, .Vav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Ayin, .Tsadi, .MemFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Nun, .He],
    [.Alef, .Tsadi, .Lamed, .Vav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.He, .Mem, .Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Gimel, .Yod, .Alef],
    [.He, .Mem, .Vav, .NunFinal],
    [.Gimel, .Vav, .Gimel]
  ]
theorem v2_198_pair : verseCount .Hebrew v2_198 = 65 ∧ verseTotal .Hebrew v2_198 = 3051 := ⟨rfl, rfl⟩

/-- Ezekiel 39:16 (Pym 22, 1297). -/
def v2_199 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.He, .Mem, .Vav, .Nun, .He],
    [.Vav, .Tet, .He, .Resh, .Vav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_199_pair : verseCount .Hebrew v2_199 = 22 ∧ verseTotal .Hebrew v2_199 = 1297 := ⟨rfl, rfl⟩

/-- Ezekiel 39:17 (Pym 117, 6926). -/
def v2_200 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Tsadi, .Pe, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Kaf, .Nun, .PeFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.He, .Qof, .Bet, .Tsadi, .Vav],
    [.Vav, .Bet, .Alef, .Vav],
    [.He, .Alef, .Samekh, .Pe, .Vav],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.Zayin, .Bet, .Het, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Kaf, .MemFinal],
    [.Zayin, .Bet, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Bet, .Shin, .Resh],
    [.Vav, .Shin, .Tav, .Yod, .Tav, .MemFinal],
    [.Dalet, .MemFinal]
  ]
theorem v2_200_pair : verseCount .Hebrew v2_200 = 117 ∧ verseTotal .Hebrew v2_200 = 6926 := ⟨rfl, rfl⟩

/-- Ezekiel 39:18 (Pym 61, 4973). -/
def v2_201 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Resh],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Dalet, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Shin, .Tav, .Vav],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Resh, .Yod, .Alef, .Yod],
    [.Bet, .Shin, .NunFinal],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v2_201_pair : verseCount .Hebrew v2_201 = 61 ∧ verseTotal .Hebrew v2_201 = 4973 := ⟨rfl, rfl⟩

/-- Ezekiel 39:19 (Pym 44, 3835). -/
def v2_202 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Het, .Lamed, .Bet],
    [.Lamed, .Shin, .Bet, .Ayin, .He],
    [.Vav, .Shin, .Tav, .Yod, .Tav, .MemFinal],
    [.Dalet, .MemFinal],
    [.Lamed, .Shin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Bet, .Het, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_202_pair : verseCount .Hebrew v2_202 = 44 ∧ verseTotal .Hebrew v2_202 = 3835 := ⟨rfl, rfl⟩

/-- Ezekiel 39:20 (Pym 46, 2553). -/
def v2_203 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Ayin, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Samekh, .Vav, .Samekh],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_203_pair : verseCount .Hebrew v2_203 = 46 ∧ verseTotal .Hebrew v2_203 = 2553 := ⟨rfl, rfl⟩

/-- Ezekiel 39:21 (Pym 59, 5557). -/
def v2_204 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .Yod],
    [.Bet, .He, .MemFinal]
  ]
theorem v2_204_pair : verseCount .Hebrew v2_204 = 59 ∧ verseTotal .Hebrew v2_204 = 5557 := ⟨rfl, rfl⟩

/-- Ezekiel 39:22 (Pym 43, 1472). -/
def v2_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .He, .Lamed, .Alef, .He]
  ]
theorem v2_205_pair : verseCount .Hebrew v2_205 = 43 ∧ verseTotal .Hebrew v2_205 = 1472 := ⟨rfl, rfl⟩

/-- Ezekiel 39:23 (Pym 75, 4293). -/
def v2_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Vav, .Nun, .MemFinal],
    [.Gimel, .Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Bet, .Yod],
    [.Vav, .Alef, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod],
    [.Mem, .He, .MemFinal],
    [.Vav, .Alef, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v2_206_pair : verseCount .Hebrew v2_206 = 75 ∧ verseTotal .Hebrew v2_206 = 4293 := ⟨rfl, rfl⟩

/-- Ezekiel 39:24 (Pym 33, 3164). -/
def v2_207 : VerseOf .Hebrew := [
    [.Kaf, .Tet, .Mem, .Alef, .Tav, .MemFinal],
    [.Vav, .Kaf, .Pe, .Shin, .Ayin, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod],
    [.Mem, .He, .MemFinal]
  ]
theorem v2_207_pair : verseCount .Hebrew v2_207 = 33 ∧ verseTotal .Hebrew v2_207 = 3164 := ⟨rfl, rfl⟩

/-- Ezekiel 39:25 (Pym 62, 5558). -/
def v2_208 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Tav, .He],
    [.Alef, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Resh, .Het, .Mem, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Qof, .Nun, .Alef, .Tav, .Yod],
    [.Lamed, .Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod]
  ]
theorem v2_208_pair : verseCount .Hebrew v2_208 = 62 ∧ verseTotal .Hebrew v2_208 = 5558 := ⟨rfl, rfl⟩

/-- Ezekiel 39:26 (Pym 54, 4296). -/
def v2_209 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Mem, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Bet, .Yod],
    [.Bet, .Shin, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v2_209_pair : verseCount .Hebrew v2_209 = 54 ∧ verseTotal .Hebrew v2_209 = 4296 := ⟨rfl, rfl⟩

/-- Ezekiel 39:27 (Pym 61, 4276). -/
def v2_210 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Vav, .Bet, .Bet, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Bet, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v2_210_pair : verseCount .Hebrew v2_210 = 61 ∧ verseTotal .Hebrew v2_210 = 4276 := ⟨rfl, rfl⟩

/-- Ezekiel 39:28 (Pym 67, 3626). -/
def v2_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Bet, .He, .Gimel, .Lamed, .Vav, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Nun, .Samekh, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Tav, .Yod, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .He, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v2_211_pair : verseCount .Hebrew v2_211 = 67 ∧ verseTotal .Hebrew v2_211 = 3626 := ⟨rfl, rfl⟩

/-- Ezekiel 39:29 (Pym 52, 4184). -/
def v2_212 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Samekh, .Tav, .Yod, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Pe, .Nun, .Yod],
    [.Mem, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .Kaf, .Tav, .Yod],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_212_pair : verseCount .Hebrew v2_212 = 52 ∧ verseTotal .Hebrew v2_212 = 4184 := ⟨rfl, rfl⟩

/-- Ezekiel 40:1 (Pym 97, 7894). -/
def v2_213 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Lamed, .Gimel, .Lamed, .Vav, .Tav, .Nun, .Vav],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Shin, .Nun, .He],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Alef, .Het, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Tav, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Yod, .Tav, .He],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav, .Yod],
    [.Shin, .Mem, .He]
  ]
theorem v2_213_pair : verseCount .Hebrew v2_213 = 97 ∧ verseTotal .Hebrew v2_213 = 7894 := ⟨rfl, rfl⟩

/-- Ezekiel 40:2 (Pym 61, 2725). -/
def v2_214 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Yod, .Het, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Gimel, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Mem, .Bet, .Nun, .He],
    [.Ayin, .Yod, .Resh],
    [.Mem, .Nun, .Gimel, .Bet]
  ]
theorem v2_214_pair : verseCount .Hebrew v2_214 = 61 ∧ verseTotal .Hebrew v2_214 = 2725 := ⟨rfl, rfl⟩

/-- Ezekiel 40:3 (Pym 66, 4741). -/
def v2_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef],
    [.Alef, .Vav, .Tav, .Yod],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Resh, .Alef, .He, .Vav],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Pe, .Tav, .Yod, .Lamed],
    [.Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Qof, .Nun, .He],
    [.He, .Mem, .Dalet, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Shin, .Ayin, .Resh]
  ]
theorem v2_215_pair : verseCount .Hebrew v2_215 = 66 ∧ verseTotal .Hebrew v2_215 = 4741 := ⟨rfl, rfl⟩

/-- Ezekiel 40:4 (Pym 106, 7162). -/
def v2_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Resh, .Alef, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Shin, .Mem, .Ayin],
    [.Vav, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Resh, .Alef, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Resh, .Alef, .Vav, .Tav, .Kaf, .He],
    [.He, .Bet, .Alef, .Tav, .He],
    [.He, .Nun, .He],
    [.He, .Gimel, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_216_pair : verseCount .Hebrew v2_216 = 106 ∧ verseTotal .Hebrew v2_216 = 7162 := ⟨rfl, rfl⟩

/-- Ezekiel 40:5 (Pym 84, 3885). -/
def v2_217 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Het, .Vav, .Mem, .He],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Bet, .Yod, .Dalet],
    [.He, .Alef, .Yod, .Shin],
    [.Qof, .Nun, .He],
    [.He, .Mem, .Dalet, .He],
    [.Shin, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Tet, .Pe, .Het],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Het, .Bet],
    [.He, .Bet, .Nun, .Yod, .NunFinal],
    [.Qof, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Vav, .Qof, .Vav, .Mem, .He],
    [.Qof, .Nun, .He],
    [.Alef, .Het, .Dalet]
  ]
theorem v2_217_pair : verseCount .Hebrew v2_217 = 84 ∧ verseTotal .Hebrew v2_217 = 3885 := ⟨rfl, rfl⟩

/-- Ezekiel 40:6 (Pym 75, 4823). -/
def v2_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .Mem, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Mem, .Ayin, .Lamed, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Samekh, .PeFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Qof, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Resh, .Het, .Bet],
    [.Vav, .Alef, .Tav],
    [.Samekh, .PeFinal],
    [.Alef, .Het, .Dalet],
    [.Qof, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Resh, .Het, .Bet]
  ]
theorem v2_218_pair : verseCount .Hebrew v2_218 = 75 ∧ verseTotal .Hebrew v2_218 = 4823 := ⟨rfl, rfl⟩

/-- Ezekiel 40:7 (Pym 69, 4663). -/
def v2_219 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Alef],
    [.Qof, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Qof, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Resh, .Het, .Bet],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Tav, .Alef, .Yod, .MemFinal],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Samekh, .PeFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Mem, .Alef, .Tsadi, .Lamed],
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Mem, .He, .Bet, .Yod, .Tav],
    [.Qof, .Nun, .He],
    [.Alef, .Het, .Dalet]
  ]
theorem v2_219_pair : verseCount .Hebrew v2_219 = 69 ∧ verseTotal .Hebrew v2_219 = 4663 := ⟨rfl, rfl⟩

/-- Ezekiel 40:8 (Pym 24, 1732). -/
def v2_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Mem, .He, .Bet, .Yod, .Tav],
    [.Qof, .Nun, .He],
    [.Alef, .Het, .Dalet]
  ]
theorem v2_220_pair : verseCount .Hebrew v2_220 = 24 ∧ verseTotal .Hebrew v2_220 = 1732 := ⟨rfl, rfl⟩

/-- Ezekiel 40:9 (Pym 47, 4308). -/
def v2_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Shin, .Mem, .Nun, .He],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Yod, .Lamed, .Vav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Mem, .He, .Bet, .Yod, .Tav]
  ]
theorem v2_221_pair : verseCount .Hebrew v2_221 = 47 ∧ verseTotal .Hebrew v2_221 = 4308 := ⟨rfl, rfl⟩

/-- Ezekiel 40:10 (Pym 62, 5291). -/
def v2_222 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Yod],
    [.He, .Shin, .Ayin, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Mem, .Pe, .He],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Mem, .Pe, .He],
    [.Mem, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Shin, .Lamed, .Shin, .Tav, .MemFinal],
    [.Vav, .Mem, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Alef, .Yod, .Lamed, .MemFinal],
    [.Mem, .Pe, .He],
    [.Vav, .Mem, .Pe, .Vav]
  ]
theorem v2_222_pair : verseCount .Hebrew v2_222 = 62 ∧ verseTotal .Hebrew v2_222 = 5291 := ⟨rfl, rfl⟩

/-- Ezekiel 40:11 (Pym 42, 5205). -/
def v2_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Het, .Bet],
    [.Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .KafFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v2_223_pair : verseCount .Hebrew v2_223 = 42 ∧ verseTotal .Hebrew v2_223 = 5205 := ⟨rfl, rfl⟩

/-- Ezekiel 40:12 (Pym 57, 4875). -/
def v2_224 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Tav, .Alef, .Vav, .Tav],
    [.Alef, .Mem, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Alef, .Mem, .He],
    [.Alef, .Het, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Pe, .He],
    [.Vav, .He, .Tav, .Alef],
    [.Shin, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Pe, .Vav],
    [.Vav, .Shin, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Pe, .Vav]
  ]
theorem v2_224_pair : verseCount .Hebrew v2_224 = 57 ∧ verseTotal .Hebrew v2_224 = 4875 := ⟨rfl, rfl⟩

/-- Ezekiel 40:13 (Pym 45, 4194). -/
def v2_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.Mem, .Gimel, .Gimel],
    [.He, .Tav, .Alef],
    [.Lamed, .Gimel, .Gimel, .Vav],
    [.Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Pe, .Tav, .Het],
    [.Nun, .Gimel, .Dalet],
    [.Pe, .Tav, .Het]
  ]
theorem v2_225_pair : verseCount .Hebrew v2_225 = 45 ∧ verseTotal .Hebrew v2_225 = 4194 := ⟨rfl, rfl⟩

/-- Ezekiel 40:14 (Pym 40, 2678). -/
def v2_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Yod, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Shin, .Ayin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_226_pair : verseCount .Hebrew v2_226 = 40 ∧ verseTotal .Hebrew v2_226 = 2678 := ⟨rfl, rfl⟩

/-- Ezekiel 40:15 (Pym 43, 2848). -/
def v2_227 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Ayin, .Resh],
    [.He, .Yod, .Alef, .Tav, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He]
  ]
theorem v2_227_pair : verseCount .Hebrew v2_227 = 43 ∧ verseTotal .Hebrew v2_227 = 2848 := ⟨rfl, rfl⟩

/-- Ezekiel 40:16 (Pym 86, 4754). -/
def v2_228 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .Nun, .Vav, .Tav],
    [.Alef, .Tet, .Mem, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Tav, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Mem, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Mem, .He],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Kaf, .NunFinal],
    [.Lamed, .Alef, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Het, .Lamed, .Vav, .Nun, .Vav, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Pe, .Nun, .Yod, .Mem, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Yod, .Lamed],
    [.Tav, .Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v2_228_pair : verseCount .Hebrew v2_228 = 86 ∧ verseTotal .Hebrew v2_228 = 4754 := ⟨rfl, rfl⟩

/-- Ezekiel 40:17 (Pym 67, 4509). -/
def v2_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Vav, .Resh, .Tsadi, .Pe, .He],
    [.Ayin, .Shin, .Vav, .Yod],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Resh, .Tsadi, .Pe, .He]
  ]
theorem v2_229_pair : verseCount .Hebrew v2_229 = 67 ∧ verseTotal .Hebrew v2_229 = 4509 := ⟨rfl, rfl⟩

/-- Ezekiel 40:18 (Pym 42, 4182). -/
def v2_230 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Tsadi, .Pe, .He],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Alef, .Resh, .KafFinal],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Tsadi, .Pe, .He],
    [.He, .Tav, .Het, .Tav, .Vav, .Nun, .He]
  ]
theorem v2_230_pair : verseCount .Hebrew v2_230 = 42 ∧ verseTotal .Hebrew v2_230 = 4182 := ⟨rfl, rfl⟩

/-- Ezekiel 40:19 (Pym 58, 3229). -/
def v2_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Resh, .Het, .Bet],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Shin, .Ayin, .Resh],
    [.He, .Tav, .Het, .Tav, .Vav, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v2_231_pair : verseCount .Hebrew v2_231 = 58 ∧ verseTotal .Hebrew v2_231 = 3229 := ⟨rfl, rfl⟩

/-- Ezekiel 40:20 (Pym 43, 2682). -/
def v2_232 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Mem, .Dalet, .Dalet],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Resh, .Het, .Bet, .Vav]
  ]
theorem v2_232_pair : verseCount .Hebrew v2_232 = 43 ∧ verseTotal .Hebrew v2_232 = 2682 := ⟨rfl, rfl⟩

/-- Ezekiel 40:21 (Pym 76, 5613). -/
def v2_233 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Vav],
    [.Shin, .Lamed, .Vav, .Shin, .He],
    [.Mem, .Pe, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Mem, .Pe, .Vav],
    [.Vav, .Alef, .Yod, .Lamed, .Vav],
    [.Vav, .Alef, .Lamed, .Mem, .Vav],
    [.He, .Yod, .He],
    [.Kaf, .Mem, .Dalet, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Resh, .Het, .Bet],
    [.Het, .Mem, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He]
  ]
theorem v2_233_pair : verseCount .Hebrew v2_233 = 76 ∧ verseTotal .Hebrew v2_233 = 5613 := ⟨rfl, rfl⟩

/-- Ezekiel 40:22 (Pym 67, 4268). -/
def v2_234 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .Vav, .Nun, .Vav],
    [.Vav, .Alef, .Lamed, .Mem, .Vav],
    [.Vav, .Tav, .Mem, .Resh, .Vav],
    [.Kaf, .Mem, .Dalet, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Vav],
    [.Vav, .Alef, .Yod, .Lamed, .Mem, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_234_pair : verseCount .Hebrew v2_234 = 67 ∧ verseTotal .Hebrew v2_234 = 4268 := ⟨rfl, rfl⟩

/-- Ezekiel 40:23 (Pym 51, 3540). -/
def v2_235 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Resh],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Nun, .Gimel, .Dalet],
    [.He, .Shin, .Ayin, .Resh],
    [.Lamed, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Lamed, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Mem, .Shin, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He]
  ]
theorem v2_235_pair : verseCount .Hebrew v2_235 = 51 ∧ verseTotal .Hebrew v2_235 = 3540 := ⟨rfl, rfl⟩

/-- Ezekiel 40:24 (Pym 53, 2431). -/
def v2_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Kaf, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Ayin, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Vav, .Mem, .Dalet, .Dalet],
    [.Alef, .Yod, .Lamed, .Vav],
    [.Vav, .Alef, .Yod, .Lamed, .Mem, .Vav],
    [.Kaf, .Mem, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_236_pair : verseCount .Hebrew v2_236 = 53 ∧ verseTotal .Hebrew v2_236 = 2431 := ⟨rfl, rfl⟩

/-- Ezekiel 40:25 (Pym 62, 2918). -/
def v2_237 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef, .Yod, .Lamed, .Mem, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Kaf, .He, .Het, .Lamed, .Nun, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Het, .Mem, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He]
  ]
theorem v2_237_pair : verseCount .Hebrew v2_237 = 62 ∧ verseTotal .Hebrew v2_237 = 2918 := ⟨rfl, rfl⟩

/-- Ezekiel 40:26 (Pym 53, 2833). -/
def v2_238 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .He],
    [.Ayin, .Lamed, .Vav, .Tav, .Vav],
    [.Vav, .Alef, .Lamed, .Mem, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Pe, .Vav],
    [.Vav, .Alef, .Het, .Dalet],
    [.Mem, .Pe, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Lamed, .Vav]
  ]
theorem v2_238_pair : verseCount .Hebrew v2_238 = 53 ∧ verseTotal .Hebrew v2_238 = 2833 := ⟨rfl, rfl⟩

/-- Ezekiel 40:27 (Pym 51, 3826). -/
def v2_239 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Resh],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Mem, .Shin, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.He, .Shin, .Ayin, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v2_239_pair : verseCount .Hebrew v2_239 = 51 ∧ verseTotal .Hebrew v2_239 = 3826 := ⟨rfl, rfl⟩

/-- Ezekiel 40:28 (Pym 51, 3242). -/
def v2_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Kaf, .Mem, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_240_pair : verseCount .Hebrew v2_240 = 51 ∧ verseTotal .Hebrew v2_240 = 3242 := ⟨rfl, rfl⟩

/-- Ezekiel 40:29 (Pym 74, 4165). -/
def v2_241 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Vav],
    [.Vav, .Alef, .Yod, .Lamed, .Vav],
    [.Vav, .Alef, .Lamed, .Mem, .Vav],
    [.Kaf, .Mem, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Het, .Lamed, .Vav, .Nun, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef, .Lamed, .Mem, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v2_241_pair : verseCount .Hebrew v2_241 = 74 ∧ verseTotal .Hebrew v2_241 = 4165 := ⟨rfl, rfl⟩

/-- Ezekiel 40:30 (Pym 40, 2883). -/
def v2_242 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Mem, .Vav, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v2_242_pair : verseCount .Hebrew v2_242 = 40 ∧ verseTotal .Hebrew v2_242 = 2883 := ⟨rfl, rfl⟩

/-- Ezekiel 40:31 (Pym 43, 2449). -/
def v2_243 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Het, .Tsadi, .Resh],
    [.He, .Het, .Tsadi, .Vav, .Nun, .He],
    [.Vav, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Lamed, .Vav],
    [.Vav, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Mem, .Ayin, .Lamed, .Vav]
  ]
theorem v2_243_pair : verseCount .Hebrew v2_243 = 43 ∧ verseTotal .Hebrew v2_243 = 2449 := ⟨rfl, rfl⟩

/-- Ezekiel 40:32 (Pym 46, 2548). -/
def v2_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.Kaf, .Mem, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_244_pair : verseCount .Hebrew v2_244 = 46 ∧ verseTotal .Hebrew v2_244 = 2548 := ⟨rfl, rfl⟩

/-- Ezekiel 40:33 (Pym 72, 3754). -/
def v2_245 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Vav],
    [.Vav, .Alef, .Lamed, .Vav],
    [.Vav, .Alef, .Lamed, .Mem, .Vav],
    [.Kaf, .Mem, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Het, .Lamed, .Vav, .Nun, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef, .Lamed, .Mem, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Het, .Mem, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He]
  ]
theorem v2_245_pair : verseCount .Hebrew v2_245 = 72 ∧ verseTotal .Hebrew v2_245 = 3754 := ⟨rfl, rfl⟩

/-- Ezekiel 40:34 (Pym 48, 2700). -/
def v2_246 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Mem, .Vav],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Vav, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Vav],
    [.Mem, .Pe, .Vav],
    [.Vav, .Mem, .Pe, .Vav],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .Ayin, .Lamed, .Vav]
  ]
theorem v2_246_pair : verseCount .Hebrew v2_246 = 48 ∧ verseTotal .Hebrew v2_246 = 2700 := ⟨rfl, rfl⟩

/-- Ezekiel 40:35 (Pym 30, 1486). -/
def v2_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Mem, .Dalet, .Dalet],
    [.Kaf, .Mem, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_247_pair : verseCount .Hebrew v2_247 = 30 ∧ verseTotal .Hebrew v2_247 = 1486 := ⟨rfl, rfl⟩

/-- Ezekiel 40:36 (Pym 55, 3118). -/
def v2_248 : VerseOf .Hebrew := [
    [.Tav, .Alef, .Vav],
    [.Alef, .Lamed, .Vav],
    [.Vav, .Alef, .Lamed, .Mem, .Vav],
    [.Vav, .Het, .Lamed, .Vav, .Nun, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Het, .Mem, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He]
  ]
theorem v2_248_pair : verseCount .Hebrew v2_248 = 55 ∧ verseTotal .Hebrew v2_248 = 3118 := ⟨rfl, rfl⟩

/-- Ezekiel 40:37 (Pym 49, 2680). -/
def v2_249 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Lamed, .Vav],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Vav, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Lamed, .Vav],
    [.Mem, .Pe, .Vav],
    [.Vav, .Mem, .Pe, .Vav],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .Ayin, .Lamed, .Vav]
  ]
theorem v2_249_pair : verseCount .Hebrew v2_249 = 49 ∧ verseTotal .Hebrew v2_249 = 2680 := ⟨rfl, rfl⟩

/-- Ezekiel 40:38 (Pym 35, 2467). -/
def v2_250 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Kaf, .He],
    [.Vav, .Pe, .Tav, .Het, .He],
    [.Bet, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Yod, .Dalet, .Yod, .Het, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v2_250_pair : verseCount .Hebrew v2_250 = 35 ∧ verseTotal .Hebrew v2_250 = 2467 := ⟨rfl, rfl⟩

/-- Ezekiel 40:39 (Pym 62, 4635). -/
def v2_251 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Mem, .Pe, .Vav],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Mem, .Pe, .He],
    [.Lamed, .Shin, .Het, .Vav, .Tet],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .He, .Alef, .Shin, .MemFinal]
  ]
theorem v2_251_pair : verseCount .Hebrew v2_251 = 62 ∧ verseTotal .Hebrew v2_251 = 4635 := ⟨rfl, rfl⟩

/-- Ezekiel 40:40 (Pym 74, 6882). -/
def v2_252 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Kaf, .Tav, .PeFinal],
    [.Mem, .Het, .Vav, .Tsadi, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh],
    [.He, .Tsadi, .Pe, .Vav, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Vav, .Alef, .Lamed],
    [.He, .Kaf, .Tav, .PeFinal],
    [.He, .Alef, .Het, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav]
  ]
theorem v2_252_pair : verseCount .Hebrew v2_252 = 74 ∧ verseTotal .Hebrew v2_252 = 6882 := ⟨rfl, rfl⟩

/-- Ezekiel 40:41 (Pym 58, 5119). -/
def v2_253 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Mem, .Pe, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Mem, .Pe, .He],
    [.Lamed, .Kaf, .Tav, .PeFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Het, .Tet, .Vav]
  ]
theorem v2_253_pair : verseCount .Hebrew v2_253 = 58 ∧ verseTotal .Hebrew v2_253 = 5119 := ⟨rfl, rfl⟩

/-- Ezekiel 40:42 (Pym 102, 5851). -/
def v2_254 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Lamed, .Ayin, .Vav, .Lamed, .He],
    [.Alef, .Bet, .Nun, .Yod],
    [.Gimel, .Zayin, .Yod, .Tav],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Vav, .Resh, .Het, .Bet],
    [.Alef, .Mem, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Vav, .Gimel, .Bet, .He],
    [.Alef, .Mem, .He],
    [.Alef, .Het, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Nun, .Yod, .Het, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Het, .Tet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Bet, .MemFinal],
    [.Vav, .He, .Zayin, .Bet, .Het]
  ]
theorem v2_254_pair : verseCount .Hebrew v2_254 = 102 ∧ verseTotal .Hebrew v2_254 = 5851 := ⟨rfl, rfl⟩

/-- Ezekiel 40:43 (Pym 49, 3374). -/
def v2_255 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Tet, .Pe, .Het],
    [.Alef, .Het, .Dalet],
    [.Mem, .Vav, .Kaf, .Nun, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Lamed],
    [.He, .Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.Bet, .Shin, .Resh],
    [.He, .Qof, .Resh, .Bet, .NunFinal]
  ]
theorem v2_255_pair : verseCount .Hebrew v2_255 = 49 ∧ verseTotal .Hebrew v2_255 = 3374 := ⟨rfl, rfl⟩

/-- Ezekiel 40:44 (Pym 91, 7116). -/
def v2_256 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Het, .Vav, .Tsadi, .He],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Tsadi, .Pe, .NunFinal]
  ]
theorem v2_256_pair : verseCount .Hebrew v2_256 = 91 ∧ verseTotal .Hebrew v2_256 = 7116 := ⟨rfl, rfl⟩

/-- Ezekiel 40:45 (Pym 49, 3862). -/
def v2_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Zayin, .He],
    [.He, .Lamed, .Shin, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Nun, .Yod, .He],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v2_257_pair : verseCount .Hebrew v2_257 = 49 ∧ verseTotal .Hebrew v2_257 = 3862 := ⟨rfl, rfl⟩

/-- Ezekiel 40:46 (Pym 75, 5024). -/
def v2_258 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Shin, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Nun, .Yod, .He],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.He, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Resh, .Tav, .Vav]
  ]
theorem v2_258_pair : verseCount .Hebrew v2_258 = 75 ∧ verseTotal .Hebrew v2_258 = 5024 := ⟨rfl, rfl⟩

/-- Ezekiel 40:47 (Pym 48, 2752). -/
def v2_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.Alef, .Resh, .KafFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He],
    [.Mem, .Resh, .Bet, .Ayin, .Tav],
    [.Vav, .He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v2_259_pair : verseCount .Hebrew v2_259 = 48 ∧ verseTotal .Hebrew v2_259 = 2752 := ⟨rfl, rfl⟩

/-- Ezekiel 40:48 (Pym 74, 5809). -/
def v2_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .MemFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Pe, .He],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Pe, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.He, .Shin, .Ayin, .Resh],
    [.Shin, .Lamed, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Pe, .Vav],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Pe, .Vav]
  ]
theorem v2_260_pair : verseCount .Hebrew v2_260 = 74 ∧ verseTotal .Hebrew v2_260 = 5809 := ⟨rfl, rfl⟩

/-- Ezekiel 40:49 (Pym 75, 4377). -/
def v2_261 : VerseOf .Hebrew := [
    [.Alef, .Resh, .KafFinal],
    [.He, .Alef, .Lamed, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Vav, .Bet, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Pe, .He],
    [.Vav, .Alef, .Het, .Dalet],
    [.Mem, .Pe, .He]
  ]
theorem v2_261_pair : verseCount .Hebrew v2_261 = 75 ∧ verseTotal .Hebrew v2_261 = 4377 := ⟨rfl, rfl⟩

/-- Ezekiel 41:1 (Pym 58, 3770). -/
def v2_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet],
    [.Mem, .Pe, .Vav],
    [.Vav, .Shin, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet],
    [.Mem, .Pe, .Vav],
    [.Resh, .Het, .Bet],
    [.He, .Alef, .He, .Lamed]
  ]
theorem v2_262_pair : verseCount .Hebrew v2_262 = 58 ∧ verseTotal .Hebrew v2_262 = 3770 := ⟨rfl, rfl⟩

/-- Ezekiel 41:2 (Pym 75, 6517). -/
def v2_263 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Bet],
    [.He, .Pe, .Tav, .Het],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Kaf, .Tav, .Pe, .Vav, .Tav],
    [.He, .Pe, .Tav, .Het],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Pe, .Vav],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Pe, .Vav],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He]
  ]
theorem v2_263_pair : verseCount .Hebrew v2_263 = 75 ∧ verseTotal .Hebrew v2_263 = 6517 := ⟨rfl, rfl⟩

/-- Ezekiel 41:3 (Pym 54, 5089). -/
def v2_264 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .Mem, .He],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Yod, .Lamed],
    [.He, .Pe, .Tav, .Het],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .He, .Pe, .Tav, .Het],
    [.Shin, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Resh, .Het, .Bet],
    [.He, .Pe, .Tav, .Het],
    [.Shin, .Bet, .Ayin],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v2_264_pair : verseCount .Hebrew v2_264 = 54 ∧ verseTotal .Hebrew v2_264 = 5089 := ⟨rfl, rfl⟩

/-- Ezekiel 41:4 (Pym 59, 3650). -/
def v2_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Zayin, .He],
    [.Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_265_pair : verseCount .Hebrew v2_265 = 59 ∧ verseTotal .Hebrew v2_265 = 3650 := ⟨rfl, rfl⟩

/-- Ezekiel 41:5 (Pym 49, 3629). -/
def v2_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet],
    [.Qof, .Yod, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Shin, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Resh, .Het, .Bet],
    [.He, .Tsadi, .Lamed, .Ayin],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_266_pair : verseCount .Hebrew v2_266 = 49 ∧ verseTotal .Hebrew v2_266 = 3629 := ⟨rfl, rfl⟩

/-- Ezekiel 41:6 (Pym 92, 6416). -/
def v2_267 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.Tsadi, .Lamed, .Ayin],
    [.Alef, .Lamed],
    [.Tsadi, .Lamed, .Ayin],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Qof, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Lamed, .Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Alef, .Het, .Vav, .Zayin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Alef, .Het, .Vav, .Zayin, .Yod, .MemFinal],
    [.Bet, .Qof, .Yod, .Resh],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v2_267_pair : verseCount .Hebrew v2_267 = 92 ∧ verseTotal .Hebrew v2_267 = 6416 := ⟨rfl, rfl⟩

/-- Ezekiel 41:7 (Pym 104, 5674). -/
def v2_268 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Bet, .He],
    [.Vav, .Nun, .Samekh, .Bet, .He],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Samekh, .Bet],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Resh, .Het, .Bet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Kaf, .NunFinal],
    [.He, .Tav, .Het, .Tav, .Vav, .Nun, .He],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .Nun, .He],
    [.Lamed, .Tav, .Yod, .Kaf, .Vav, .Nun, .He]
  ]
theorem v2_268_pair : verseCount .Hebrew v2_268 = 104 ∧ verseTotal .Hebrew v2_268 = 5674 := ⟨rfl, rfl⟩

/-- Ezekiel 41:8 (Pym 51, 3767). -/
def v2_269 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Gimel, .Bet, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Mem, .Yod, .Samekh, .Dalet, .Vav, .Tav],
    [.He, .Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.Mem, .Lamed, .Vav],
    [.He, .Qof, .Nun, .He],
    [.Shin, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Alef, .Tsadi, .Yod, .Lamed, .He]
  ]
theorem v2_269_pair : verseCount .Hebrew v2_269 = 51 ∧ verseTotal .Hebrew v2_269 = 3767 := ⟨rfl, rfl⟩

/-- Ezekiel 41:9 (Pym 49, 4737). -/
def v2_270 : VerseOf .Hebrew := [
    [.Resh, .Het, .Bet],
    [.He, .Qof, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Tsadi, .Lamed, .Ayin],
    [.Alef, .Lamed],
    [.He, .Het, .Vav, .TsadiFinal],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Mem, .Nun, .Het],
    [.Bet, .Yod, .Tav],
    [.Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Yod, .Tav]
  ]
theorem v2_270_pair : verseCount .Hebrew v2_270 = 49 ∧ verseTotal .Hebrew v2_270 = 4737 := ⟨rfl, rfl⟩

/-- Ezekiel 41:10 (Pym 37, 2369). -/
def v2_271 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_271_pair : verseCount .Hebrew v2_271 = 37 ∧ verseTotal .Hebrew v2_271 = 2369 := ⟨rfl, rfl⟩

/-- Ezekiel 41:11 (Pym 65, 4008). -/
def v2_272 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Tav, .Het],
    [.He, .Tsadi, .Lamed, .Ayin],
    [.Lamed, .Mem, .Nun, .Het],
    [.Pe, .Tav, .Het],
    [.Alef, .Het, .Dalet],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Pe, .Tav, .Het],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Dalet, .Resh, .Vav, .MemFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Mem, .Nun, .Het],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_272_pair : verseCount .Hebrew v2_272 = 65 ∧ verseTotal .Hebrew v2_272 = 4008 := ⟨rfl, rfl⟩

/-- Ezekiel 41:12 (Pym 79, 5138). -/
def v2_273 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Nun, .Yod, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Gimel, .Zayin, .Resh, .He],
    [.Pe, .Alef, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Yod, .MemFinal],
    [.Resh, .Het, .Bet],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Qof, .Yod, .Resh],
    [.He, .Bet, .Nun, .Yod, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Alef, .Resh, .Kaf, .Vav],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Mem, .He]
  ]
theorem v2_273_pair : verseCount .Hebrew v2_273 = 79 ∧ verseTotal .Hebrew v2_273 = 5138 := ⟨rfl, rfl⟩

/-- Ezekiel 41:13 (Pym 48, 2539). -/
def v2_274 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Dalet, .Dalet],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Resh, .KafFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He],
    [.Vav, .He, .Gimel, .Zayin, .Resh, .He],
    [.Vav, .He, .Bet, .Nun, .Yod, .He],
    [.Vav, .Qof, .Yod, .Resh, .Vav, .Tav, .Yod, .He],
    [.Alef, .Resh, .KafFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He]
  ]
theorem v2_274_pair : verseCount .Hebrew v2_274 = 48 ∧ verseTotal .Hebrew v2_274 = 2539 := ⟨rfl, rfl⟩

/-- Ezekiel 41:14 (Pym 28, 1275). -/
def v2_275 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Bet],
    [.Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Gimel, .Zayin, .Resh, .He],
    [.Lamed, .Qof, .Dalet, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He]
  ]
theorem v2_275_pair : verseCount .Hebrew v2_275 = 28 ∧ verseTotal .Hebrew v2_275 = 1275 := ⟨rfl, rfl⟩

/-- Ezekiel 41:15 (Pym 74, 3148). -/
def v2_276 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Dalet, .Dalet],
    [.Alef, .Resh, .KafFinal],
    [.He, .Bet, .Nun, .Yod, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Gimel, .Zayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Resh, .Yod, .He],
    [.Vav, .Alef, .Tav, .Vav, .Qof, .Yod, .He, .Alef],
    [.Mem, .Pe, .Vav],
    [.Vav, .Mem, .Pe, .Vav],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He],
    [.Vav, .He, .He, .Yod, .Kaf, .Lamed],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Vav, .Alef, .Lamed, .Mem, .Yod],
    [.He, .Het, .Tsadi, .Resh]
  ]
theorem v2_276_pair : verseCount .Hebrew v2_276 = 74 ∧ verseTotal .Hebrew v2_276 = 3148 := ⟨rfl, rfl⟩

/-- Ezekiel 41:16 (Pym 82, 5371). -/
def v2_277 : VerseOf .Hebrew := [
    [.He, .Samekh, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Lamed, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Tet, .Mem, .Vav, .Tav],
    [.Vav, .He, .Alef, .Tav, .Yod, .Qof, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Shin, .Lamed, .Shin, .Tav, .MemFinal],
    [.Nun, .Gimel, .Dalet],
    [.He, .Samekh, .PeFinal],
    [.Shin, .Het, .Yod, .PeFinal],
    [.Ayin, .TsadiFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Dalet],
    [.He, .Het, .Lamed, .Nun, .Vav, .Tav],
    [.Vav, .He, .Het, .Lamed, .Nun, .Vav, .Tav],
    [.Mem, .Kaf, .Samekh, .Vav, .Tav]
  ]
theorem v2_277_pair : verseCount .Hebrew v2_277 = 82 ∧ verseTotal .Hebrew v2_277 = 5371 := ⟨rfl, rfl⟩

/-- Ezekiel 41:17 (Pym 61, 2929). -/
def v2_278 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.He, .Pe, .Tav, .Het],
    [.Vav, .Ayin, .Dalet],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Vav, .Lamed, .Het, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Qof, .Yod, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Bet, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Vav, .Bet, .Het, .Yod, .Tsadi, .Vav, .NunFinal],
    [.Mem, .Dalet, .Vav, .Tav]
  ]
theorem v2_278_pair : verseCount .Hebrew v2_278 = 61 ∧ verseTotal .Hebrew v2_278 = 2929 := ⟨rfl, rfl⟩

/-- Ezekiel 41:18 (Pym 48, 3409). -/
def v2_279 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Vav, .Yod],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh, .He],
    [.Bet, .Yod, .NunFinal],
    [.Kaf, .Resh, .Vav, .Bet],
    [.Lamed, .Kaf, .Resh, .Vav, .Bet],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Resh, .Vav, .Bet]
  ]
theorem v2_279_pair : verseCount .Hebrew v2_279 = 48 ∧ verseTotal .Hebrew v2_279 = 3409 := ⟨rfl, rfl⟩

/-- Ezekiel 41:19 (Pym 55, 3293). -/
def v2_280 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Tav, .Mem, .Resh, .He],
    [.Mem, .Pe, .Vav],
    [.Vav, .Pe, .Nun, .Yod],
    [.Kaf, .Pe, .Yod, .Resh],
    [.Alef, .Lamed],
    [.He, .Tav, .Mem, .Resh, .He],
    [.Mem, .Pe, .Vav],
    [.Ayin, .Shin, .Vav, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_280_pair : verseCount .Hebrew v2_280 = 55 ∧ verseTotal .Hebrew v2_280 = 3293 := ⟨rfl, rfl⟩

/-- Ezekiel 41:20 (Pym 42, 2839). -/
def v2_281 : VerseOf .Hebrew := [
    [.Mem, .He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Mem, .Ayin, .Lamed],
    [.He, .Pe, .Tav, .Het],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Vav, .Yod, .MemFinal],
    [.Vav, .Qof, .Yod, .Resh],
    [.He, .He, .Yod, .Kaf, .Lamed]
  ]
theorem v2_281_pair : verseCount .Hebrew v2_281 = 42 ∧ verseTotal .Hebrew v2_281 = 2839 := ⟨rfl, rfl⟩

/-- Ezekiel 41:21 (Pym 32, 1879). -/
def v2_282 : VerseOf .Hebrew := [
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.Resh, .Bet, .Ayin, .He],
    [.Vav, .Pe, .Nun, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.He, .Mem, .Resh, .Alef, .He],
    [.Kaf, .Mem, .Resh, .Alef, .He]
  ]
theorem v2_282_pair : verseCount .Hebrew v2_282 = 32 ∧ verseTotal .Hebrew v2_282 = 1879 := ⟨rfl, rfl⟩

/-- Ezekiel 41:22 (Pym 82, 5999). -/
def v2_283 : VerseOf .Hebrew := [
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Ayin, .TsadiFinal],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Gimel, .Bet, .He],
    [.Vav, .Alef, .Resh, .Kaf, .Vav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Mem, .Qof, .Tsadi, .Ayin, .Vav, .Tav, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Qof, .Yod, .Resh, .Tav, .Yod, .Vav],
    [.Ayin, .TsadiFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Zayin, .He],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_283_pair : verseCount .Hebrew v2_283 = 82 ∧ verseTotal .Hebrew v2_283 = 5999 := ⟨rfl, rfl⟩

/-- Ezekiel 41:23 (Pym 20, 2131). -/
def v2_284 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Lamed, .He, .Yod, .Kaf, .Lamed],
    [.Vav, .Lamed, .Qof, .Dalet, .Shin]
  ]
theorem v2_284_pair : verseCount .Hebrew v2_284 = 20 ∧ verseTotal .Hebrew v2_284 = 2131 := ⟨rfl, rfl⟩

/-- Ezekiel 41:24 (Pym 56, 8388). -/
def v2_285 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Lamed, .Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Vav, .Samekh, .Bet, .Vav, .Tav],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Lamed, .Tav],
    [.Alef, .Het, .Tav],
    [.Vav, .Shin, .Tav, .Yod],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Lamed, .Alef, .Het, .Resh, .Tav]
  ]
theorem v2_285_pair : verseCount .Hebrew v2_285 = 56 ∧ verseTotal .Hebrew v2_285 = 8388 := ⟨rfl, rfl⟩

/-- Ezekiel 41:25 (Pym 70, 4741). -/
def v2_286 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Vav, .Yod, .He],
    [.Alef, .Lamed, .Yod, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav, .Yod, .MemFinal],
    [.Lamed, .Qof, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Ayin, .Bet],
    [.Ayin, .TsadiFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Vav, .Lamed, .MemFinal],
    [.Mem, .He, .Het, .Vav, .TsadiFinal]
  ]
theorem v2_286_pair : verseCount .Hebrew v2_286 = 70 ∧ verseTotal .Hebrew v2_286 = 4741 := ⟨rfl, rfl⟩

/-- Ezekiel 41:26 (Pym 53, 3731). -/
def v2_287 : VerseOf .Hebrew := [
    [.Vav, .Het, .Lamed, .Vav, .Nun, .Yod, .MemFinal],
    [.Alef, .Tet, .Mem, .Vav, .Tav],
    [.Vav, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Mem, .Pe, .Vav],
    [.Vav, .Mem, .Pe, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .Pe, .Vav, .Tav],
    [.He, .Alef, .Vav, .Lamed, .MemFinal],
    [.Vav, .Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Ayin, .Bet, .Yod, .MemFinal]
  ]
theorem v2_287_pair : verseCount .Hebrew v2_287 = 53 ∧ verseTotal .Hebrew v2_287 = 3731 := ⟨rfl, rfl⟩

/-- Ezekiel 42:1 (Pym 75, 3556). -/
def v2_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Lamed, .Shin, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Gimel, .Dalet],
    [.He, .Gimel, .Zayin, .Resh, .He],
    [.Vav, .Alef, .Shin, .Resh],
    [.Nun, .Gimel, .Dalet],
    [.He, .Bet, .Nun, .Yod, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v2_288_pair : verseCount .Hebrew v2_288 = 75 ∧ verseTotal .Hebrew v2_288 = 3556 := ⟨rfl, rfl⟩

/-- Ezekiel 42:2 (Pym 38, 2675). -/
def v2_289 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.He, .Mem, .Alef, .He],
    [.Pe, .Tav, .Het],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .He, .Resh, .Het, .Bet],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v2_289_pair : verseCount .Hebrew v2_289 = 38 ∧ verseTotal .Hebrew v2_289 = 2675 := ⟨rfl, rfl⟩

/-- Ezekiel 42:3 (Pym 63, 5022). -/
def v2_290 : VerseOf .Hebrew := [
    [.Nun, .Gimel, .Dalet],
    [.He, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.Resh, .Tsadi, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Alef, .Tav, .Yod, .Qof],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .Tav, .Yod, .Qof],
    [.Bet, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v2_290_pair : verseCount .Hebrew v2_290 = 63 ∧ verseTotal .Hebrew v2_290 = 5022 := ⟨rfl, rfl⟩

/-- Ezekiel 42:4 (Pym 55, 4369). -/
def v2_291 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Mem, .He, .Lamed, .KafFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet],
    [.Alef, .Lamed],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Pe, .Tav, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v2_291_pair : verseCount .Hebrew v2_291 = 55 ∧ verseTotal .Hebrew v2_291 = 4369 := ⟨rfl, rfl⟩

/-- Ezekiel 42:5 (Pym 56, 5245). -/
def v2_292 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .Nun, .Tav],
    [.Qof, .Tsadi, .Resh, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .He, .Nun, .He],
    [.Mem, .He, .Tav, .Het, .Tav, .Nun, .Vav, .Tav],
    [.Vav, .Mem, .He, .Tav, .Kaf, .Nun, .Vav, .Tav],
    [.Bet, .Nun, .Yod, .NunFinal]
  ]
theorem v2_292_pair : verseCount .Hebrew v2_292 = 56 ∧ verseTotal .Hebrew v2_292 = 5245 := ⟨rfl, rfl⟩

/-- Ezekiel 42:6 (Pym 67, 5276). -/
def v2_293 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Shin, .Lamed, .Shin, .Vav, .Tav],
    [.He, .Nun, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .He, .NunFinal],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.He, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Nun, .Alef, .Tsadi, .Lamed],
    [.Mem, .He, .Tav, .Het, .Tav, .Vav, .Nun, .Vav, .Tav],
    [.Vav, .Mem, .He, .Tav, .Yod, .Kaf, .Nun, .Vav, .Tav],
    [.Mem, .He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_293_pair : verseCount .Hebrew v2_293 = 67 ∧ verseTotal .Hebrew v2_293 = 5276 := ⟨rfl, rfl⟩

/-- Ezekiel 42:7 (Pym 57, 4443). -/
def v2_294 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Dalet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Tsadi, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He]
  ]
theorem v2_294_pair : verseCount .Hebrew v2_294 = 57 ∧ verseTotal .Hebrew v2_294 = 4443 := ⟨rfl, rfl⟩

/-- Ezekiel 42:8 (Pym 52, 2917). -/
def v2_295 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Resh, .KafFinal],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.He, .Het, .Tsadi, .Vav, .Nun, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He]
  ]
theorem v2_295_pair : verseCount .Hebrew v2_295 = 52 ∧ verseTotal .Hebrew v2_295 = 2917 := ⟨rfl, rfl⟩

/-- Ezekiel 42:9 (Pym 44, 2511). -/
def v2_296 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav, .Het, .Tav, .He],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.He, .Mem, .Bet, .Vav, .Alef],
    [.Mem, .He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Bet, .Alef, .Vav],
    [.Lamed, .He, .Nun, .He],
    [.Mem, .He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Tsadi, .Nun, .He]
  ]
theorem v2_296_pair : verseCount .Hebrew v2_296 = 44 ∧ verseTotal .Hebrew v2_296 = 2511 := ⟨rfl, rfl⟩

/-- Ezekiel 42:10 (Pym 45, 2546). -/
def v2_297 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Het, .Bet],
    [.Gimel, .Dalet, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Gimel, .Zayin, .Resh, .He],
    [.Vav, .Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Bet, .Nun, .Yod, .NunFinal],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav]
  ]
theorem v2_297_pair : verseCount .Hebrew v2_297 = 45 ∧ verseTotal .Hebrew v2_297 = 2546 := ⟨rfl, rfl⟩

/-- Ezekiel 42:11 (Pym 70, 4406). -/
def v2_298 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Kaf, .Alef, .Resh, .Kaf, .NunFinal],
    [.Kaf, .NunFinal],
    [.Resh, .Het, .Bet, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Vav, .Tsadi, .Alef, .Yod, .He, .NunFinal],
    [.Vav, .Kaf, .Mem, .Shin, .Pe, .Tet, .Yod, .He, .NunFinal],
    [.Vav, .Kaf, .Pe, .Tav, .Het, .Yod, .He, .NunFinal]
  ]
theorem v2_298_pair : verseCount .Hebrew v2_298 = 70 ∧ verseTotal .Hebrew v2_298 = 4406 := ⟨rfl, rfl⟩

/-- Ezekiel 42:12 (Pym 63, 4975). -/
def v2_299 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Tav, .Het, .Yod],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Pe, .Tav, .Het],
    [.Bet, .Resh, .Alef, .Shin],
    [.Dalet, .Resh, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Pe, .Nun, .Yod],
    [.He, .Gimel, .Dalet, .Resh, .Tav],
    [.He, .Gimel, .Yod, .Nun, .He],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Bet, .Vav, .Alef, .NunFinal]
  ]
theorem v2_299_pair : verseCount .Hebrew v2_299 = 63 ∧ verseTotal .Hebrew v2_299 = 4975 := ⟨rfl, rfl⟩

/-- Ezekiel 42:13 (Pym 137, 10056). -/
def v2_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Gimel, .Zayin, .Resh, .He],
    [.He, .Nun, .He],
    [.Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Shin, .Yod],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Yod, .Nun, .Yod, .Het, .Vav],
    [.Qof, .Dalet, .Shin, .Yod],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Nun, .Het, .He],
    [.Vav, .He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .He, .Alef, .Shin, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin]
  ]
theorem v2_300_pair : verseCount .Hebrew v2_300 = 137 ∧ verseTotal .Hebrew v2_300 = 10056 := ⟨rfl, rfl⟩

/-- Ezekiel 42:14 (Pym 96, 5390). -/
def v2_301 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Alef, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .He, .Qof, .Dalet, .Shin],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Vav, .Shin, .MemFinal],
    [.Yod, .Nun, .Yod, .Het, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh, .Tav, .Vav],
    [.Bet, .He, .NunFinal],
    [.Kaf, .Yod],
    [.Qof, .Dalet, .Shin],
    [.He, .Nun, .He],
    [.Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Qof, .Resh, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Ayin, .MemFinal]
  ]
theorem v2_301_pair : verseCount .Hebrew v2_301 = 96 ∧ verseTotal .Hebrew v2_301 = 5390 := ⟨rfl, rfl⟩

/-- Ezekiel 42:15 (Pym 63, 3739). -/
def v2_302 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .He],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Dalet, .Dalet, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_302_pair : verseCount .Hebrew v2_302 = 63 ∧ verseTotal .Hebrew v2_302 = 3739 := ⟨rfl, rfl⟩

/-- Ezekiel 42:16 (Pym 42, 1912). -/
def v2_303 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Dalet],
    [.Resh, .Vav, .Het],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Qof, .Nun, .He],
    [.He, .Mem, .Dalet, .He],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Qof, .Nun, .Yod, .MemFinal],
    [.Bet, .Qof, .Nun, .He],
    [.He, .Mem, .Dalet, .He],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_303_pair : verseCount .Hebrew v2_303 = 42 ∧ verseTotal .Hebrew v2_303 = 1912 := ⟨rfl, rfl⟩

/-- Ezekiel 42:17 (Pym 34, 1773). -/
def v2_304 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Dalet],
    [.Resh, .Vav, .Het],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Qof, .Nun, .Yod, .MemFinal],
    [.Bet, .Qof, .Nun, .He],
    [.He, .Mem, .Dalet, .He],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_304_pair : verseCount .Hebrew v2_304 = 34 ∧ verseTotal .Hebrew v2_304 = 1773 := ⟨rfl, rfl⟩

/-- Ezekiel 42:18 (Pym 32, 2124). -/
def v2_305 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.He, .Dalet, .Resh, .Vav, .MemFinal],
    [.Mem, .Dalet, .Dalet],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Qof, .Nun, .Yod, .MemFinal],
    [.Bet, .Qof, .Nun, .He],
    [.He, .Mem, .Dalet, .He]
  ]
theorem v2_305_pair : verseCount .Hebrew v2_305 = 32 ∧ verseTotal .Hebrew v2_305 = 2124 := ⟨rfl, rfl⟩

/-- Ezekiel 42:19 (Pym 33, 1618). -/
def v2_306 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Bet],
    [.Alef, .Lamed],
    [.Resh, .Vav, .Het],
    [.He, .Yod, .MemFinal],
    [.Mem, .Dalet, .Dalet],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Qof, .Nun, .Yod, .MemFinal],
    [.Bet, .Qof, .Nun, .He],
    [.He, .Mem, .Dalet, .He]
  ]
theorem v2_306_pair : verseCount .Hebrew v2_306 = 33 ∧ verseTotal .Hebrew v2_306 = 1618 := ⟨rfl, rfl⟩

/-- Ezekiel 42:20 (Pym 65, 3867). -/
def v2_307 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Vav, .Het, .Vav, .Tav],
    [.Mem, .Dalet, .Dalet, .Vav],
    [.Het, .Vav, .Mem, .He],
    [.Lamed, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Resh, .Het, .Bet],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Lamed, .He, .Bet, .Dalet, .Yod, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Het, .Lamed]
  ]
theorem v2_307_pair : verseCount .Hebrew v2_307 = 65 ∧ verseTotal .Hebrew v2_307 = 3867 := ⟨rfl, rfl⟩

/-- Ezekiel 43:1 (Pym 30, 2327). -/
def v2_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Kaf, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Shin, .Ayin, .Resh],
    [.Shin, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Pe, .Nun, .He],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_308_pair : verseCount .Hebrew v2_308 = 30 ∧ verseTotal .Hebrew v2_308 = 2327 := ⟨rfl, rfl⟩

/-- Ezekiel 43:2 (Pym 59, 2352). -/
def v2_309 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .Qof, .Vav, .Lamed, .Vav],
    [.Kaf, .Qof, .Vav, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.He, .Alef, .Yod, .Resh, .He],
    [.Mem, .Kaf, .Bet, .Dalet, .Vav]
  ]
theorem v2_309_pair : verseCount .Hebrew v2_309 = 59 ∧ verseTotal .Hebrew v2_309 = 2352 := ⟨rfl, rfl⟩

/-- Ezekiel 43:3 (Pym 82, 7309). -/
def v2_310 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Mem, .Resh, .Alef, .He],
    [.He, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Bet, .Alef, .Yod],
    [.Lamed, .Shin, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Mem, .Resh, .Alef, .Vav, .Tav],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Nun, .He, .Resh],
    [.Kaf, .Bet, .Resh],
    [.Vav, .Alef, .Pe, .Lamed],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod]
  ]
theorem v2_310_pair : verseCount .Hebrew v2_310 = 82 ∧ verseTotal .Hebrew v2_310 = 7309 := ⟨rfl, rfl⟩

/-- Ezekiel 43:4 (Pym 38, 2339). -/
def v2_311 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Pe, .Nun, .Yod, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_311_pair : verseCount .Hebrew v2_311 = 38 ∧ verseTotal .Hebrew v2_311 = 2339 := ⟨rfl, rfl⟩

/-- Ezekiel 43:5 (Pym 47, 2601). -/
def v2_312 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Alef, .Nun, .Yod],
    [.Resh, .Vav, .Het],
    [.Vav, .Tav, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v2_312_pair : verseCount .Hebrew v2_312 = 47 ∧ verseTotal .Hebrew v2_312 = 2601 := ⟨rfl, rfl⟩

/-- Ezekiel 43:6 (Pym 31, 1743). -/
def v2_313 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Mem, .Ayin],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Mem, .He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Yod, .Shin],
    [.He, .Yod, .He],
    [.Ayin, .Mem, .Dalet],
    [.Alef, .Tsadi, .Lamed, .Yod]
  ]
theorem v2_313_pair : verseCount .Hebrew v2_313 = 31 ∧ verseTotal .Hebrew v2_313 = 1743 := ⟨rfl, rfl⟩

/-- Ezekiel 43:7 (Pym 122, 8364). -/
def v2_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Kaf, .Samekh, .Alef, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Kaf, .Pe, .Vav, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Shin, .Kaf, .NunFinal],
    [.Shin, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tet, .Mem, .Alef, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.He, .Mem, .He],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Bet, .Zayin, .Nun, .Vav, .Tav, .MemFinal],
    [.Vav, .Bet, .Pe, .Gimel, .Resh, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Vav, .Tav, .MemFinal]
  ]
theorem v2_314_pair : verseCount .Hebrew v2_314 = 122 ∧ verseTotal .Hebrew v2_314 = 8364 := ⟨rfl, rfl⟩

/-- Ezekiel 43:8 (Pym 82, 6797). -/
def v2_315 : VerseOf .Hebrew := [
    [.Bet, .Tav, .Tav, .MemFinal],
    [.Samekh, .Pe, .MemFinal],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Yod],
    [.Vav, .Mem, .Zayin, .Vav, .Zayin, .Tav, .MemFinal],
    [.Alef, .Tsadi, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Tav, .Yod],
    [.Vav, .He, .Qof, .Yod, .Resh],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Tet, .Mem, .Alef, .Vav],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Pe, .Yod]
  ]
theorem v2_315_pair : verseCount .Hebrew v2_315 = 82 ∧ verseTotal .Hebrew v2_315 = 6797 := ⟨rfl, rfl⟩

/-- Ezekiel 43:9 (Pym 46, 3717). -/
def v2_316 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Yod, .Resh, .Het, .Qof, .Vav],
    [.Alef, .Tav],
    [.Zayin, .Nun, .Vav, .Tav, .MemFinal],
    [.Vav, .Pe, .Gimel, .Resh, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_316_pair : verseCount .Hebrew v2_316 = 46 ∧ verseTotal .Hebrew v2_316 = 3717 := ⟨rfl, rfl⟩

/-- Ezekiel 43:10 (Pym 54, 4767). -/
def v2_317 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Gimel, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Kaf, .Lamed, .Mem, .Vav],
    [.Mem, .Ayin, .Vav, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Dalet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Tav, .Kaf, .Nun, .Yod, .Tav]
  ]
theorem v2_317_pair : verseCount .Hebrew v2_317 = 54 ∧ verseTotal .Hebrew v2_317 = 4767 := ⟨rfl, rfl⟩

/-- Ezekiel 43:11 (Pym 132, 11660). -/
def v2_318 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Nun, .Kaf, .Lamed, .Mem, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Tsadi, .Vav, .Resh, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Tav, .Kaf, .Vav, .Nun, .Tav, .Vav],
    [.Vav, .Mem, .Vav, .Tsadi, .Alef, .Yod, .Vav],
    [.Vav, .Mem, .Vav, .Bet, .Alef, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Qof, .Tav, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Tsadi, .Vav, .Resh, .Tav, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Tav, .Vav, .Resh, .Tav, .Vav],
    [.He, .Vav, .Dalet, .Ayin],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Kaf, .Tav, .Bet],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tsadi, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Qof, .Tav, .Yod, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v2_318_pair : verseCount .Hebrew v2_318 = 132 ∧ verseTotal .Hebrew v2_318 = 11660 := ⟨rfl, rfl⟩

/-- Ezekiel 43:12 (Pym 55, 5630). -/
def v2_319 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Lamed, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v2_319_pair : verseCount .Hebrew v2_319 = 55 ∧ verseTotal .Hebrew v2_319 = 5630 := ⟨rfl, rfl⟩

/-- Ezekiel 43:13 (Pym 76, 3287). -/
def v2_320 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Dalet, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Alef, .Mem, .Vav, .Tav],
    [.Alef, .Mem, .He],
    [.Alef, .Mem, .He],
    [.Vav, .Tet, .Pe, .Het],
    [.Vav, .Het, .Yod, .Qof],
    [.He, .Alef, .Mem, .He],
    [.Vav, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet],
    [.Vav, .Gimel, .Bet, .Vav, .Lamed, .He],
    [.Alef, .Lamed],
    [.Shin, .Pe, .Tav, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Zayin, .Resh, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Zayin, .He],
    [.Gimel, .Bet],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v2_320_pair : verseCount .Hebrew v2_320 = 76 ∧ verseTotal .Hebrew v2_320 = 3287 := ⟨rfl, rfl⟩

/-- Ezekiel 43:14 (Pym 82, 5466). -/
def v2_321 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Het, .Yod, .Qof],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Zayin, .Resh, .He],
    [.He, .Tav, .Het, .Tav, .Vav, .Nun, .He],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Resh, .Het, .Bet],
    [.Alef, .Mem, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Mem, .He, .Ayin, .Zayin, .Resh, .He],
    [.He, .Qof, .Tet, .Nun, .He],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Zayin, .Resh, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Resh, .Het, .Bet],
    [.He, .Alef, .Mem, .He]
  ]
theorem v2_321_pair : verseCount .Hebrew v2_321 = 82 ∧ verseTotal .Hebrew v2_321 = 5466 := ⟨rfl, rfl⟩

/-- Ezekiel 43:15 (Pym 38, 2475). -/
def v2_322 : VerseOf .Hebrew := [
    [.Vav, .He, .He, .Resh, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Mem, .He, .Alef, .Resh, .Alef, .Yod, .Lamed],
    [.Vav, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.He, .Qof, .Resh, .Nun, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin]
  ]
theorem v2_322_pair : verseCount .Hebrew v2_322 = 38 ∧ verseTotal .Hebrew v2_322 = 2475 := ⟨rfl, rfl⟩

/-- Ezekiel 43:16 (Pym 46, 4606). -/
def v2_323 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .Alef, .Yod, .Lamed],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Resh, .KafFinal],
    [.Bet, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Resh, .Het, .Bet],
    [.Resh, .Bet, .Vav, .Ayin],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Resh, .Bet, .Ayin, .Yod, .Vav]
  ]
theorem v2_323_pair : verseCount .Hebrew v2_323 = 46 ∧ verseTotal .Hebrew v2_323 = 4606 := ⟨rfl, rfl⟩

/-- Ezekiel 43:17 (Pym 91, 5641). -/
def v2_324 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Zayin, .Resh, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Resh, .KafFinal],
    [.Bet, .Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Resh, .Het, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Resh, .Bet, .Ayin, .Yod, .He],
    [.Vav, .He, .Gimel, .Bet, .Vav, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Vav, .Tav, .He],
    [.Het, .Tsadi, .Yod],
    [.He, .Alef, .Mem, .He],
    [.Vav, .He, .Het, .Yod, .Qof],
    [.Lamed, .He],
    [.Alef, .Mem, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Mem, .Ayin, .Lamed, .Tav, .He, .Vav],
    [.Pe, .Nun, .Vav, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_324_pair : verseCount .Hebrew v2_324 = 91 ∧ verseTotal .Hebrew v2_324 = 5641 := ⟨rfl, rfl⟩

/-- Ezekiel 43:18 (Pym 73, 3480). -/
def v2_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He],
    [.Het, .Qof, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Ayin, .Shin, .Vav, .Tav, .Vav],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Lamed, .Zayin, .Resh, .Qof],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Dalet, .MemFinal]
  ]
theorem v2_325_pair : verseCount .Hebrew v2_325 = 73 ∧ verseTotal .Hebrew v2_325 = 3480 := ⟨rfl, rfl⟩

/-- Ezekiel 43:19 (Pym 69, 4828). -/
def v2_326 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Resh, .Tav, .Nun, .Yod],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Het, .Tet, .Alef, .Tav]
  ]
theorem v2_326_pair : verseCount .Hebrew v2_326 = 69 ∧ verseTotal .Hebrew v2_326 = 4828 := ⟨rfl, rfl⟩

/-- Ezekiel 43:20 (Pym 70, 5478). -/
def v2_327 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Dalet, .Mem, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Pe, .Nun, .Vav, .Tav],
    [.He, .Ayin, .Zayin, .Resh, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Vav, .Kaf, .Pe, .Resh, .Tav, .He, .Vav]
  ]
theorem v2_327_pair : verseCount .Hebrew v2_327 = 70 ∧ verseTotal .Hebrew v2_327 = 5478 := ⟨rfl, rfl⟩

/-- Ezekiel 43:21 (Pym 38, 3506). -/
def v2_328 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Shin, .Resh, .Pe, .Vav],
    [.Bet, .Mem, .Pe, .Qof, .Dalet],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Qof, .Dalet, .Shin]
  ]
theorem v2_328_pair : verseCount .Hebrew v2_328 = 38 ∧ verseTotal .Hebrew v2_328 = 3506 := ⟨rfl, rfl⟩

/-- Ezekiel 43:22 (Pym 54, 4106). -/
def v2_329 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Het, .Tet, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav],
    [.Bet, .Pe, .Resh]
  ]
theorem v2_329_pair : verseCount .Hebrew v2_329 = 54 ∧ verseTotal .Hebrew v2_329 = 4106 := ⟨rfl, rfl⟩

/-- Ezekiel 43:23 (Pym 40, 3145). -/
def v2_330 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed, .Vav, .Tav, .KafFinal],
    [.Mem, .Het, .Tet, .Alef],
    [.Tav, .Qof, .Resh, .Yod, .Bet],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v2_330_pair : verseCount .Hebrew v2_330 = 40 ∧ verseTotal .Hebrew v2_330 = 3145 := ⟨rfl, rfl⟩

/-- Ezekiel 43:24 (Pym 53, 2414). -/
def v2_331 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Het],
    [.Vav, .He, .Ayin, .Lamed, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_331_pair : verseCount .Hebrew v2_331 = 53 ∧ verseTotal .Hebrew v2_331 = 2414 := ⟨rfl, rfl⟩

/-- Ezekiel 43:25 (Pym 52, 4580). -/
def v2_332 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Het, .Tet, .Alef, .Tav],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Vav, .Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Tav, .Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Ayin, .Shin, .Vav]
  ]
theorem v2_332_pair : verseCount .Hebrew v2_332 = 52 ∧ verseTotal .Hebrew v2_332 = 4580 := ⟨rfl, rfl⟩

/-- Ezekiel 43:26 (Pym 36, 2387). -/
def v2_333 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Kaf, .Pe, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Tet, .He, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Dalet, .Vav]
  ]
theorem v2_333_pair : verseCount .Hebrew v2_333 = 36 ∧ verseTotal .Hebrew v2_333 = 2387 := ⟨rfl, rfl⟩

/-- Ezekiel 43:27 (Pym 88, 4982). -/
def v2_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Vav, .He, .Lamed, .Alef, .He],
    [.Yod, .Ayin, .Shin, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Lamed, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .Kaf, .MemFinal],
    [.Vav, .Resh, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_334_pair : verseCount .Hebrew v2_334 = 88 ∧ verseTotal .Hebrew v2_334 = 4982 := ⟨rfl, rfl⟩

/-- Ezekiel 44:1 (Pym 40, 2722). -/
def v2_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.He, .Het, .Yod, .Tsadi, .Vav, .NunFinal],
    [.He, .Pe, .Nun, .He],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Samekh, .Gimel, .Vav, .Resh]
  ]
theorem v2_335_pair : verseCount .Hebrew v2_335 = 40 ∧ verseTotal .Hebrew v2_335 = 2722 := ⟨rfl, rfl⟩

/-- Ezekiel 44:2 (Pym 71, 3062). -/
def v2_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Ayin, .Resh],
    [.He, .Zayin, .He],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Tav, .Het],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef],
    [.Bet, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Samekh, .Gimel, .Vav, .Resh]
  ]
theorem v2_336_pair : verseCount .Hebrew v2_336 = 71 ∧ verseTotal .Hebrew v2_336 = 3062 := ⟨rfl, rfl⟩

/-- Ezekiel 44:3 (Pym 59, 3127). -/
def v2_337 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Nun, .Shin, .Yod, .Alef],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .Vav],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Alef, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.Yod, .Tsadi, .Alef]
  ]
theorem v2_337_pair : verseCount .Hebrew v2_337 = 59 ∧ verseTotal .Hebrew v2_337 = 3127 := ⟨rfl, rfl⟩

/-- Ezekiel 44:4 (Pym 64, 3232). -/
def v2_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Pe, .Lamed],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod]
  ]
theorem v2_338_pair : verseCount .Hebrew v2_338 = 64 ∧ verseTotal .Hebrew v2_338 = 3232 := ⟨rfl, rfl⟩

/-- Ezekiel 44:5 (Pym 112, 7455). -/
def v2_339 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Alef, .Zayin, .Nun, .Yod, .KafFinal],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Qof, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Tav, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .Shin, .Mem, .Tav],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .Mem, .Bet, .Vav, .Alef],
    [.He, .Bet, .Yod, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Tsadi, .Alef, .Yod],
    [.He, .Mem, .Qof, .Dalet, .Shin]
  ]
theorem v2_339_pair : verseCount .Hebrew v2_339 = 112 ∧ verseTotal .Hebrew v2_339 = 7455 := ⟨rfl, rfl⟩

/-- Ezekiel 44:6 (Pym 58, 4558). -/
def v2_340 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Resh, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_340_pair : verseCount .Hebrew v2_340 = 58 ∧ verseTotal .Hebrew v2_340 = 4558 := ⟨rfl, rfl⟩

/-- Ezekiel 44:7 (Pym 94, 6724). -/
def v2_341 : VerseOf .Hebrew := [
    [.Bet, .He, .Bet, .Yod, .Alef, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Nun, .Kaf, .Resh],
    [.Ayin, .Resh, .Lamed, .Yod],
    [.Lamed, .Bet],
    [.Vav, .Ayin, .Resh, .Lamed, .Yod],
    [.Bet, .Shin, .Resh],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Bet, .Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Lamed, .Het, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Yod],
    [.Bet, .He, .Qof, .Resh, .Yod, .Bet, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Lamed, .Het, .Mem, .Yod],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .MemFinal],
    [.Vav, .Yod, .Pe, .Resh, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_341_pair : verseCount .Hebrew v2_341 = 94 ∧ verseTotal .Hebrew v2_341 = 6724 := ⟨rfl, rfl⟩

/-- Ezekiel 44:8 (Pym 44, 5339). -/
def v2_342 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Vav, .Tav, .Shin, .Yod, .Mem, .Vav, .NunFinal],
    [.Lamed, .Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Yod],
    [.Bet, .Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_342_pair : verseCount .Hebrew v2_342 = 44 ∧ verseTotal .Hebrew v2_342 = 5339 := ⟨rfl, rfl⟩

/-- Ezekiel 44:9 (Pym 68, 4338). -/
def v2_343 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Kaf, .Resh],
    [.Ayin, .Resh, .Lamed],
    [.Lamed, .Bet],
    [.Vav, .Ayin, .Resh, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Kaf, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_343_pair : verseCount .Hebrew v2_343 = 68 ∧ verseTotal .Hebrew v2_343 = 4338 := ⟨rfl, rfl⟩

/-- Ezekiel 44:10 (Pym 60, 4545). -/
def v2_344 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Het, .Qof, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Bet, .Tav, .Ayin, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Ayin, .Vav, .Nun, .MemFinal]
  ]
theorem v2_344_pair : verseCount .Hebrew v2_344 = 60 ∧ verseTotal .Hebrew v2_344 = 4545 := ⟨rfl, rfl⟩

/-- Ezekiel 44:11 (Pym 88, 7739). -/
def v2_345 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Bet, .Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Pe, .Qof, .Dalet, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Mem, .He],
    [.Yod, .Shin, .Het, .Tet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .Bet, .Het],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .He, .Mem, .He],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Resh, .Tav, .MemFinal]
  ]
theorem v2_345_pair : verseCount .Hebrew v2_345 = 88 ∧ verseTotal .Hebrew v2_345 = 7739 := ⟨rfl, rfl⟩

/-- Ezekiel 44:12 (Pym 85, 5671). -/
def v2_346 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Resh, .Tav, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Gimel, .Lamed, .Vav, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Kaf, .Shin, .Vav, .Lamed],
    [.Ayin, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Ayin, .Vav, .Nun, .MemFinal]
  ]
theorem v2_346_pair : verseCount .Hebrew v2_346 = 85 ∧ verseTotal .Hebrew v2_346 = 5671 := ⟨rfl, rfl⟩

/-- Ezekiel 44:13 (Pym 65, 5449). -/
def v2_347 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Shin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .Gimel, .Shin, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Qof, .Dalet, .Shin, .Yod],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Kaf, .Lamed, .Mem, .Tav, .MemFinal],
    [.Vav, .Tav, .Vav, .Ayin, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_347_pair : verseCount .Hebrew v2_347 = 65 ∧ verseTotal .Hebrew v2_347 = 5449 := ⟨rfl, rfl⟩

/-- Ezekiel 44:14 (Pym 43, 4802). -/
def v2_348 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .Vav]
  ]
theorem v2_348_pair : verseCount .Hebrew v2_348 = 43 ∧ verseTotal .Hebrew v2_348 = 4802 := ⟨rfl, rfl⟩

/-- Ezekiel 44:15 (Pym 106, 7356). -/
def v2_349 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Bet, .Tav, .Ayin, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.He, .Mem, .He],
    [.Yod, .Qof, .Resh, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Shin, .Resh, .Tav, .Nun, .Yod],
    [.Vav, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Lamed, .Yod],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_349_pair : verseCount .Hebrew v2_349 = 106 ∧ verseTotal .Hebrew v2_349 = 7356 := ⟨rfl, rfl⟩

/-- Ezekiel 44:16 (Pym 49, 4290). -/
def v2_350 : VerseOf .Hebrew := [
    [.He, .Mem, .He],
    [.Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Dalet, .Shin, .Yod],
    [.Vav, .He, .Mem, .He],
    [.Yod, .Qof, .Resh, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Lamed, .Shin, .Resh, .Tav, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Yod]
  ]
theorem v2_350_pair : verseCount .Hebrew v2_350 = 49 ∧ verseTotal .Hebrew v2_350 = 4290 := ⟨rfl, rfl⟩

/-- Ezekiel 44:17 (Pym 81, 6265). -/
def v2_351 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Bet, .Vav, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Tsadi, .Mem, .Resh],
    [.Bet, .Shin, .Resh, .Tav, .MemFinal],
    [.Bet, .Shin, .Ayin, .Resh, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.Vav, .Bet, .Yod, .Tav, .He]
  ]
theorem v2_351_pair : verseCount .Hebrew v2_351 = 81 ∧ verseTotal .Hebrew v2_351 = 6265 := ⟨rfl, rfl⟩

/-- Ezekiel 44:18 (Pym 53, 3832). -/
def v2_352 : VerseOf .Hebrew := [
    [.Pe, .Alef, .Resh, .Yod],
    [.Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Vav, .Mem, .Kaf, .Nun, .Samekh, .Yod],
    [.Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Gimel, .Resh, .Vav],
    [.Bet, .Yod, .Zayin, .Ayin]
  ]
theorem v2_352_pair : verseCount .Hebrew v2_352 = 53 ∧ verseTotal .Hebrew v2_352 = 3832 := ⟨rfl, rfl⟩

/-- Ezekiel 44:19 (Pym 117, 7538). -/
def v2_353 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Pe, .Shin, .Tet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Mem, .Shin, .Resh, .Tav, .MemFinal],
    [.Bet, .MemFinal],
    [.Vav, .He, .Nun, .Yod, .Het, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Lamed, .Shin, .Kaf, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Lamed, .Bet, .Shin, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Dalet, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Bet, .Gimel, .Dalet, .Yod, .He, .MemFinal]
  ]
theorem v2_353_pair : verseCount .Hebrew v2_353 = 117 ∧ verseTotal .Hebrew v2_353 = 7538 := ⟨rfl, rfl⟩

/-- Ezekiel 44:20 (Pym 40, 2595). -/
def v2_354 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Shin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Lamed, .Het, .Vav],
    [.Vav, .Pe, .Resh, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Lamed, .Het, .Vav],
    [.Kaf, .Samekh, .Vav, .MemFinal],
    [.Yod, .Kaf, .Samekh, .Mem, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v2_354_pair : verseCount .Hebrew v2_354 = 40 ∧ verseTotal .Hebrew v2_354 = 2595 := ⟨rfl, rfl⟩

/-- Ezekiel 44:21 (Pym 33, 1928). -/
def v2_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Kaf, .He, .NunFinal],
    [.Bet, .Bet, .Vav, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav]
  ]
theorem v2_355_pair : verseCount .Hebrew v2_355 = 33 ∧ verseTotal .Hebrew v2_355 = 1928 := ⟨rfl, rfl⟩

/-- Ezekiel 44:22 (Pym 74, 4914). -/
def v2_356 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Gimel, .Resh, .Vav, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Het, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Mem, .Kaf, .He, .NunFinal],
    [.Yod, .Qof, .Het, .Vav]
  ]
theorem v2_356_pair : verseCount .Hebrew v2_356 = 74 ∧ verseTotal .Hebrew v2_356 = 4914 := ⟨rfl, rfl⟩

/-- Ezekiel 44:23 (Pym 36, 1781). -/
def v2_357 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Vav, .Resh, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Het, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Tet, .Mem, .Alef],
    [.Lamed, .Tet, .He, .Vav, .Resh],
    [.Yod, .Vav, .Dalet, .Ayin, .MemFinal]
  ]
theorem v2_357_pair : verseCount .Hebrew v2_357 = 36 ∧ verseTotal .Hebrew v2_357 = 1781 := ⟨rfl, rfl⟩

/-- Ezekiel 44:24 (Pym 72, 6795). -/
def v2_358 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Yod, .Bet],
    [.He, .Mem, .He],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Shin, .Pe, .Tet],
    [.Bet, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Vav, .Shin, .Pe, .Tet, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Het, .Qof, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .Tav, .Yod],
    [.Yod, .Qof, .Dalet, .Shin, .Vav]
  ]
theorem v2_358_pair : verseCount .Hebrew v2_358 = 72 ∧ verseTotal .Hebrew v2_358 = 6795 := ⟨rfl, rfl⟩

/-- Ezekiel 44:25 (Pym 65, 3213). -/
def v2_359 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Mem, .Tav],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Lamed, .Tet, .Mem, .Alef, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef, .Bet],
    [.Vav, .Lamed, .Alef, .MemFinal],
    [.Vav, .Lamed, .Bet, .NunFinal],
    [.Vav, .Lamed, .Bet, .Tav],
    [.Lamed, .Alef, .Het],
    [.Vav, .Lamed, .Alef, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Yod, .Tet, .Mem, .Alef, .Vav]
  ]
theorem v2_359_pair : verseCount .Hebrew v2_359 = 65 ∧ verseTotal .Hebrew v2_359 = 3213 := ⟨rfl, rfl⟩

/-- Ezekiel 44:26 (Pym 25, 2109). -/
def v2_360 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Tet, .He, .Resh, .Tav, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Vav]
  ]
theorem v2_360_pair : verseCount .Hebrew v2_360 = 25 ∧ verseTotal .Hebrew v2_360 = 2109 := ⟨rfl, rfl⟩

/-- Ezekiel 44:27 (Pym 56, 3706). -/
def v2_361 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Yod, .Qof, .Resh, .Yod, .Bet],
    [.Het, .Tet, .Alef, .Tav, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_361_pair : verseCount .Hebrew v2_361 = 56 ∧ verseTotal .Hebrew v2_361 = 3706 := ⟨rfl, rfl⟩

/-- Ezekiel 44:28 (Pym 49, 3262). -/
def v2_362 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Alef, .Nun, .Yod],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Vav, .Alef, .Het, .Zayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Alef, .Het, .Zayin, .Tav, .MemFinal]
  ]
theorem v2_362_pair : verseCount .Hebrew v2_362 = 49 ∧ verseTotal .Hebrew v2_362 = 3262 := ⟨rfl, rfl⟩

/-- Ezekiel 44:29 (Pym 44, 1998). -/
def v2_363 : VerseOf .Hebrew := [
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .He, .Alef, .Shin, .MemFinal],
    [.He, .Mem, .He],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Resh, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Yod, .He]
  ]
theorem v2_363_pair : verseCount .Hebrew v2_363 = 44 ∧ verseTotal .Hebrew v2_363 = 1998 := ⟨rfl, rfl⟩

/-- Ezekiel 44:30 (Pym 84, 7281). -/
def v2_364 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Tav, .Resh, .Vav, .Mem, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Vav, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Ayin, .Resh, .Samekh, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.Lamed, .He, .Nun, .Yod, .Het],
    [.Bet, .Resh, .Kaf, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v2_364_pair : verseCount .Hebrew v2_364 = 84 ∧ verseTotal .Hebrew v2_364 = 7281 := ⟨rfl, rfl⟩

/-- Ezekiel 44:31 (Pym 38, 1069). -/
def v2_365 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Nun, .Bet, .Lamed, .He],
    [.Vav, .Tet, .Resh, .Pe, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Bet, .He, .Mem, .He],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v2_365_pair : verseCount .Hebrew v2_365 = 38 ∧ verseTotal .Hebrew v2_365 = 1069 := ⟨rfl, rfl⟩

/-- Ezekiel 45:1 (Pym 91, 6160). -/
def v2_366 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Pe, .Yod, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Qof, .Dalet, .Shin],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .He],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_366_pair : verseCount .Hebrew v2_366 = 91 ∧ verseTotal .Hebrew v2_366 = 6160 := ⟨rfl, rfl⟩

/-- Ezekiel 45:2 (Pym 55, 3603). -/
def v2_367 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod, .He],
    [.Mem, .Zayin, .He],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Bet, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Mem, .Resh, .Bet, .Ayin],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Mem, .Gimel, .Resh, .Shin],
    [.Lamed, .Vav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v2_367_pair : verseCount .Hebrew v2_367 = 55 ∧ verseTotal .Hebrew v2_367 = 3603 := ⟨rfl, rfl⟩

/-- Ezekiel 45:3 (Pym 63, 5017). -/
def v2_368 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Mem, .Dalet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Tav, .Mem, .Vav, .Dalet],
    [.Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Resh, .Het, .Bet],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Vav],
    [.Yod, .He, .Yod, .He],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_368_pair : verseCount .Hebrew v2_368 = 63 ∧ verseTotal .Hebrew v2_368 = 5017 := ⟨rfl, rfl⟩

/-- Ezekiel 45:4 (Pym 74, 5793). -/
def v2_369 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Shin],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod],
    [.He, .Mem, .Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.He, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Dalet, .Shin],
    [.Lamed, .Mem, .Qof, .Dalet, .Shin]
  ]
theorem v2_369_pair : verseCount .Hebrew v2_369 = 74 ∧ verseTotal .Hebrew v2_369 = 5793 := ⟨rfl, rfl⟩

/-- Ezekiel 45:5 (Pym 65, 5673). -/
def v2_370 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Resh, .Het, .Bet],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Het, .Zayin, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Kaf, .Tav]
  ]
theorem v2_370_pair : verseCount .Hebrew v2_370 = 65 ∧ verseTotal .Hebrew v2_370 = 5673 := ⟨rfl, rfl⟩

/-- Ezekiel 45:6 (Pym 70, 7057). -/
def v2_371 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Zayin, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Tav, .Tav, .Nun, .Vav],
    [.Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Resh, .Het, .Bet],
    [.Vav, .Alef, .Resh, .KafFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Yod, .He]
  ]
theorem v2_371_pair : verseCount .Hebrew v2_371 = 70 ∧ verseTotal .Hebrew v2_371 = 7057 := ⟨rfl, rfl⟩

/-- Ezekiel 45:7 (Pym 120, 8035). -/
def v2_372 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Nun, .Shin, .Yod, .Alef],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Lamed, .Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Lamed, .Alef, .Het, .Zayin, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .Het, .Zayin, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Pe, .Alef, .Tav],
    [.Yod, .MemFinal],
    [.Yod, .Mem, .He],
    [.Vav, .Mem, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Qof, .Dalet, .Yod, .Mem, .He],
    [.Vav, .Alef, .Resh, .KafFinal],
    [.Lamed, .Ayin, .Mem, .Vav, .Tav],
    [.Alef, .Het, .Dalet],
    [.He, .Het, .Lamed, .Qof, .Yod, .MemFinal],
    [.Mem, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Qof, .Dalet, .Yod, .Mem, .He]
  ]
theorem v2_372_pair : verseCount .Hebrew v2_372 = 120 ∧ verseTotal .Hebrew v2_372 = 8035 := ⟨rfl, rfl⟩

/-- Ezekiel 45:8 (Pym 66, 4209). -/
def v2_373 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Het, .Zayin, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .He, .MemFinal]
  ]
theorem v2_373_pair : verseCount .Hebrew v2_373 = 66 ∧ verseTotal .Hebrew v2_373 = 4209 := ⟨rfl, rfl⟩

/-- Ezekiel 45:9 (Pym 81, 4952). -/
def v2_374 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Mem, .Samekh],
    [.Vav, .Shin, .Dalet],
    [.He, .Samekh, .Yod, .Resh, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Ayin, .Shin, .Vav],
    [.He, .Resh, .Yod, .Mem, .Vav],
    [.Gimel, .Resh, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_374_pair : verseCount .Hebrew v2_374 = 81 ∧ verseTotal .Hebrew v2_374 = 4952 := ⟨rfl, rfl⟩

/-- Ezekiel 45:10 (Pym 28, 1710). -/
def v2_375 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Zayin, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Alef, .Yod, .Pe, .Tav],
    [.Tsadi, .Dalet, .Qof],
    [.Vav, .Bet, .Tav],
    [.Tsadi, .Dalet, .Qof],
    [.Yod, .He, .Yod],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_375_pair : verseCount .Hebrew v2_375 = 28 ∧ verseTotal .Hebrew v2_375 = 1710 := ⟨rfl, rfl⟩

/-- Ezekiel 45:11 (Pym 65, 5598). -/
def v2_376 : VerseOf .Hebrew := [
    [.He, .Alef, .Yod, .Pe, .He],
    [.Vav, .He, .Bet, .Tav],
    [.Tav, .Kaf, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Resh],
    [.He, .Het, .Mem, .Resh],
    [.He, .Bet, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Resh, .Tav],
    [.He, .Het, .Mem, .Resh],
    [.He, .Alef, .Yod, .Pe, .He],
    [.Alef, .Lamed],
    [.He, .Het, .Mem, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Tav, .Kaf, .Nun, .Tav, .Vav]
  ]
theorem v2_376_pair : verseCount .Hebrew v2_376 = 65 ∧ verseTotal .Hebrew v2_376 = 5598 := ⟨rfl, rfl⟩

/-- Ezekiel 45:12 (Pym 61, 5412). -/
def v2_377 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Qof, .Lamed],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Resh, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Shin, .Qof, .Lamed],
    [.He, .Mem, .Nun, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_377_pair : verseCount .Hebrew v2_377 = 61 ∧ verseTotal .Hebrew v2_377 = 5412 := ⟨rfl, rfl⟩

/-- Ezekiel 45:13 (Pym 56, 5762). -/
def v2_378 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Yod, .Mem, .Vav],
    [.Shin, .Shin, .Yod, .Tav],
    [.He, .Alef, .Yod, .Pe, .He],
    [.Mem, .Het, .Mem, .Resh],
    [.He, .Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .Yod, .Tav, .MemFinal],
    [.He, .Alef, .Yod, .Pe, .He],
    [.Mem, .Het, .Mem, .Resh],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v2_378_pair : verseCount .Hebrew v2_378 = 56 ∧ verseTotal .Hebrew v2_378 = 5762 := ⟨rfl, rfl⟩

/-- Ezekiel 45:14 (Pym 52, 6023). -/
def v2_379 : VerseOf .Hebrew := [
    [.Vav, .Het, .Qof],
    [.He, .Shin, .Mem, .NunFinal],
    [.He, .Bet, .Tav],
    [.He, .Shin, .Mem, .NunFinal],
    [.Mem, .Ayin, .Shin, .Resh],
    [.He, .Bet, .Tav],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Resh],
    [.Ayin, .Shin, .Resh, .Tav],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Het, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Resh, .Tav],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Het, .Mem, .Resh]
  ]
theorem v2_379_pair : verseCount .Hebrew v2_379 = 52 ∧ verseTotal .Hebrew v2_379 = 6023 := ⟨rfl, rfl⟩

/-- Ezekiel 45:15 (Pym 68, 3971). -/
def v2_380 : VerseOf .Hebrew := [
    [.Vav, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Mem, .Mem, .Shin, .Qof, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .Lamed, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_380_pair : verseCount .Hebrew v2_380 = 68 ∧ verseTotal .Hebrew v2_380 = 3971 := ⟨rfl, rfl⟩

/-- Ezekiel 45:16 (Pym 36, 2526). -/
def v2_381 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Nun, .Shin, .Yod, .Alef],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_381_pair : verseCount .Hebrew v2_381 = 36 ∧ verseTotal .Hebrew v2_381 = 2526 := ⟨rfl, rfl⟩

/-- Ezekiel 45:17 (Pym 118, 8408). -/
def v2_382 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Yod, .He, .Yod, .He],
    [.He, .Ayin, .Vav, .Lamed, .Vav, .Tav],
    [.Vav, .He, .Mem, .Nun, .Het, .He],
    [.Vav, .He, .Nun, .Samekh, .KafFinal],
    [.Bet, .Het, .Gimel, .Yod, .MemFinal],
    [.Vav, .Bet, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Shin, .Bet, .Tav, .Vav, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Pe, .Resh],
    [.Bet, .Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_382_pair : verseCount .Hebrew v2_382 = 118 ∧ verseTotal .Hebrew v2_382 = 8408 := ⟨rfl, rfl⟩

/-- Ezekiel 45:18 (Pym 53, 4179). -/
def v2_383 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Tav, .Qof, .Het],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Dalet, .Shin]
  ]
theorem v2_383_pair : verseCount .Hebrew v2_383 = 53 ∧ verseTotal .Hebrew v2_383 = 4179 := ⟨rfl, rfl⟩

/-- Ezekiel 45:19 (Pym 74, 5399). -/
def v2_384 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .MemFinal],
    [.He, .Het, .Tet, .Alef, .Tav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Pe, .Nun, .Vav, .Tav],
    [.He, .Ayin, .Zayin, .Resh, .He],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav]
  ]
theorem v2_384_pair : verseCount .Hebrew v2_384 = 74 ∧ verseTotal .Hebrew v2_384 = 5399 := ⟨rfl, rfl⟩

/-- Ezekiel 45:20 (Pym 40, 4303). -/
def v2_385 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Shin, .Bet, .Ayin, .He],
    [.Bet, .Het, .Dalet, .Shin],
    [.Mem, .Alef, .Yod, .Shin],
    [.Shin, .Gimel, .He],
    [.Vav, .Mem, .Pe, .Tav, .Yod],
    [.Vav, .Kaf, .Pe, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v2_385_pair : verseCount .Hebrew v2_385 = 40 ∧ verseTotal .Hebrew v2_385 = 4303 := ⟨rfl, rfl⟩

/-- Ezekiel 45:21 (Pym 52, 3566). -/
def v2_386 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Pe, .Samekh, .Het],
    [.Het, .Gimel],
    [.Shin, .Bet, .Ayin, .Vav, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v2_386_pair : verseCount .Hebrew v2_386 = 52 ∧ verseTotal .Hebrew v2_386 = 3566 := ⟨rfl, rfl⟩

/-- Ezekiel 45:22 (Pym 39, 2140). -/
def v2_387 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Ayin, .Dalet, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Resh],
    [.Het, .Tet, .Alef, .Tav]
  ]
theorem v2_387_pair : verseCount .Hebrew v2_387 = 39 ∧ verseTotal .Hebrew v2_387 = 2140 := ⟨rfl, rfl⟩

/-- Ezekiel 45:23 (Pym 77, 6087). -/
def v2_388 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod],
    [.He, .Het, .Gimel],
    [.Yod, .Ayin, .Shin, .He],
    [.Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal]
  ]
theorem v2_388_pair : verseCount .Hebrew v2_388 = 77 ∧ verseTotal .Hebrew v2_388 = 6087 := ⟨rfl, rfl⟩

/-- Ezekiel 45:24 (Pym 37, 1660). -/
def v2_389 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Alef, .Yod, .Pe, .He],
    [.Lamed, .Pe, .Resh],
    [.Vav, .Alef, .Yod, .Pe, .He],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.Yod, .Ayin, .Shin, .He],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.He, .Yod, .NunFinal],
    [.Lamed, .Alef, .Yod, .Pe, .He]
  ]
theorem v2_389_pair : verseCount .Hebrew v2_389 = 37 ∧ verseTotal .Hebrew v2_389 = 1660 := ⟨rfl, rfl⟩

/-- Ezekiel 45:25 (Pym 61, 4156). -/
def v2_390 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Het, .Gimel],
    [.Yod, .Ayin, .Shin, .He],
    [.Kaf, .Alef, .Lamed, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Het, .Tet, .Alef, .Tav],
    [.Kaf, .Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Mem, .Nun, .Het, .He],
    [.Vav, .Kaf, .Shin, .Mem, .NunFinal]
  ]
theorem v2_390_pair : verseCount .Hebrew v2_390 = 61 ∧ verseTotal .Hebrew v2_390 = 4156 := ⟨rfl, rfl⟩

/-- Ezekiel 46:1 (Pym 80, 6046). -/
def v2_391 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.He, .Pe, .Nun, .He],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Yod, .Pe, .Tav, .Het],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Dalet, .Shin],
    [.Yod, .Pe, .Tav, .Het]
  ]
theorem v2_391_pair : verseCount .Hebrew v2_391 = 80 ∧ verseTotal .Hebrew v2_391 = 6046 := ⟨rfl, rfl⟩

/-- Ezekiel 46:2 (Pym 101, 8186). -/
def v2_392 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Ayin, .Shin, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Lamed, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .Vav],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .He],
    [.Ayin, .Lamed],
    [.Mem, .Pe, .Tav, .NunFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .He, .Shin, .Ayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Gimel, .Resh],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v2_392_pair : verseCount .Hebrew v2_392 = 101 ∧ verseTotal .Hebrew v2_392 = 8186 := ⟨rfl, rfl⟩

/-- Ezekiel 46:3 (Pym 45, 3893). -/
def v2_393 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Shin, .Bet, .Tav, .Vav, .Tav],
    [.Vav, .Bet, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_393_pair : verseCount .Hebrew v2_393 = 45 ∧ verseTotal .Hebrew v2_393 = 3893 := ⟨rfl, rfl⟩

/-- Ezekiel 46:4 (Pym 51, 4160). -/
def v2_394 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Bet],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Shin, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v2_394_pair : verseCount .Hebrew v2_394 = 51 ∧ verseTotal .Hebrew v2_394 = 4160 := ⟨rfl, rfl⟩

/-- Ezekiel 46:5 (Pym 42, 2234). -/
def v2_395 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Alef, .Yod, .Pe, .He],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Mem, .Tav, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.He, .Yod, .NunFinal],
    [.Lamed, .Alef, .Yod, .Pe, .He]
  ]
theorem v2_395_pair : verseCount .Hebrew v2_395 = 42 ∧ verseTotal .Hebrew v2_395 = 2234 := ⟨rfl, rfl⟩

/-- Ezekiel 46:6 (Pym 42, 3521). -/
def v2_396 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Het, .Dalet, .Shin],
    [.Pe, .Resh],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Vav, .Shin, .Shin, .Tav],
    [.Kaf, .Bet, .Shin, .MemFinal],
    [.Vav, .Alef, .Yod, .Lamed],
    [.Tav, .Mem, .Yod, .Mem, .MemFinal],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v2_396_pair : verseCount .Hebrew v2_396 = 42 ∧ verseTotal .Hebrew v2_396 = 3521 := ⟨rfl, rfl⟩

/-- Ezekiel 46:7 (Pym 55, 3322). -/
def v2_397 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Pe, .He],
    [.Lamed, .Pe, .Resh],
    [.Vav, .Alef, .Yod, .Pe, .He],
    [.Lamed, .Alef, .Yod, .Lamed],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.He, .Yod, .NunFinal],
    [.Lamed, .Alef, .Yod, .Pe, .He]
  ]
theorem v2_397_pair : verseCount .Hebrew v2_397 = 55 ∧ verseTotal .Hebrew v2_397 = 3322 := ⟨rfl, rfl⟩

/-- Ezekiel 46:8 (Pym 34, 1617). -/
def v2_398 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Vav, .Alef],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Bet, .Dalet, .Resh, .Kaf, .Vav],
    [.Yod, .Tsadi, .Alef]
  ]
theorem v2_398_pair : verseCount .Hebrew v2_398 = 34 ∧ verseTotal .Hebrew v2_398 = 1617 := ⟨rfl, rfl⟩

/-- Ezekiel 46:9 (Pym 115, 7788). -/
def v2_399 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Vav, .Alef],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.He, .Bet, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Yod, .Tsadi, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.Nun, .Gimel, .Bet],
    [.Vav, .He, .Bet, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.Nun, .Gimel, .Bet],
    [.Yod, .Tsadi, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Het, .Vav],
    [.Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v2_399_pair : verseCount .Hebrew v2_399 = 115 ∧ verseTotal .Hebrew v2_399 = 7788 := ⟨rfl, rfl⟩
