/-!
# The Tapestry — Tanakh 36-Ezra, part 1 of 1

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


/-- Ezra 1:1 (Pym 90, 6904). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Lamed, .Kaf, .Lamed, .Vav, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Pe, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Kaf, .Resh, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Mem, .Kaf, .Tav, .Bet],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 90 ∧ verseTotal .Hebrew v0_0 = 6904 := ⟨rfl, rfl⟩

/-- Ezra 1:2 (Pym 80, 5474). -/
def v0_1 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Kaf, .Resh, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 80 ∧ verseTotal .Hebrew v0_1 = 5474 := ⟨rfl, rfl⟩

/-- Ezra 1:3 (Pym 83, 4462). -/
def v0_2 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Yod, .He, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 83 ∧ verseTotal .Hebrew v0_2 = 4462 := ⟨rfl, rfl⟩

/-- Ezra 1:4 (Pym 90, 5850). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Shin, .Alef, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Gimel, .Resh],
    [.Shin, .MemFinal],
    [.Yod, .Nun, .Shin, .Alef, .Vav, .He, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Qof, .Mem, .Vav],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Bet, .Zayin, .He, .Bet],
    [.Vav, .Bet, .Resh, .Kaf, .Vav, .Shin],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Ayin, .MemFinal],
    [.He, .Nun, .Dalet, .Bet, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 90 ∧ verseTotal .Hebrew v0_3 = 5850 := ⟨rfl, rfl⟩

/-- Ezra 1:5 (Pym 88, 5573). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het, .Vav],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 88 ∧ verseTotal .Hebrew v0_4 = 5573 := ⟨rfl, rfl⟩

/-- Ezra 1:6 (Pym 63, 2761). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Het, .Zayin, .Qof, .Vav],
    [.Bet, .Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Bet, .Zayin, .He, .Bet],
    [.Bet, .Resh, .Kaf, .Vav, .Shin],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Vav, .Bet, .Mem, .Gimel, .Dalet, .Nun, .Vav, .Tav],
    [.Lamed, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Tav, .Nun, .Dalet, .Bet]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 63 ∧ verseTotal .Hebrew v0_5 = 2761 := ⟨rfl, rfl⟩

/-- Ezra 1:7 (Pym 63, 4271). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Vav, .Resh, .Shin],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 63 ∧ verseTotal .Hebrew v0_6 = 4271 := ⟨rfl, rfl⟩

/-- Ezra 1:8 (Pym 54, 4238). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Mem, .Tav, .Resh, .Dalet, .Tav],
    [.He, .Gimel, .Zayin, .Bet, .Resh],
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .MemFinal],
    [.Lamed, .Shin, .Shin, .Bet, .Tsadi, .Resh],
    [.He, .Nun, .Shin, .Yod, .Alef],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 54 ∧ verseTotal .Hebrew v0_7 = 4238 := ⟨rfl, rfl⟩

/-- Ezra 1:9 (Pym 51, 3542). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Alef, .Gimel, .Resh, .Tet, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Gimel, .Resh, .Tet, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Het, .Lamed, .Pe, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 51 ∧ verseTotal .Hebrew v0_8 = 3542 := ⟨rfl, rfl⟩

/-- Ezra 1:10 (Pym 51, 3697). -/
def v0_9 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Vav, .Resh, .Yod],
    [.Zayin, .He, .Bet],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Kaf, .Pe, .Vav, .Resh, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .Resh, .He],
    [.Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 51 ∧ verseTotal .Hebrew v0_9 = 3697 := ⟨rfl, rfl⟩

/-- Ezra 1:11 (Pym 68, 4442). -/
def v0_10 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Zayin, .He, .Bet],
    [.Vav, .Lamed, .Kaf, .Samekh, .PeFinal],
    [.Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Kaf, .Lamed],
    [.He, .Ayin, .Lamed, .He],
    [.Shin, .Shin, .Bet, .Tsadi, .Resh],
    [.Ayin, .MemFinal],
    [.He, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Mem, .Bet, .Bet, .Lamed],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 68 ∧ verseTotal .Hebrew v0_10 = 4442 := ⟨rfl, rfl⟩

/-- Ezra 2:1 (Pym 80, 3543). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .He],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Shin, .Bet, .Yod],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Vav, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Ayin, .Yod, .Resh, .Vav]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 80 ∧ verseTotal .Hebrew v0_11 = 3543 := ⟨rfl, rfl⟩

/-- Ezra 2:2 (Pym 71, 5020). -/
def v0_12 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Ayin, .MemFinal],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Nun, .Het, .Mem, .Yod, .He],
    [.Shin, .Resh, .Yod, .He],
    [.Resh, .Ayin, .Lamed, .Yod, .He],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Bet, .Lamed, .Shin, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Resh, .Het, .Vav, .MemFinal],
    [.Bet, .Ayin, .Nun, .He],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 71 ∧ verseTotal .Hebrew v0_12 = 5020 := ⟨rfl, rfl⟩

/-- Ezra 2:3 (Pym 25, 1747). -/
def v0_13 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .Shin],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 25 ∧ verseTotal .Hebrew v0_13 = 1747 := ⟨rfl, rfl⟩

/-- Ezra 2:4 (Pym 25, 2371). -/
def v0_14 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 25 ∧ verseTotal .Hebrew v0_14 = 2371 := ⟨rfl, rfl⟩

/-- Ezra 2:5 (Pym 23, 1871). -/
def v0_15 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Resh, .Het],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 23 ∧ verseTotal .Hebrew v0_15 = 1871 := ⟨rfl, rfl⟩

/-- Ezra 2:6 (Pym 43, 3075). -/
def v0_16 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Pe, .Het, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Mem, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 43 ∧ verseTotal .Hebrew v0_16 = 3075 := ⟨rfl, rfl⟩

/-- Ezra 2:7 (Pym 26, 1496). -/
def v0_17 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 26 ∧ verseTotal .Hebrew v0_17 = 1496 := ⟨rfl, rfl⟩

/-- Ezra 2:8 (Pym 26, 2381). -/
def v0_18 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Zayin, .Tav, .Vav, .Alef],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 26 ∧ verseTotal .Hebrew v0_18 = 2381 := ⟨rfl, rfl⟩

/-- Ezra 2:9 (Pym 18, 1574). -/
def v0_19 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Zayin, .Kaf, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 18 ∧ verseTotal .Hebrew v0_19 = 1574 := ⟨rfl, rfl⟩

/-- Ezra 2:10 (Pym 23, 1900). -/
def v0_20 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 23 ∧ verseTotal .Hebrew v0_20 = 1900 := ⟨rfl, rfl⟩

/-- Ezra 2:11 (Pym 22, 2384). -/
def v0_21 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Bet, .Yod],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 22 ∧ verseTotal .Hebrew v0_21 = 2384 := ⟨rfl, rfl⟩

/-- Ezra 2:12 (Pym 25, 1774). -/
def v0_22 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Gimel, .Dalet],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 25 ∧ verseTotal .Hebrew v0_22 = 1774 := ⟨rfl, rfl⟩

/-- Ezra 2:13 (Pym 23, 2575). -/
def v0_23 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Qof, .MemFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 23 ∧ verseTotal .Hebrew v0_23 = 2575 := ⟨rfl, rfl⟩

/-- Ezra 2:14 (Pym 21, 1253). -/
def v0_24 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 21 ∧ verseTotal .Hebrew v0_24 = 1253 := ⟨rfl, rfl⟩

/-- Ezra 2:15 (Pym 26, 1598). -/
def v0_25 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Dalet, .Yod, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 26 ∧ verseTotal .Hebrew v0_25 = 1598 := ⟨rfl, rfl⟩

/-- Ezra 2:16 (Pym 23, 1663). -/
def v0_26 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Tet, .Resh],
    [.Lamed, .Yod, .Het, .Zayin, .Qof, .Yod, .He],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 23 ∧ verseTotal .Hebrew v0_26 = 1663 := ⟨rfl, rfl⟩

/-- Ezra 2:17 (Pym 23, 2502). -/
def v0_27 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Tsadi, .Yod],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 23 ∧ verseTotal .Hebrew v0_27 = 2502 := ⟨rfl, rfl⟩

/-- Ezra 2:18 (Pym 18, 1305). -/
def v0_28 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Resh, .He],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 18 ∧ verseTotal .Hebrew v0_28 = 1305 := ⟨rfl, rfl⟩

/-- Ezra 2:19 (Pym 21, 2162). -/
def v0_29 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Shin, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 21 ∧ verseTotal .Hebrew v0_29 = 2162 := ⟨rfl, rfl⟩

/-- Ezra 2:20 (Pym 16, 1446). -/
def v0_30 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 16 ∧ verseTotal .Hebrew v0_30 = 1446 := ⟨rfl, rfl⟩

/-- Ezra 2:21 (Pym 22, 1859). -/
def v0_31 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Mem, .Alef, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 22 ∧ verseTotal .Hebrew v0_31 = 1859 := ⟨rfl, rfl⟩

/-- Ezra 2:22 (Pym 17, 1514). -/
def v0_32 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Nun, .Tet, .Pe, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 17 ∧ verseTotal .Hebrew v0_32 = 1514 := ⟨rfl, rfl⟩

/-- Ezra 2:23 (Pym 22, 2354). -/
def v0_33 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .Nun, .Tav, .Vav, .Tav],
    [.Mem, .Alef, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 22 ∧ verseTotal .Hebrew v0_33 = 2354 := ⟨rfl, rfl⟩

/-- Ezra 2:24 (Pym 19, 1314). -/
def v0_34 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 19 ∧ verseTotal .Hebrew v0_34 = 1314 := ⟨rfl, rfl⟩

/-- Ezra 2:25 (Pym 41, 3811). -/
def v0_35 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Qof, .Resh, .Yod, .Tav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Pe, .Yod, .Resh, .He],
    [.Vav, .Bet, .Alef, .Resh, .Vav, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 41 ∧ verseTotal .Hebrew v0_35 = 3811 := ⟨rfl, rfl⟩

/-- Ezra 2:26 (Pym 26, 2079). -/
def v0_36 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.He, .Resh, .Mem, .He],
    [.Vav, .Gimel, .Bet, .Ayin],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Dalet]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 26 ∧ verseTotal .Hebrew v0_36 = 2079 := ⟨rfl, rfl⟩

/-- Ezra 2:27 (Pym 21, 1593). -/
def v0_37 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Kaf, .Mem, .Samekh],
    [.Mem, .Alef, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 21 ∧ verseTotal .Hebrew v0_37 = 1593 := ⟨rfl, rfl⟩

/-- Ezra 2:28 (Pym 28, 2647). -/
def v0_38 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .He, .Ayin, .Yod],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 28 ∧ verseTotal .Hebrew v0_38 = 2647 := ⟨rfl, rfl⟩

/-- Ezra 2:29 (Pym 16, 924). -/
def v0_39 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Bet, .Vav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 16 ∧ verseTotal .Hebrew v0_39 = 924 := ⟨rfl, rfl⟩

/-- Ezra 2:30 (Pym 20, 1472). -/
def v0_40 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Gimel, .Bet, .Yod, .Shin],
    [.Mem, .Alef, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 20 ∧ verseTotal .Hebrew v0_40 = 1472 := ⟨rfl, rfl⟩

/-- Ezra 2:31 (Pym 29, 1705). -/
def v0_41 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 29 ∧ verseTotal .Hebrew v0_41 = 1705 := ⟨rfl, rfl⟩

/-- Ezra 2:32 (Pym 19, 2013). -/
def v0_42 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Resh, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 19 ∧ verseTotal .Hebrew v0_42 = 2013 := ⟨rfl, rfl⟩

/-- Ezra 2:33 (Pym 31, 1989). -/
def v0_43 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Dalet],
    [.Het, .Dalet, .Yod, .Dalet],
    [.Vav, .Alef, .Vav, .Nun, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 31 ∧ verseTotal .Hebrew v0_43 = 1989 := ⟨rfl, rfl⟩

/-- Ezra 2:34 (Pym 25, 2045). -/
def v0_44 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Resh, .Het, .Vav],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 25 ∧ verseTotal .Hebrew v0_44 = 2045 := ⟨rfl, rfl⟩

/-- Ezra 2:35 (Pym 29, 3108). -/
def v0_45 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Samekh, .Nun, .Alef, .He],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 29 ∧ verseTotal .Hebrew v0_45 = 3108 := ⟨rfl, rfl⟩

/-- Ezra 2:36 (Pym 39, 3399). -/
def v0_46 : VerseOf .Hebrew := [
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Yod, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 39 ∧ verseTotal .Hebrew v0_46 = 3399 := ⟨rfl, rfl⟩

/-- Ezra 2:37 (Pym 19, 1218). -/
def v0_47 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 19 ∧ verseTotal .Hebrew v0_47 = 1218 := ⟨rfl, rfl⟩

/-- Ezra 2:38 (Pym 27, 1964). -/
def v0_48 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 27 ∧ verseTotal .Hebrew v0_48 = 1964 := ⟨rfl, rfl⟩

/-- Ezra 2:39 (Pym 17, 1374). -/
def v0_49 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Resh, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 17 ∧ verseTotal .Hebrew v0_49 = 1374 := ⟨rfl, rfl⟩

/-- Ezra 2:40 (Pym 40, 1564). -/
def v0_50 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Qof, .Dalet, .Mem, .Yod, .Alef, .Lamed],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Vav, .Dalet, .Vav, .Yod, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 40 ∧ verseTotal .Hebrew v0_50 = 1564 := ⟨rfl, rfl⟩

/-- Ezra 2:41 (Pym 26, 2065). -/
def v0_51 : VerseOf .Hebrew := [
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.Mem, .Alef, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 26 ∧ verseTotal .Hebrew v0_51 = 2065 := ⟨rfl, rfl⟩

/-- Ezra 2:42 (Pym 67, 3869). -/
def v0_52 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Tet, .Resh],
    [.Bet, .Nun, .Yod],
    [.Tet, .Lamed, .Mem, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Qof, .Vav, .Bet],
    [.Bet, .Nun, .Yod],
    [.Het, .Tet, .Yod, .Tet, .Alef],
    [.Bet, .Nun, .Yod],
    [.Shin, .Bet, .Yod],
    [.He, .Kaf, .Lamed],
    [.Mem, .Alef, .He],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin, .He]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 67 ∧ verseTotal .Hebrew v0_52 = 3869 := ⟨rfl, rfl⟩

/-- Ezra 2:43 (Pym 30, 1742). -/
def v0_53 : VerseOf .Hebrew := [
    [.He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Yod, .Het, .Alef],
    [.Bet, .Nun, .Yod],
    [.Het, .Shin, .Vav, .Pe, .Alef],
    [.Bet, .Nun, .Yod],
    [.Tet, .Bet, .Ayin, .Vav, .Tav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 30 ∧ verseTotal .Hebrew v0_53 = 1742 := ⟨rfl, rfl⟩

/-- Ezra 2:44 (Pym 21, 832). -/
def v0_54 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Qof, .Resh, .Samekh],
    [.Bet, .Nun, .Yod],
    [.Samekh, .Yod, .Ayin, .He, .Alef],
    [.Bet, .Nun, .Yod],
    [.Pe, .Dalet, .Vav, .NunFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 21 ∧ verseTotal .Hebrew v0_54 = 832 := ⟨rfl, rfl⟩

/-- Ezra 2:45 (Pym 21, 469). -/
def v0_55 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Bet, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Het, .Gimel, .Bet, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Qof, .Vav, .Bet]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 21 ∧ verseTotal .Hebrew v0_55 = 469 := ⟨rfl, rfl⟩

/-- Ezra 2:46 (Pym 19, 687). -/
def v0_56 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Gimel, .Bet],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Lamed, .Yod],
    [.Bet, .Nun, .Yod],
    [.Het, .Nun, .NunFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 19 ∧ verseTotal .Hebrew v0_56 = 687 := ⟨rfl, rfl⟩

/-- Ezra 2:47 (Pym 19, 650). -/
def v0_57 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Het, .Resh],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Yod, .He]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 19 ∧ verseTotal .Hebrew v0_57 = 650 := ⟨rfl, rfl⟩

/-- Ezra 2:48 (Pym 21, 747). -/
def v0_58 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Resh, .Tsadi, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Nun, .Qof, .Vav, .Dalet, .Alef],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Zayin, .MemFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 21 ∧ verseTotal .Hebrew v0_58 = 747 := ⟨rfl, rfl⟩

/-- Ezra 2:49 (Pym 18, 484). -/
def v0_59 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Alef],
    [.Bet, .Nun, .Yod],
    [.Pe, .Samekh, .Het],
    [.Bet, .Nun, .Yod],
    [.Bet, .Samekh, .Yod]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 18 ∧ verseTotal .Hebrew v0_59 = 484 := ⟨rfl, rfl⟩

/-- Ezra 2:50 (Pym 25, 772). -/
def v0_60 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Alef, .Samekh, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Mem, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Nun, .Pe, .Yod, .Samekh, .Yod, .MemFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 25 ∧ verseTotal .Hebrew v0_60 = 772 := ⟨rfl, rfl⟩

/-- Ezra 2:51 (Pym 24, 1013). -/
def v0_61 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Qof, .Bet, .Vav, .Qof],
    [.Bet, .Nun, .Yod],
    [.Het, .Qof, .Vav, .Pe, .Alef],
    [.Bet, .Nun, .Yod],
    [.Het, .Resh, .Het, .Vav, .Resh]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 24 ∧ verseTotal .Hebrew v0_61 = 1013 := ⟨rfl, rfl⟩

/-- Ezra 2:52 (Pym 23, 1286). -/
def v0_62 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Tsadi, .Lamed, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Het, .Yod, .Dalet, .Alef],
    [.Bet, .Nun, .Yod],
    [.Het, .Resh, .Shin, .Alef]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 23 ∧ verseTotal .Hebrew v0_62 = 1286 := ⟨rfl, rfl⟩

/-- Ezra 2:53 (Pym 22, 1333). -/
def v0_63 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Bet, .Resh, .Qof, .Vav, .Samekh],
    [.Bet, .Nun, .Yod],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Bet, .Nun, .Yod],
    [.Tav, .Mem, .Het]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 22 ∧ verseTotal .Hebrew v0_63 = 1333 := ⟨rfl, rfl⟩

/-- Ezra 2:54 (Pym 15, 390). -/
def v0_64 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Nun, .Tsadi, .Yod, .Het],
    [.Bet, .Nun, .Yod],
    [.Het, .Tet, .Yod, .Pe, .Alef]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 15 ∧ verseTotal .Hebrew v0_64 = 390 := ⟨rfl, rfl⟩

/-- Ezra 2:55 (Pym 33, 1824). -/
def v0_65 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.Samekh, .Tet, .Yod],
    [.Bet, .Nun, .Yod],
    [.He, .Samekh, .Pe, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .Vav, .Dalet, .Alef]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 33 ∧ verseTotal .Hebrew v0_65 = 1824 := ⟨rfl, rfl⟩

/-- Ezra 2:56 (Pym 21, 698). -/
def v0_66 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Resh, .Qof, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet, .Lamed]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 21 ∧ verseTotal .Hebrew v0_66 = 698 := ⟨rfl, rfl⟩

/-- Ezra 2:57 (Pym 34, 1617). -/
def v0_67 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Het, .Tet, .Yod, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Pe, .Kaf, .Resh, .Tav],
    [.He, .Tsadi, .Bet, .Yod, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Mem, .Yod]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 34 ∧ verseTotal .Hebrew v0_67 = 1617 := ⟨rfl, rfl⟩

/-- Ezra 2:58 (Pym 38, 3447). -/
def v0_68 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 38 ∧ verseTotal .Hebrew v0_68 = 3447 := ⟨rfl, rfl⟩

/-- Ezra 2:59 (Pym 66, 4214). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Tav, .Lamed],
    [.Mem, .Lamed, .Het],
    [.Tav, .Lamed],
    [.Het, .Resh, .Shin, .Alef],
    [.Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Dalet, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Zayin, .Resh, .Ayin, .MemFinal],
    [.Alef, .MemFinal],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .MemFinal]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 66 ∧ verseTotal .Hebrew v0_69 = 4214 := ⟨rfl, rfl⟩

/-- Ezra 2:60 (Pym 39, 2279). -/
def v0_70 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Dalet, .Lamed, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Tet, .Vav, .Bet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Nun, .Qof, .Vav, .Dalet, .Alef],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 39 ∧ verseTotal .Hebrew v0_70 = 2279 := ⟨rfl, rfl⟩

/-- Ezra 2:61 (Pym 68, 3510). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Bet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Qof, .Vav, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Shin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .MemFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 68 ∧ verseTotal .Hebrew v0_71 = 3510 := ⟨rfl, rfl⟩

/-- Ezra 2:62 (Pym 40, 2174). -/
def v0_72 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Qof, .Shin, .Vav],
    [.Kaf, .Tav, .Bet, .MemFinal],
    [.He, .Mem, .Tav, .Yod, .Het, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Vav, .Yod, .Gimel, .Alef, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.He, .Kaf, .He, .Nun, .He]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 40 ∧ verseTotal .Hebrew v0_72 = 2174 := ⟨rfl, rfl⟩

/-- Ezra 2:63 (Pym 54, 4216). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Tav, .Resh, .Shin, .Tav, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Mem, .Dalet],
    [.Kaf, .He, .NunFinal],
    [.Lamed, .Alef, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 54 ∧ verseTotal .Hebrew v0_73 = 4216 := ⟨rfl, rfl⟩

/-- Ezra 2:64 (Pym 34, 2593). -/
def v0_74 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Shin, .Yod, .MemFinal]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 34 ∧ verseTotal .Hebrew v0_74 = 2593 := ⟨rfl, rfl⟩

/-- Ezra 2:65 (Pym 69, 6337). -/
def v0_75 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Mem, .He, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Vav, .Lamed, .He, .MemFinal],
    [.Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Resh, .Resh, .Vav, .Tav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 69 ∧ verseTotal .Hebrew v0_75 = 6337 := ⟨rfl, rfl⟩

/-- Ezra 2:66 (Pym 44, 3803). -/
def v0_76 : VerseOf .Hebrew := [
    [.Samekh, .Vav, .Samekh, .Yod, .He, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Pe, .Resh, .Dalet, .Yod, .He, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 44 ∧ verseTotal .Hebrew v0_76 = 3803 := ⟨rfl, rfl⟩

/-- Ezra 2:67 (Pym 50, 4791). -/
def v0_77 : VerseOf .Hebrew := [
    [.Gimel, .Mem, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Shin, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 50 ∧ verseTotal .Hebrew v0_77 = 4791 := ⟨rfl, rfl⟩

/-- Ezra 2:68 (Pym 64, 3966). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Bet, .Bet, .Vav, .Alef, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Tav, .Nun, .Dalet, .Bet, .Vav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Kaf, .Vav, .Nun, .Vav]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 64 ∧ verseTotal .Hebrew v0_78 = 3966 := ⟨rfl, rfl⟩

/-- Ezra 2:69 (Pym 71, 4994). -/
def v0_79 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Het, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Vav, .Tsadi, .Resh],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Zayin, .He, .Bet],
    [.Dalet, .Resh, .Kaf, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Resh, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Lamed, .PeFinal],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Nun, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Kaf, .Tav, .Nun, .Tav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .He]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 71 ∧ verseTotal .Hebrew v0_79 = 4994 := ⟨rfl, rfl⟩

/-- Ezra 2:70 (Pym 67, 4022). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 67 ∧ verseTotal .Hebrew v0_80 = 4022 := ⟨rfl, rfl⟩

/-- Ezra 3:1 (Pym 52, 2973). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Ayin],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 52 ∧ verseTotal .Hebrew v0_81 = 2973 := ⟨rfl, rfl⟩

/-- Ezra 3:2 (Pym 102, 6552). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Tsadi, .Dalet, .Qof],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 102 ∧ verseTotal .Hebrew v0_82 = 6552 := ⟨rfl, rfl⟩

/-- Ezra 3:3 (Pym 72, 3841). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Yod, .Nun, .Vav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Ayin, .Lamed],
    [.Mem, .Kaf, .Vav, .Nun, .Tav, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Yod, .Mem, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Vav, .Lamed, .Ayin, .Resh, .Bet]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 72 ∧ verseTotal .Hebrew v0_83 = 3841 := ⟨rfl, rfl⟩

/-- Ezra 3:4 (Pym 51, 3520). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Het, .Gimel],
    [.He, .Samekh, .Kaf, .Vav, .Tav],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Vav, .Ayin, .Lamed, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 51 ∧ verseTotal .Hebrew v0_84 = 3520 := ⟨rfl, rfl⟩

/-- Ezra 3:5 (Pym 59, 3087). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Ayin, .Lamed, .Tav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Vav, .Lamed, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Mem, .Tav, .Nun, .Dalet, .Bet],
    [.Nun, .Dalet, .Bet, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 59 ∧ verseTotal .Hebrew v0_85 = 3087 := ⟨rfl, rfl⟩

/-- Ezra 3:6 (Pym 50, 2202). -/
def v0_86 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.He, .Het, .Lamed, .Vav],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Dalet]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 50 ∧ verseTotal .Hebrew v0_86 = 2202 := ⟨rfl, rfl⟩

/-- Ezra 3:7 (Pym 97, 5834). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Het, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Shin, .Tav, .He],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Lamed, .Tsadi, .Dalet, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .MemFinal],
    [.Yod, .Pe, .Vav, .Alef],
    [.Kaf, .Resh, .Shin, .Yod, .Vav, .NunFinal],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 97 ∧ verseTotal .Hebrew v0_87 = 5834 := ⟨rfl, rfl⟩

/-- Ezra 3:8 (Pym 159, 9722). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Bet, .Vav, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.He, .Het, .Lamed, .Vav],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Tsadi, .Dalet, .Qof],
    [.Vav, .Shin, .Alef, .Resh],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .He, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 159 ∧ verseTotal .Hebrew v0_88 = 9722 := ⟨rfl, rfl⟩

/-- Ezra 3:9 (Pym 89, 2654). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Qof, .Dalet, .Mem, .Yod, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Nun, .Dalet, .Dalet],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 89 ∧ verseTotal .Hebrew v0_89 = 2654 := ⟨rfl, rfl⟩

/-- Ezra 3:10 (Pym 92, 4392). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Dalet, .Vav],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .Bet, .Shin, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 92 ∧ verseTotal .Hebrew v0_90 = 4392 := ⟨rfl, rfl⟩

/-- Ezra 3:11 (Pym 86, 3587). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Bet, .He, .Lamed, .Lamed],
    [.Vav, .Bet, .He, .Vav, .Dalet, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Bet, .He, .Lamed, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Vav, .Samekh, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 86 ∧ verseTotal .Hebrew v0_91 = 3587 := ⟨rfl, rfl⟩

/-- Ezra 3:12 (Pym 106, 6424). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Yod, .Samekh, .Dalet, .Vav],
    [.Zayin, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Kaf, .Yod, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Lamed, .He, .Resh, .Yod, .MemFinal],
    [.Qof, .Vav, .Lamed]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 106 ∧ verseTotal .Hebrew v0_92 = 6424 := ⟨rfl, rfl⟩

/-- Ezra 3:13 (Pym 74, 4694). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Kaf, .Yod, .Resh, .Yod, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Tav, .Resh, .Vav, .Ayin, .Tav],
    [.He, .Shin, .Mem, .Het, .He],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Bet, .Kaf, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Resh, .Yod, .Ayin, .Yod, .MemFinal],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .He, .Qof, .Vav, .Lamed],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Resh, .Het, .Vav, .Qof]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 74 ∧ verseTotal .Hebrew v0_93 = 4694 := ⟨rfl, rfl⟩

/-- Ezra 4:1 (Pym 53, 1877). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Tsadi, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Bet, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Kaf, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 53 ∧ verseTotal .Hebrew v0_94 = 1877 := ⟨rfl, rfl⟩

/-- Ezra 4:2 (Pym 99, 4911). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Alef, .Lamed],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Bet, .Nun, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Kaf, .MemFinal],
    [.Nun, .Dalet, .Resh, .Vav, .Shin],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Mem, .Yod, .Mem, .Yod],
    [.Alef, .Samekh, .Resh],
    [.Het, .Dalet, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.He, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Pe, .He]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 99 ∧ verseTotal .Hebrew v0_95 = 4911 := ⟨rfl, rfl⟩

/-- Ezra 4:3 (Pym 111, 6854). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Shin, .Alef, .Resh],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Nun, .Vav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Yod, .Het, .Dalet],
    [.Nun, .Bet, .Nun, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Nun, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 111 ∧ verseTotal .Hebrew v0_96 = 6854 := ⟨rfl, rfl⟩

/-- Ezra 4:4 (Pym 41, 2039). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Pe, .Yod, .MemFinal],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Bet, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 41 ∧ verseTotal .Hebrew v0_97 = 2039 := ⟨rfl, rfl⟩

/-- Ezra 4:5 (Pym 59, 4224). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Kaf, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .He, .Pe, .Resh],
    [.Ayin, .Tsadi, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Vav, .Ayin, .Dalet],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 59 ∧ verseTotal .Hebrew v0_98 = 4224 := ⟨rfl, rfl⟩

/-- Ezra 4:6 (Pym 51, 4503). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Bet, .Tav, .Het, .Lamed, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Kaf, .Tav, .Bet, .Vav],
    [.Shin, .Tet, .Nun, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 51 ∧ verseTotal .Hebrew v0_99 = 4503 := ⟨rfl, rfl⟩

/-- Ezra 4:7 (Pym 84, 10345). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Mem, .Yod],
    [.Alef, .Resh, .Tav, .Het, .Shin, .Shin, .Tav, .Alef],
    [.Kaf, .Tav, .Bet],
    [.Bet, .Shin, .Lamed, .MemFinal],
    [.Mem, .Tav, .Resh, .Dalet, .Tav],
    [.Tet, .Bet, .Alef, .Lamed],
    [.Vav, .Shin, .Alef, .Resh],
    [.Kaf, .Nun, .Vav, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Tav, .Het, .Shin, .Shin, .Tav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Vav, .Kaf, .Tav, .Bet],
    [.He, .Nun, .Shin, .Tav, .Vav, .NunFinal],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Alef, .Resh, .Mem, .Yod, .Tav],
    [.Vav, .Mem, .Tav, .Resh, .Gimel, .MemFinal],
    [.Alef, .Resh, .Mem, .Yod, .Tav]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 84 ∧ verseTotal .Hebrew v0_100 = 10345 := ⟨rfl, rfl⟩

/-- Ezra 4:8 (Pym 55, 4654). -/
def v0_101 : VerseOf .Hebrew := [
    [.Resh, .Het, .Vav, .MemFinal],
    [.Bet, .Ayin, .Lamed],
    [.Tet, .Ayin, .MemFinal],
    [.Vav, .Shin, .Mem, .Shin, .Yod],
    [.Samekh, .Pe, .Resh, .Alef],
    [.Kaf, .Tav, .Bet, .Vav],
    [.Alef, .Gimel, .Resh, .He],
    [.Het, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Resh, .Tav, .Het, .Shin, .Shin, .Tav, .Alef],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Kaf, .Nun, .Mem, .Alef]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 55 ∧ verseTotal .Hebrew v0_101 = 4654 := ⟨rfl, rfl⟩

/-- Ezra 4:9 (Pym 86, 5252). -/
def v0_102 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Resh, .Het, .Vav, .MemFinal],
    [.Bet, .Ayin, .Lamed],
    [.Tet, .Ayin, .MemFinal],
    [.Vav, .Shin, .Mem, .Shin, .Yod],
    [.Samekh, .Pe, .Resh, .Alef],
    [.Vav, .Shin, .Alef, .Resh],
    [.Kaf, .Nun, .Vav, .Tav, .He, .Vav, .NunFinal],
    [.Dalet, .Yod, .Nun, .Yod, .Alef],
    [.Vav, .Alef, .Pe, .Resh, .Samekh, .Tav, .Kaf, .Yod, .Alef],
    [.Tet, .Resh, .Pe, .Lamed, .Yod, .Alef],
    [.Alef, .Pe, .Resh, .Samekh, .Yod, .Alef],
    [.Alef, .Resh, .Kaf, .Vav, .Yod],
    [.Bet, .Bet, .Lamed, .Yod, .Alef],
    [.Shin, .Vav, .Shin, .Nun, .Kaf, .Yod, .Alef],
    [.Dalet, .He, .Vav, .Alef],
    [.Ayin, .Lamed, .Mem, .Yod, .Alef]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 86 ∧ verseTotal .Hebrew v0_102 = 5252 := ⟨rfl, rfl⟩

/-- Ezra 4:10 (Pym 64, 4528). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh],
    [.Alef, .Mem, .Yod, .Alef],
    [.Dalet, .Yod],
    [.He, .Gimel, .Lamed, .Yod],
    [.Alef, .Samekh, .Nun, .Pe, .Resh],
    [.Resh, .Bet, .Alef],
    [.Vav, .Yod, .Qof, .Yod, .Resh, .Alef],
    [.Vav, .He, .Vav, .Tav, .Bet],
    [.He, .Mem, .Vav],
    [.Bet, .Qof, .Resh, .Yod, .He],
    [.Dalet, .Yod],
    [.Shin, .Mem, .Resh, .Yod, .NunFinal],
    [.Vav, .Shin, .Alef, .Resh],
    [.Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Vav, .Kaf, .Ayin, .Nun, .Tav]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 64 ∧ verseTotal .Hebrew v0_103 = 4528 := ⟨rfl, rfl⟩

/-- Ezra 4:11 (Pym 58, 5112). -/
def v0_104 : VerseOf .Hebrew := [
    [.Dalet, .Nun, .He],
    [.Pe, .Resh, .Shin, .Gimel, .NunFinal],
    [.Alef, .Gimel, .Resh, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Het, .Vav],
    [.Ayin, .Lamed, .Vav, .He, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Tav, .Het, .Shin, .Shin, .Tav, .Alef],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Nun, .Shin],
    [.Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Vav, .Kaf, .Ayin, .Nun, .Tav]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 58 ∧ verseTotal .Hebrew v0_104 = 5112 := ⟨rfl, rfl⟩

/-- Ezra 4:12 (Pym 90, 5705). -/
def v0_105 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .Ayin],
    [.Lamed, .He, .Vav, .Alef],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Samekh, .Lamed, .Qof, .Vav],
    [.Mem, .NunFinal],
    [.Lamed, .Vav, .Tav, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Alef],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Qof, .Resh, .Yod, .Tav, .Alef],
    [.Mem, .Resh, .Dalet, .Tav, .Alef],
    [.Vav, .Bet, .Alef, .Yod, .Shin, .Tav, .Alef],
    [.Bet, .Nun, .Yod, .NunFinal],
    [.Vav, .Shin, .Vav, .Resh, .Yod],
    [.Alef, .Shin, .Kaf, .Lamed, .Lamed, .Vav],
    [.Vav, .Alef, .Shin, .Yod, .Alef],
    [.Yod, .Het, .Yod, .Tet, .Vav]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 90 ∧ verseTotal .Hebrew v0_105 = 5705 := ⟨rfl, rfl⟩

/-- Ezra 4:13 (Pym 80, 5451). -/
def v0_106 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .NunFinal],
    [.Yod, .Dalet, .Yod, .Ayin],
    [.Lamed, .He, .Vav, .Alef],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.He, .NunFinal],
    [.Qof, .Resh, .Yod, .Tav, .Alef],
    [.Dalet, .KafFinal],
    [.Tav, .Tav, .Bet, .Nun, .Alef],
    [.Vav, .Shin, .Vav, .Resh, .Yod, .He],
    [.Yod, .Shin, .Tav, .Kaf, .Lamed, .Lamed, .Vav, .NunFinal],
    [.Mem, .Nun, .Dalet, .He],
    [.Bet, .Lamed, .Vav],
    [.Vav, .He, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Tav, .Nun, .Vav, .NunFinal],
    [.Vav, .Alef, .Pe, .Tav, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Tav, .He, .Nun, .Zayin, .Qof]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 80 ∧ verseTotal .Hebrew v0_106 = 5451 := ⟨rfl, rfl⟩

/-- Ezra 4:14 (Pym 68, 2622). -/
def v0_107 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .NunFinal],
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Het],
    [.He, .Yod, .Kaf, .Lamed, .Alef],
    [.Mem, .Lamed, .Het, .Nun, .Alef],
    [.Vav, .Ayin, .Resh, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Yod, .KafFinal],
    [.Lamed, .Nun, .Alef],
    [.Lamed, .Mem, .Het, .Zayin, .Alef],
    [.Ayin, .Lamed],
    [.Dalet, .Nun, .He],
    [.Shin, .Lamed, .Het, .Nun, .Alef],
    [.Vav, .He, .Vav, .Dalet, .Ayin, .Nun, .Alef],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 68 ∧ verseTotal .Hebrew v0_107 = 2622 := ⟨rfl, rfl⟩

/-- Ezra 4:15 (Pym 121, 8769). -/
def v0_108 : VerseOf .Hebrew := [
    [.Dalet, .Yod],
    [.Yod, .Bet, .Qof, .Resh],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Dalet, .Kaf, .Resh, .Nun, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Bet, .He, .Tav, .KafFinal],
    [.Vav, .Tav, .He, .Shin, .Kaf, .Het],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Dalet, .Kaf, .Resh, .Nun, .Yod, .Alef],
    [.Vav, .Tav, .Nun, .Dalet, .Ayin],
    [.Dalet, .Yod],
    [.Qof, .Resh, .Yod, .Tav, .Alef],
    [.Dalet, .KafFinal],
    [.Qof, .Resh, .Yod, .Alef],
    [.Mem, .Resh, .Dalet, .Alef],
    [.Vav, .Mem, .He, .Nun, .Zayin, .Qof, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Vav, .Mem, .Dalet, .Nun, .NunFinal],
    [.Vav, .Alef, .Shin, .Tav, .Dalet, .Vav, .Resh],
    [.Ayin, .Bet, .Dalet, .Yod, .NunFinal],
    [.Bet, .Gimel, .Vav, .He],
    [.Mem, .NunFinal],
    [.Yod, .Vav, .Mem, .Tav],
    [.Ayin, .Lamed, .Mem, .Alef],
    [.Ayin, .Lamed],
    [.Dalet, .Nun, .He],
    [.Qof, .Resh, .Yod, .Tav, .Alef],
    [.Dalet, .KafFinal],
    [.He, .Het, .Resh, .Bet, .Tav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 121 ∧ verseTotal .Hebrew v0_108 = 8769 := ⟨rfl, rfl⟩

/-- Ezra 4:16 (Pym 73, 4841). -/
def v0_109 : VerseOf .Hebrew := [
    [.Mem, .He, .Vav, .Dalet, .Ayin, .Yod, .NunFinal],
    [.Alef, .Nun, .Het, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.He, .NunFinal],
    [.Qof, .Resh, .Yod, .Tav, .Alef],
    [.Dalet, .KafFinal],
    [.Tav, .Tav, .Bet, .Nun, .Alef],
    [.Vav, .Shin, .Vav, .Resh, .Yod, .He],
    [.Yod, .Shin, .Tav, .Kaf, .Lamed, .Lamed, .Vav, .NunFinal],
    [.Lamed, .Qof, .Bet, .Lamed],
    [.Dalet, .Nun, .He],
    [.Het, .Lamed, .Qof],
    [.Bet, .Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .Alef],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Tav, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 73 ∧ verseTotal .Hebrew v0_109 = 4841 := ⟨rfl, rfl⟩

/-- Ezra 4:17 (Pym 75, 6562). -/
def v0_110 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Gimel, .Mem, .Alef],
    [.Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Lamed],
    [.Resh, .Het, .Vav, .MemFinal],
    [.Bet, .Ayin, .Lamed],
    [.Tet, .Ayin, .MemFinal],
    [.Vav, .Shin, .Mem, .Shin, .Yod],
    [.Samekh, .Pe, .Resh, .Alef],
    [.Vav, .Shin, .Alef, .Resh],
    [.Kaf, .Nun, .Vav, .Tav, .He, .Vav, .NunFinal],
    [.Dalet, .Yod],
    [.Yod, .Tav, .Bet, .Yod, .NunFinal],
    [.Bet, .Shin, .Mem, .Resh, .Yod, .NunFinal],
    [.Vav, .Shin, .Alef, .Resh],
    [.Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Shin, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Ayin, .Tav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 75 ∧ verseTotal .Hebrew v0_110 = 6562 := ⟨rfl, rfl⟩

/-- Ezra 4:18 (Pym 30, 2860). -/
def v0_111 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Tav, .Vav, .Nun, .Alef],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Het, .Tav, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Alef],
    [.Mem, .Pe, .Resh, .Shin],
    [.Qof, .Resh, .Yod],
    [.Qof, .Dalet, .Mem, .Yod]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 30 ∧ verseTotal .Hebrew v0_111 = 2860 := ⟨rfl, rfl⟩

/-- Ezra 4:19 (Pym 71, 5406). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Yod],
    [.Shin, .Yod, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Vav, .Bet, .Qof, .Resh, .Vav],
    [.Vav, .He, .Shin, .Kaf, .Het, .Vav],
    [.Dalet, .Yod],
    [.Qof, .Resh, .Yod, .Tav, .Alef],
    [.Dalet, .KafFinal],
    [.Mem, .NunFinal],
    [.Yod, .Vav, .Mem, .Tav],
    [.Ayin, .Lamed, .Mem, .Alef],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Mem, .Tav, .Nun, .Shin, .Alef, .He],
    [.Vav, .Mem, .Resh, .Dalet],
    [.Vav, .Alef, .Shin, .Tav, .Dalet, .Vav, .Resh],
    [.Mem, .Tav, .Ayin, .Bet, .Dalet],
    [.Bet, .He]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 71 ∧ verseTotal .Hebrew v0_112 = 5406 := ⟨rfl, rfl⟩

/-- Ezra 4:20 (Pym 60, 3210). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .NunFinal],
    [.Tav, .Qof, .Yod, .Pe, .Yod, .NunFinal],
    [.He, .Vav, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .Lamed, .Yod, .Tet, .Yod, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Vav, .Mem, .Dalet, .He],
    [.Bet, .Lamed, .Vav],
    [.Vav, .He, .Lamed, .KafFinal],
    [.Mem, .Tav, .Yod, .He, .Bet],
    [.Lamed, .He, .Vav, .NunFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 60 ∧ verseTotal .Hebrew v0_113 = 3210 := ⟨rfl, rfl⟩

/-- Ezra 4:21 (Pym 51, 3623). -/
def v0_114 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .NunFinal],
    [.Shin, .Yod, .Mem, .Vav],
    [.Tet, .Ayin, .MemFinal],
    [.Lamed, .Bet, .Tet, .Lamed, .Alef],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Vav, .Qof, .Resh, .Yod, .Tav, .Alef],
    [.Dalet, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Bet, .Nun, .Alef],
    [.Ayin, .Dalet],
    [.Mem, .Nun, .Yod],
    [.Tet, .Ayin, .Mem, .Alef],
    [.Yod, .Tav, .Shin, .MemFinal]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 51 ∧ verseTotal .Hebrew v0_114 = 3623 := ⟨rfl, rfl⟩

/-- Ezra 4:22 (Pym 45, 2118). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He, .Yod, .Resh, .Yod, .NunFinal],
    [.He, .Vav, .Vav],
    [.Shin, .Lamed, .Vav],
    [.Lamed, .Mem, .Ayin, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.Dalet, .Nun, .He],
    [.Lamed, .Mem, .He],
    [.Yod, .Shin, .Gimel, .Alef],
    [.Het, .Bet, .Lamed, .Alef],
    [.Lamed, .He, .Nun, .Zayin, .Qof, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod, .NunFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 45 ∧ verseTotal .Hebrew v0_115 = 2118 := ⟨rfl, rfl⟩

/-- Ezra 4:23 (Pym 102, 6858). -/
def v0_116 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Mem, .NunFinal],
    [.Dalet, .Yod],
    [.Pe, .Resh, .Shin, .Gimel, .NunFinal],
    [.Nun, .Shin, .Tav, .Vav, .Nun, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Resh, .Tav, .Het, .Shin, .Shin, .Tav, .Alef],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Qof, .Resh, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Resh, .Het, .Vav, .MemFinal],
    [.Vav, .Shin, .Mem, .Shin, .Yod],
    [.Samekh, .Pe, .Resh, .Alef],
    [.Vav, .Kaf, .Nun, .Vav, .Tav, .He, .Vav, .NunFinal],
    [.Alef, .Zayin, .Lamed, .Vav],
    [.Bet, .Bet, .He, .Yod, .Lamed, .Vav],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Alef],
    [.Vav, .Bet, .Tet, .Lamed, .Vav],
    [.He, .Mem, .Vav],
    [.Bet, .Alef, .Dalet, .Resh, .Ayin],
    [.Vav, .Het, .Yod, .Lamed]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 102 ∧ verseTotal .Hebrew v0_116 = 6858 := ⟨rfl, rfl⟩

/-- Ezra 4:24 (Pym 65, 5864). -/
def v0_117 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Bet, .Tet, .Lamed, .Tav],
    [.Ayin, .Bet, .Yod, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Vav, .Tav],
    [.Bet, .Tet, .Lamed, .Alef],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.Tav, .Resh, .Tav, .Yod, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 65 ∧ verseTotal .Hebrew v0_117 = 5864 := ⟨rfl, rfl⟩

/-- Ezra 5:1 (Pym 72, 3028). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Nun, .Bet, .Yod],
    [.Het, .Gimel, .Yod],
    [.Nun, .Bet, .Yod, .Alef, .He],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .Resh],
    [.Ayin, .Dalet, .Vav, .Alef],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .He, .Vav, .Dalet],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .He, .Vav, .NunFinal]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 72 ∧ verseTotal .Hebrew v0_118 = 3028 := ⟨rfl, rfl⟩

/-- Ezra 5:2 (Pym 88, 4555). -/
def v0_119 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Qof, .Mem, .Vav],
    [.Zayin, .Resh, .Bet, .Bet, .Lamed],
    [.Bet, .Resh],
    [.Shin, .Alef, .Lamed, .Tav, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Vav, .Ayin],
    [.Bet, .Resh],
    [.Yod, .Vav, .Tsadi, .Dalet, .Qof],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Lamed, .Mem, .Bet, .Nun, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Mem, .He, .Vav, .NunFinal],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Lamed, .He, .Alef],
    [.Mem, .Samekh, .Ayin, .Dalet, .Yod, .NunFinal],
    [.Lamed, .He, .Vav, .NunFinal]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 88 ∧ verseTotal .Hebrew v0_119 = 4555 := ⟨rfl, rfl⟩

/-- Ezra 5:3 (Pym 93, 6760). -/
def v0_120 : VerseOf .Hebrew := [
    [.Bet, .He],
    [.Zayin, .Mem, .Nun, .Alef],
    [.Alef, .Tav, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .Vav, .NunFinal],
    [.Tav, .Tav, .Nun, .Yod],
    [.Pe, .Het, .Tav],
    [.Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Vav, .Shin, .Tav, .Resh],
    [.Bet, .Vav, .Zayin, .Nun, .Yod],
    [.Vav, .Kaf, .Nun, .Vav, .Tav, .He, .Vav, .NunFinal],
    [.Vav, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav, .Alef],
    [.Dalet, .Nun, .He],
    [.Lamed, .Bet, .Nun, .Alef],
    [.Vav, .Alef, .Shin, .Resh, .Nun, .Alef],
    [.Dalet, .Nun, .He],
    [.Lamed, .Shin, .Kaf, .Lamed, .Lamed, .He]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 93 ∧ verseTotal .Hebrew v0_120 = 6760 := ⟨rfl, rfl⟩

/-- Ezra 5:4 (Pym 45, 1999). -/
def v0_121 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Kaf, .Nun, .Mem, .Alef],
    [.Alef, .Mem, .Resh, .Nun, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.Alef, .Nun, .Vav, .NunFinal],
    [.Shin, .Mem, .He, .Tav],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .Nun, .He],
    [.Bet, .Nun, .Yod, .Nun, .Alef],
    [.Bet, .Nun, .Yod, .NunFinal]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 45 ∧ verseTotal .Hebrew v0_121 = 1999 := ⟨rfl, rfl⟩

/-- Ezra 5:5 (Pym 70, 3505). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .He, .MemFinal],
    [.He, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Yod],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Tet, .Lamed, .Vav],
    [.He, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Tet, .Ayin, .Mem, .Alef],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Yod, .He, .KafFinal],
    [.Vav, .Alef, .Dalet, .Yod, .NunFinal],
    [.Yod, .Tav, .Yod, .Bet, .Vav, .NunFinal],
    [.Nun, .Shin, .Tav, .Vav, .Nun, .Alef],
    [.Ayin, .Lamed],
    [.Dalet, .Nun, .He]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 70 ∧ verseTotal .Hebrew v0_122 = 3505 := ⟨rfl, rfl⟩

/-- Ezra 5:6 (Pym 72, 6569). -/
def v0_123 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Shin, .Gimel, .NunFinal],
    [.Alef, .Gimel, .Resh, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Het],
    [.Tav, .Tav, .Nun, .Yod],
    [.Pe, .Het, .Tav],
    [.Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Vav, .Shin, .Tav, .Resh],
    [.Bet, .Vav, .Zayin, .Nun, .Yod],
    [.Vav, .Kaf, .Nun, .Vav, .Tav, .He],
    [.Alef, .Pe, .Resh, .Samekh, .Kaf, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 72 ∧ verseTotal .Hebrew v0_123 = 6569 := ⟨rfl, rfl⟩

/-- Ezra 5:7 (Pym 44, 2585). -/
def v0_124 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Gimel, .Mem, .Alef],
    [.Shin, .Lamed, .Het, .Vav],
    [.Ayin, .Lamed, .Vav, .He, .Yod],
    [.Vav, .Kaf, .Dalet, .Nun, .He],
    [.Kaf, .Tav, .Yod, .Bet],
    [.Bet, .Gimel, .Vav, .He],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .Lamed, .Mem, .Alef],
    [.Kaf, .Lamed, .Alef]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 44 ∧ verseTotal .Hebrew v0_124 = 2585 := ⟨rfl, rfl⟩

/-- Ezra 5:8 (Pym 101, 5210). -/
def v0_125 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .Ayin],
    [.Lamed, .He, .Vav, .Alef],
    [.Lamed, .Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Zayin, .Lamed, .Nun, .Alef],
    [.Lamed, .Yod, .He, .Vav, .Dalet],
    [.Mem, .Dalet, .Yod, .Nun, .Tav, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Resh, .Bet, .Alef],
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Tav, .Bet, .Nun, .Alef],
    [.Alef, .Bet, .NunFinal],
    [.Gimel, .Lamed, .Lamed],
    [.Vav, .Alef, .Ayin],
    [.Mem, .Tav, .Shin, .MemFinal],
    [.Bet, .Kaf, .Tav, .Lamed, .Yod, .Alef],
    [.Vav, .Ayin, .Bet, .Yod, .Dalet, .Tav, .Alef],
    [.Dalet, .KafFinal],
    [.Alef, .Samekh, .Pe, .Resh, .Nun, .Alef],
    [.Mem, .Tav, .Ayin, .Bet, .Dalet, .Alef],
    [.Vav, .Mem, .Tsadi, .Lamed, .Het],
    [.Bet, .Yod, .Dalet, .He, .MemFinal]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 101 ∧ verseTotal .Hebrew v0_125 = 5210 := ⟨rfl, rfl⟩

/-- Ezra 5:9 (Pym 67, 3599). -/
def v0_126 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Shin, .Alef, .Lamed, .Nun, .Alef],
    [.Lamed, .Shin, .Bet, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Kaf, .Nun, .Mem, .Alef],
    [.Alef, .Mem, .Resh, .Nun, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav, .Alef],
    [.Dalet, .Nun, .He],
    [.Lamed, .Mem, .Bet, .Nun, .Yod, .He],
    [.Vav, .Alef, .Shin, .Resh, .Nun, .Alef],
    [.Dalet, .Nun, .He],
    [.Lamed, .Shin, .Kaf, .Lamed, .Lamed, .He]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 67 ∧ verseTotal .Hebrew v0_126 = 3599 := ⟨rfl, rfl⟩

/-- Ezra 5:10 (Pym 47, 3489). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Alef, .PeFinal],
    [.Shin, .Mem, .He, .Tav, .He, .MemFinal],
    [.Shin, .Alef, .Lamed, .Nun, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .He, .Vav, .Dalet, .Ayin, .Vav, .Tav, .KafFinal],
    [.Dalet, .Yod],
    [.Nun, .Kaf, .Tav, .Bet],
    [.Shin, .MemFinal],
    [.Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Resh, .Alef, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 47 ∧ verseTotal .Hebrew v0_127 = 3489 := ⟨rfl, rfl⟩

/-- Ezra 5:11 (Pym 105, 5720). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Nun, .Mem, .Alef],
    [.Pe, .Tav, .Gimel, .Mem, .Alef],
    [.He, .Tav, .Yod, .Bet, .Vav, .Nun, .Alef],
    [.Lamed, .Mem, .Mem, .Resh],
    [.Alef, .Nun, .Het, .Nun, .Alef],
    [.He, .Mem, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav, .He, .Yod],
    [.Dalet, .Yod],
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Vav, .Alef, .Resh, .Ayin, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav, .Alef],
    [.Dalet, .Yod],
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .He],
    [.Mem, .Qof, .Dalet, .Mem, .Tav],
    [.Dalet, .Nun, .He],
    [.Shin, .Nun, .Yod, .NunFinal],
    [.Shin, .Gimel, .Yod, .Alef, .NunFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Bet],
    [.Bet, .Nun, .He, .Yod],
    [.Vav, .Shin, .Kaf, .Lamed, .Lamed, .He]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 105 ∧ verseTotal .Hebrew v0_128 = 5720 := ⟨rfl, rfl⟩

/-- Ezra 5:12 (Pym 78, 3391). -/
def v0_129 : VerseOf .Hebrew := [
    [.Lamed, .He, .NunFinal],
    [.Mem, .NunFinal],
    [.Dalet, .Yod],
    [.He, .Resh, .Gimel, .Zayin, .Vav],
    [.Alef, .Bet, .He, .Tav, .Nun, .Alef],
    [.Lamed, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Yod, .He, .Bet],
    [.He, .Mem, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Kaf, .Samekh, .Dalet, .Yod, .Alef],
    [.Vav, .Bet, .Yod, .Tav, .He],
    [.Dalet, .Nun, .He],
    [.Samekh, .Tav, .Resh, .He],
    [.Vav, .Ayin, .Mem, .He],
    [.He, .Gimel, .Lamed, .Yod],
    [.Lamed, .Bet, .Bet, .Lamed]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 78 ∧ verseTotal .Hebrew v0_129 = 3391 := ⟨rfl, rfl⟩

/-- Ezra 5:13 (Pym 51, 3373). -/
def v0_130 : VerseOf .Hebrew := [
    [.Bet, .Resh, .MemFinal],
    [.Bet, .Shin, .Nun, .Tav],
    [.Het, .Dalet, .He],
    [.Lamed, .Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Nun, .He],
    [.Lamed, .Bet, .Nun, .Alef]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 51 ∧ verseTotal .Hebrew v0_130 = 3373 := ⟨rfl, rfl⟩

/-- Ezra 5:14 (Pym 127, 5391). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Alef, .PeFinal],
    [.Mem, .Alef, .Nun, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .He, .Bet, .He],
    [.Vav, .Kaf, .Samekh, .Pe, .Alef],
    [.Dalet, .Yod],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.He, .Nun, .Pe, .Qof],
    [.Mem, .NunFinal],
    [.He, .Yod, .Kaf, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Yod, .Bet, .Lamed],
    [.He, .Mem, .Vav],
    [.Lamed, .He, .Yod, .Kaf, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Bet, .Lamed],
    [.He, .Nun, .Pe, .Qof],
    [.He, .Mem, .Vav],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Mem, .NunFinal],
    [.He, .Yod, .Kaf, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .He, .Yod, .Bet, .Vav],
    [.Lamed, .Shin, .Shin, .Bet, .Tsadi, .Resh],
    [.Shin, .Mem, .He],
    [.Dalet, .Yod],
    [.Pe, .Het, .He],
    [.Shin, .Mem, .He]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 127 ∧ verseTotal .Hebrew v0_131 = 5391 := ⟨rfl, rfl⟩

/-- Ezra 5:15 (Pym 59, 3513). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Alef, .Lamed, .He],
    [.Mem, .Alef, .Nun, .Yod, .Alef],
    [.Shin, .Alef],
    [.Alef, .Zayin, .Lamed],
    [.Alef, .Het, .Tav],
    [.He, .Mem, .Vav],
    [.Bet, .He, .Yod, .Kaf, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Yod, .Tav, .Bet, .Nun, .Alef],
    [.Ayin, .Lamed],
    [.Alef, .Tav, .Resh, .He]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 59 ∧ verseTotal .Hebrew v0_132 = 3513 := ⟨rfl, rfl⟩

/-- Ezra 5:16 (Pym 63, 4058). -/
def v0_133 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Shin, .Shin, .Bet, .Tsadi, .Resh],
    [.Dalet, .KafFinal],
    [.Alef, .Tav, .Alef],
    [.Yod, .He, .Bet],
    [.Alef, .Shin, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .Ayin, .NunFinal],
    [.Mem, .Tav, .Bet, .Nun, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Lamed, .MemFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 63 ∧ verseTotal .Hebrew v0_133 = 4058 := ⟨rfl, rfl⟩

/-- Ezra 5:17 (Pym 111, 6491). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Ayin, .NunFinal],
    [.He, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Tet, .Bet],
    [.Yod, .Tav, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Gimel, .Nun, .Zayin, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Tav, .Mem, .He],
    [.Dalet, .Yod],
    [.Bet, .Bet, .Bet, .Lamed],
    [.He, .NunFinal],
    [.Alef, .Yod, .Tav, .Yod],
    [.Dalet, .Yod],
    [.Mem, .NunFinal],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .Yod, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Bet, .Nun, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Ayin, .Lamed],
    [.Dalet, .Nun, .He],
    [.Yod, .Shin, .Lamed, .Het],
    [.Ayin, .Lamed, .Yod, .Nun, .Alef]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 111 ∧ verseTotal .Hebrew v0_134 = 6491 := ⟨rfl, rfl⟩

/-- Ezra 6:1 (Pym 53, 3295). -/
def v0_135 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Dalet, .Yod, .NunFinal],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Vav, .Bet, .Qof, .Resh, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Samekh, .Pe, .Resh, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Gimel, .Nun, .Zayin, .Yod, .Alef],
    [.Mem, .He, .Het, .Tav, .Yod, .NunFinal],
    [.Tav, .Mem, .He],
    [.Bet, .Bet, .Bet, .Lamed]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 53 ∧ verseTotal .Hebrew v0_135 = 3295 := ⟨rfl, rfl⟩

/-- Ezra 6:2 (Pym 54, 3289). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Tav, .Kaf, .Het],
    [.Bet, .Alef, .Het, .Mem, .Tav, .Alef],
    [.Bet, .Bet, .Yod, .Resh, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Mem, .Dalet, .Yod],
    [.Mem, .Dalet, .Yod, .Nun, .Tav, .He],
    [.Mem, .Gimel, .Lamed, .He],
    [.Het, .Dalet, .He],
    [.Vav, .Kaf, .NunFinal],
    [.Kaf, .Tav, .Yod, .Bet],
    [.Bet, .Gimel, .Vav, .He],
    [.Dalet, .Kaf, .Resh, .Vav, .Nun, .He]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 54 ∧ verseTotal .Hebrew v0_136 = 3289 := ⟨rfl, rfl⟩

/-- Ezra 6:3 (Pym 104, 8162). -/
def v0_137 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Het, .Dalet, .He],
    [.Lamed, .Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Tav, .Alef],
    [.Yod, .Tav, .Bet, .Nun, .Alef],
    [.Alef, .Tav, .Resh],
    [.Dalet, .Yod],
    [.Dalet, .Bet, .Het, .Yod, .NunFinal],
    [.Dalet, .Bet, .Het, .Yod, .NunFinal],
    [.Vav, .Alef, .Shin, .Vav, .He, .Yod],
    [.Mem, .Samekh, .Vav, .Bet, .Lamed, .Yod, .NunFinal],
    [.Resh, .Vav, .Mem, .He],
    [.Alef, .Mem, .Yod, .NunFinal],
    [.Shin, .Tav, .Yod, .NunFinal],
    [.Pe, .Tav, .Yod, .He],
    [.Alef, .Mem, .Yod, .NunFinal],
    [.Shin, .Tav, .Yod, .NunFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 104 ∧ verseTotal .Hebrew v0_137 = 8162 := ⟨rfl, rfl⟩

/-- Ezra 6:4 (Pym 50, 3723). -/
def v0_138 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Bet, .Kaf, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Alef, .Bet, .NunFinal],
    [.Gimel, .Lamed, .Lamed],
    [.Tav, .Lamed, .Tav, .Alef],
    [.Vav, .Nun, .Dalet, .Bet, .KafFinal],
    [.Dalet, .Yod],
    [.Alef, .Ayin],
    [.Het, .Dalet, .Tav],
    [.Vav, .Nun, .Pe, .Qof, .Tav, .Alef],
    [.Mem, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Tav, .Tav, .Yod, .He, .Bet]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 50 ∧ verseTotal .Hebrew v0_138 = 3723 := ⟨rfl, rfl⟩

/-- Ezra 6:5 (Pym 107, 5503). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Alef, .PeFinal],
    [.Mem, .Alef, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Yod],
    [.Dalet, .He, .Bet, .He],
    [.Vav, .Kaf, .Samekh, .Pe, .Alef],
    [.Dalet, .Yod],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Tsadi, .Resh],
    [.He, .Nun, .Pe, .Qof],
    [.Mem, .NunFinal],
    [.He, .Yod, .Kaf, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Yod, .Bet, .Lamed],
    [.Lamed, .Bet, .Bet, .Lamed],
    [.Yod, .He, .Tav, .Yod, .Bet, .Vav, .NunFinal],
    [.Vav, .Yod, .He, .KafFinal],
    [.Lamed, .He, .Yod, .Kaf, .Lamed, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Tav, .Resh, .He],
    [.Vav, .Tav, .Het, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 107 ∧ verseTotal .Hebrew v0_139 = 5503 := ⟨rfl, rfl⟩

/-- Ezra 6:6 (Pym 64, 5388). -/
def v0_140 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .NunFinal],
    [.Tav, .Tav, .Nun, .Yod],
    [.Pe, .Het, .Tav],
    [.Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Shin, .Tav, .Resh],
    [.Bet, .Vav, .Zayin, .Nun, .Yod],
    [.Vav, .Kaf, .Nun, .Vav, .Tav, .He, .Vav, .NunFinal],
    [.Alef, .Pe, .Resh, .Samekh, .Kaf, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Resh, .Het, .Yod, .Qof, .Yod, .NunFinal],
    [.He, .Vav, .Vav],
    [.Mem, .NunFinal],
    [.Tav, .Mem, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 64 ∧ verseTotal .Hebrew v0_140 = 5388 := ⟨rfl, rfl⟩

/-- Ezra 6:7 (Pym 59, 3602). -/
def v0_141 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Qof, .Vav],
    [.Lamed, .Ayin, .Bet, .Yod, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .KafFinal],
    [.Pe, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Alef],
    [.Vav, .Lamed, .Shin, .Bet, .Yod],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .KafFinal],
    [.Yod, .Bet, .Nun, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Alef, .Tav, .Resh, .He]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 59 ∧ verseTotal .Hebrew v0_141 = 3602 := ⟨rfl, rfl⟩

/-- Ezra 6:8 (Pym 110, 5871). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Yod],
    [.Shin, .Yod, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Alef],
    [.Dalet, .Yod],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Bet, .Yod],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Bet, .Nun, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .KafFinal],
    [.Vav, .Mem, .Nun, .Kaf, .Samekh, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Dalet, .Tav],
    [.Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Alef, .Samekh, .Pe, .Resh, .Nun, .Alef],
    [.Nun, .Pe, .Qof, .Tav, .Alef],
    [.Tav, .He, .Vav, .Alef],
    [.Mem, .Tav, .Yod, .He, .Bet, .Alef],
    [.Lamed, .Gimel, .Bet, .Resh, .Yod, .Alef],
    [.Alef, .Lamed, .KafFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Bet, .Tet, .Lamed, .Alef]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 110 ∧ verseTotal .Hebrew v0_142 = 5871 := ⟨rfl, rfl⟩

/-- Ezra 6:9 (Pym 101, 5216). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.Het, .Shin, .Het, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Tav, .Vav, .Resh, .Yod, .NunFinal],
    [.Vav, .Dalet, .Kaf, .Resh, .Yod, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Lamed, .Ayin, .Lamed, .Vav, .NunFinal],
    [.Lamed, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Het, .Nun, .Tet, .Yod, .NunFinal],
    [.Mem, .Lamed, .Het],
    [.Het, .Mem, .Resh],
    [.Vav, .Mem, .Shin, .Het],
    [.Kaf, .Mem, .Alef, .Mem, .Resh],
    [.Kaf, .He, .Nun, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Vav, .Alef],
    [.Mem, .Tav, .Yod, .He, .Bet],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Vav]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 101 ∧ verseTotal .Hebrew v0_143 = 5216 := ⟨rfl, rfl⟩

/-- Ezra 6:10 (Pym 48, 1525). -/
def v0_144 : VerseOf .Hebrew := [
    [.Dalet, .Yod],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Mem, .He, .Qof, .Resh, .Bet, .Yod, .NunFinal],
    [.Nun, .Yod, .Het, .Vav, .Het, .Yod, .NunFinal],
    [.Lamed, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Vav, .Mem, .Tsadi, .Lamed, .Yod, .NunFinal],
    [.Lamed, .Het, .Yod, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Bet, .Nun, .Vav, .He, .Yod]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 48 ∧ verseTotal .Hebrew v0_144 = 1525 := ⟨rfl, rfl⟩

/-- Ezra 6:11 (Pym 78, 4996). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Yod],
    [.Shin, .Yod, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin],
    [.Dalet, .Yod],
    [.Yod, .He, .Shin, .Nun, .Alef],
    [.Pe, .Tav, .Gimel, .Mem, .Alef],
    [.Dalet, .Nun, .He],
    [.Yod, .Tav, .Nun, .Samekh, .Het],
    [.Alef, .Ayin],
    [.Mem, .NunFinal],
    [.Bet, .Yod, .Tav, .He],
    [.Vav, .Zayin, .Qof, .Yod, .PeFinal],
    [.Yod, .Tav, .Mem, .Het, .Alef],
    [.Ayin, .Lamed, .He, .Yod],
    [.Vav, .Bet, .Yod, .Tav, .He],
    [.Nun, .Vav, .Lamed, .Vav],
    [.Yod, .Tav, .Ayin, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.Dalet, .Nun, .He]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 78 ∧ verseTotal .Hebrew v0_145 = 4996 := ⟨rfl, rfl⟩

/-- Ezra 6:12 (Pym 91, 5970). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He, .Alef],
    [.Dalet, .Yod],
    [.Shin, .Kaf, .NunFinal],
    [.Shin, .Mem, .He],
    [.Tav, .Mem, .He],
    [.Yod, .Mem, .Gimel, .Resh],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Dalet, .Yod],
    [.Yod, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .He],
    [.Lamed, .He, .Shin, .Nun, .Yod, .He],
    [.Lamed, .Het, .Bet, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .KafFinal],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Nun, .He],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Shin, .Mem, .Tav],
    [.Tet, .Ayin, .MemFinal],
    [.Alef, .Samekh, .Pe, .Resh, .Nun, .Alef],
    [.Yod, .Tav, .Ayin, .Bet, .Dalet]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 91 ∧ verseTotal .Hebrew v0_146 = 5970 := ⟨rfl, rfl⟩

/-- Ezra 6:13 (Pym 66, 5173). -/
def v0_147 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Yod, .NunFinal],
    [.Tav, .Tav, .Nun, .Yod],
    [.Pe, .Het, .Tav],
    [.Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Shin, .Tav, .Resh],
    [.Bet, .Vav, .Zayin, .Nun, .Yod],
    [.Vav, .Kaf, .Nun, .Vav, .Tav, .He, .Vav, .NunFinal],
    [.Lamed, .Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Shin, .Lamed, .Het],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Kaf, .Nun, .Mem, .Alef],
    [.Alef, .Samekh, .Pe, .Resh, .Nun, .Alef],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 66 ∧ verseTotal .Hebrew v0_147 = 5173 := ⟨rfl, rfl⟩

/-- Ezra 6:14 (Pym 100, 6286). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Yod],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Alef],
    [.Bet, .Nun, .Yod, .NunFinal],
    [.Vav, .Mem, .Tsadi, .Lamed, .Het, .Yod, .NunFinal],
    [.Bet, .Nun, .Bet, .Vav, .Alef, .Tav],
    [.Het, .Gimel, .Yod],
    [.Nun, .Bet, .Yod, .Alef, .He],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .Resh],
    [.Ayin, .Dalet, .Vav, .Alef],
    [.Vav, .Bet, .Nun, .Vav],
    [.Vav, .Shin, .Kaf, .Lamed, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Tet, .Ayin, .MemFinal],
    [.Kaf, .Vav, .Resh, .Shin],
    [.Vav, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Vav, .Alef, .Resh, .Tav, .Het, .Shin, .Shin, .Tav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 100 ∧ verseTotal .Hebrew v0_148 = 6286 := ⟨rfl, rfl⟩

/-- Ezra 6:15 (Pym 54, 4928). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Yod, .Tsadi, .Yod, .Alef],
    [.Bet, .Yod, .Tav, .He],
    [.Dalet, .Nun, .He],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Tav, .Lamed, .Tav, .He],
    [.Lamed, .Yod, .Resh, .Het],
    [.Alef, .Dalet, .Resh],
    [.Dalet, .Yod],
    [.He, .Yod, .Alef],
    [.Shin, .Nun, .Tav],
    [.Shin, .Tav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Dalet, .Resh, .Yod, .Vav, .Shin],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 54 ∧ verseTotal .Hebrew v0_149 = 4928 := ⟨rfl, rfl⟩

/-- Ezra 6:16 (Pym 54, 2850). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He, .Nun, .Yod, .Alef],
    [.Vav, .Lamed, .Vav, .Yod, .Alef],
    [.Vav, .Shin, .Alef, .Resh],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Lamed, .Vav, .Tav, .Alef],
    [.Het, .Nun, .Kaf, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Nun, .He],
    [.Bet, .Het, .Dalet, .Vav, .He]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 54 ∧ verseTotal .Hebrew v0_150 = 2850 := ⟨rfl, rfl⟩

/-- Ezra 6:17 (Pym 95, 6956). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet, .Vav],
    [.Lamed, .Het, .Nun, .Kaf, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Nun, .He],
    [.Tav, .Vav, .Resh, .Yod, .NunFinal],
    [.Mem, .Alef, .He],
    [.Dalet, .Kaf, .Resh, .Yod, .NunFinal],
    [.Mem, .Alef, .Tav, .Yod, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .He],
    [.Vav, .Tsadi, .Pe, .Yod, .Resh, .Yod],
    [.Ayin, .Zayin, .Yod, .NunFinal],
    [.Lamed, .Het, .Tet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Resh, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Mem, .Nun, .Yod, .NunFinal],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 95 ∧ verseTotal .Hebrew v0_151 = 6956 := ⟨rfl, rfl⟩

/-- Ezra 6:18 (Pym 63, 3875). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Yod, .Mem, .Vav],
    [.Kaf, .He, .Nun, .Yod, .Alef],
    [.Bet, .Pe, .Lamed, .Gimel, .Tav, .He, .Vav, .NunFinal],
    [.Vav, .Lamed, .Vav, .Yod, .Alef],
    [.Bet, .Mem, .Het, .Lamed, .Qof, .Tav, .He, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Yod, .Dalet, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Kaf, .Tav, .Bet],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Shin, .He]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 63 ∧ verseTotal .Hebrew v0_152 = 3875 := ⟨rfl, rfl⟩

/-- Ezra 6:19 (Pym 38, 2811). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 38 ∧ verseTotal .Hebrew v0_153 = 2811 := ⟨rfl, rfl⟩

/-- Ezra 6:20 (Pym 70, 1869). -/
def v0_154 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Tet, .He, .Resh, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Kaf, .Lamed, .MemFinal],
    [.Tet, .He, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav],
    [.He, .Pe, .Samekh, .Het],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Vav, .Lamed, .Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .MemFinal]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 70 ∧ verseTotal .Hebrew v0_154 = 1869 := ⟨rfl, rfl⟩

/-- Ezra 6:21 (Pym 67, 3327). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Shin, .Bet, .Yod, .MemFinal],
    [.Mem, .He, .Gimel, .Vav, .Lamed, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Bet, .Dalet, .Lamed],
    [.Mem, .Tet, .Mem, .Alef, .Tav],
    [.Gimel, .Vav, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 67 ∧ verseTotal .Hebrew v0_155 = 3327 := ⟨rfl, rfl⟩

/-- Ezra 6:22 (Pym 85, 5264). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Het, .Gimel],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Samekh, .Bet],
    [.Lamed, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Vav, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Het, .Zayin, .Qof],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 85 ∧ verseTotal .Hebrew v0_156 = 5264 := ⟨rfl, rfl⟩

/-- Ezra 7:1 (Pym 58, 4209). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Resh, .Tav, .Het, .Shin, .Samekh, .Tav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.Bet, .NunFinal],
    [.Shin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Lamed, .Qof, .Yod, .He]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 58 ∧ verseTotal .Hebrew v0_157 = 4209 := ⟨rfl, rfl⟩

/-- Ezra 7:2 (Pym 20, 768). -/
def v0_158 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 20 ∧ verseTotal .Hebrew v0_158 = 768 := ⟨rfl, rfl⟩

/-- Ezra 7:3 (Pym 21, 1360). -/
def v0_159 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Resh, .Yod, .Vav, .Tav]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 21 ∧ verseTotal .Hebrew v0_159 = 1360 := ⟨rfl, rfl⟩

/-- Ezra 7:4 (Pym 17, 585). -/
def v0_160 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Zayin, .Resh, .Het, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Yod],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Yod]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 17 ∧ verseTotal .Hebrew v0_160 = 585 := ⟨rfl, rfl⟩

/-- Ezra 7:5 (Pym 36, 1955). -/
def v0_161 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Shin, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Resh, .Alef, .Shin]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 36 ∧ verseTotal .Hebrew v0_161 = 1955 := ⟨rfl, rfl⟩

/-- Ezra 7:6 (Pym 85, 5732). -/
def v0_162 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.Ayin, .Lamed, .He],
    [.Mem, .Bet, .Bet, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Samekh, .Pe, .Resh],
    [.Mem, .He, .Yod, .Resh],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Qof, .Shin, .Tav, .Vav]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 85 ∧ verseTotal .Hebrew v0_162 = 5732 := ⟨rfl, rfl⟩

/-- Ezra 7:7 (Pym 80, 6327). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .NunFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Resh, .Tav, .Het, .Shin, .Samekh, .Tav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 80 ∧ verseTotal .Hebrew v0_163 = 6327 := ⟨rfl, rfl⟩

/-- Ezra 7:8 (Pym 37, 2975). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.He, .Yod, .Alef],
    [.Shin, .Nun, .Tav],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 37 ∧ verseTotal .Hebrew v0_164 = 2975 := ⟨rfl, rfl⟩

/-- Ezra 7:9 (Pym 73, 2844). -/
def v0_165 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Samekh, .Dalet],
    [.He, .Mem, .Ayin, .Lamed, .He],
    [.Mem, .Bet, .Bet, .Lamed],
    [.Vav, .Bet, .Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 73 ∧ verseTotal .Hebrew v0_165 = 2844 := ⟨rfl, rfl⟩

/-- Ezra 7:10 (Pym 52, 4408). -/
def v0_166 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Ayin, .Shin, .Tav],
    [.Vav, .Lamed, .Lamed, .Mem, .Dalet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Qof],
    [.Vav, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 52 ∧ verseTotal .Hebrew v0_166 = 4408 := ⟨rfl, rfl⟩

/-- Ezra 7:11 (Pym 72, 6550). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Pe, .Resh, .Shin, .Gimel, .NunFinal],
    [.He, .Nun, .Shin, .Tav, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .Tav, .Het, .Shin, .Samekh, .Tav, .Alef],
    [.Lamed, .Ayin, .Zayin, .Resh, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Qof, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 72 ∧ verseTotal .Hebrew v0_167 = 6550 := ⟨rfl, rfl⟩

/-- Ezra 7:12 (Pym 49, 3890). -/
def v0_168 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Tav, .Het, .Shin, .Samekh, .Tav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .Alef],
    [.Lamed, .Ayin, .Zayin, .Resh, .Alef],
    [.Kaf, .He, .Nun, .Alef],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Gimel, .Mem, .Yod, .Resh],
    [.Vav, .Kaf, .Ayin, .Nun, .Tav]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 49 ∧ verseTotal .Hebrew v0_168 = 3890 := ⟨rfl, rfl⟩

/-- Ezra 7:13 (Pym 64, 3414). -/
def v0_169 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Yod],
    [.Shin, .Yod, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Tav, .Nun, .Dalet, .Bet],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Yod],
    [.Mem, .NunFinal],
    [.Ayin, .Mem, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .He, .Nun, .Vav, .He, .Yod],
    [.Vav, .Lamed, .Vav, .Yod, .Alef],
    [.Lamed, .Mem, .He, .KafFinal],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .He, .KafFinal]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 64 ∧ verseTotal .Hebrew v0_169 = 3414 := ⟨rfl, rfl⟩

/-- Ezra 7:14 (Pym 62, 3343). -/
def v0_170 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Yod],
    [.Mem, .NunFinal],
    [.Qof, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Ayin, .Tet, .He, .Yod],
    [.Shin, .Lamed, .Yod, .Het],
    [.Lamed, .Bet, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet],
    [.Vav, .Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Dalet, .Tav],
    [.Alef, .Lamed, .He, .KafFinal],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 62 ∧ verseTotal .Hebrew v0_170 = 3343 := ⟨rfl, rfl⟩

/-- Ezra 7:15 (Pym 56, 2577). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .He, .Yod, .Bet, .Lamed, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Dalet, .He, .Bet],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Yod, .Ayin, .Tet, .Vav, .He, .Yod],
    [.He, .Tav, .Nun, .Dalet, .Bet, .Vav],
    [.Lamed, .Alef, .Lamed, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Shin, .Kaf, .Nun, .He]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 56 ∧ verseTotal .Hebrew v0_171 = 2577 := ⟨rfl, rfl⟩

/-- Ezra 7:16 (Pym 71, 4431). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Dalet, .He, .Bet],
    [.Dalet, .Yod],
    [.Tav, .He, .Shin, .Kaf, .Het],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Tav],
    [.Bet, .Bet, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Tav, .Nun, .Dalet, .Bet, .Vav, .Tav],
    [.Ayin, .Mem, .Alef],
    [.Vav, .Kaf, .He, .Nun, .Yod, .Alef],
    [.Mem, .Tav, .Nun, .Dalet, .Bet, .Yod, .NunFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .He, .MemFinal],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 71 ∧ verseTotal .Hebrew v0_172 = 4431 := ⟨rfl, rfl⟩

/-- Ezra 7:17 (Pym 91, 5471). -/
def v0_173 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Qof, .Bet, .Lamed],
    [.Dalet, .Nun, .He],
    [.Alef, .Samekh, .Pe, .Resh, .Nun, .Alef],
    [.Tav, .Qof, .Nun, .Alef],
    [.Bet, .Kaf, .Samekh, .Pe, .Alef],
    [.Dalet, .Nun, .He],
    [.Tav, .Vav, .Resh, .Yod, .NunFinal],
    [.Dalet, .Kaf, .Resh, .Yod, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod, .NunFinal],
    [.Vav, .Mem, .Nun, .Het, .Tav, .He, .Vav, .NunFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .Vav, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Bet],
    [.He, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Dalet, .Bet, .Het, .He],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Kaf, .MemFinal],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 91 ∧ verseTotal .Hebrew v0_173 = 5471 := ⟨rfl, rfl⟩

/-- Ezra 7:18 (Pym 54, 2527). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.Dalet, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Bet, .Shin, .Alef, .Resh],
    [.Kaf, .Samekh, .Pe, .Alef],
    [.Vav, .Dalet, .He, .Bet, .He],
    [.Lamed, .Mem, .Ayin, .Bet, .Dalet],
    [.Kaf, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Kaf, .MemFinal],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav, .NunFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 54 ∧ verseTotal .Hebrew v0_174 = 2527 := ⟨rfl, rfl⟩

/-- Ezra 7:19 (Pym 45, 2496). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Nun, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Tav, .Yod, .He, .Bet, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Pe, .Lamed, .Het, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .KafFinal],
    [.He, .Shin, .Lamed, .MemFinal],
    [.Qof, .Dalet, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 45 ∧ verseTotal .Hebrew v0_175 = 2496 := ⟨rfl, rfl⟩

/-- Ezra 7:20 (Pym 45, 4014). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh],
    [.Het, .Shin, .Het, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .KafFinal],
    [.Dalet, .Yod],
    [.Yod, .Pe, .Lamed],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Nun, .Tav, .NunFinal],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.Mem, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Gimel, .Nun, .Zayin, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 45 ∧ verseTotal .Hebrew v0_176 = 4014 := ⟨rfl, rfl⟩

/-- Ezra 7:21 (Pym 92, 5870). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Yod],
    [.Alef, .Nun, .He],
    [.Alef, .Resh, .Tav, .Het, .Shin, .Samekh, .Tav, .Alef],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Shin, .Yod, .MemFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Gimel, .Zayin, .Bet, .Resh, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Bet, .Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Dalet, .Yod],
    [.Yod, .Shin, .Alef, .Lamed, .Nun, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.Kaf, .He, .Nun, .He],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Alef, .Samekh, .Pe, .Resh, .Nun, .Alef],
    [.Yod, .Tav, .Ayin, .Bet, .Dalet]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 92 ∧ verseTotal .Hebrew v0_177 = 5870 := ⟨rfl, rfl⟩

/-- Ezra 7:22 (Pym 65, 3436). -/
def v0_178 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Kaf, .Samekh, .PeFinal],
    [.Kaf, .Kaf, .Resh, .Yod, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Dalet],
    [.Het, .Nun, .Tet, .Yod, .NunFinal],
    [.Kaf, .Resh, .Yod, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Dalet],
    [.Het, .Mem, .Resh],
    [.Bet, .Tav, .Yod, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Tav, .Yod, .NunFinal],
    [.Mem, .Shin, .Het],
    [.Mem, .Alef, .He],
    [.Vav, .Mem, .Lamed, .Het],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .Tav, .Bet]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 65 ∧ verseTotal .Hebrew v0_178 = 3436 := ⟨rfl, rfl⟩

/-- Ezra 7:23 (Pym 67, 3359). -/
def v0_179 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Dalet, .Yod],
    [.Mem, .NunFinal],
    [.Tet, .Ayin, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Yod, .Tav, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .Resh, .Zayin, .Dalet, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He],
    [.Shin, .Mem, .Yod, .Alef],
    [.Dalet, .Yod],
    [.Lamed, .Mem, .He],
    [.Lamed, .He, .Vav, .Alef],
    [.Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Vav, .Bet, .Nun, .Vav, .He, .Yod]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 67 ∧ verseTotal .Hebrew v0_179 = 3359 := ⟨rfl, rfl⟩

/-- Ezra 7:24 (Pym 83, 3630). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .MemFinal],
    [.Mem, .He, .Vav, .Dalet, .Ayin, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Kaf, .Lamed],
    [.Kaf, .He, .Nun, .Yod, .Alef],
    [.Vav, .Lamed, .Vav, .Yod, .Alef],
    [.Zayin, .Mem, .Resh, .Yod, .Alef],
    [.Tav, .Resh, .Ayin, .Yod, .Alef],
    [.Nun, .Tav, .Yod, .Nun, .Yod, .Alef],
    [.Vav, .Pe, .Lamed, .Het, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Alef],
    [.Dalet, .Nun, .He],
    [.Mem, .Nun, .Dalet, .He],
    [.Bet, .Lamed, .Vav],
    [.Vav, .He, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Yod, .Tet],
    [.Lamed, .Mem, .Resh, .Mem, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 83 ∧ verseTotal .Hebrew v0_180 = 3630 := ⟨rfl, rfl⟩

/-- Ezra 7:25 (Pym 93, 4291). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Tav],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.Kaf, .Het, .Kaf, .Mem, .Tav],
    [.Alef, .Lamed, .He, .KafFinal],
    [.Dalet, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Mem, .Nun, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .NunFinal],
    [.Vav, .Dalet, .Yod, .Nun, .Yod, .NunFinal],
    [.Dalet, .Yod],
    [.Lamed, .He, .Vav, .NunFinal],
    [.Dalet, .Alef, .Nun, .Yod, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .He],
    [.Dalet, .Yod],
    [.Bet, .Ayin, .Bet, .Resh],
    [.Nun, .He, .Resh, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Dalet, .Ayin, .Yod],
    [.Dalet, .Tav, .Yod],
    [.Alef, .Lamed, .He, .KafFinal],
    [.Vav, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Tav, .He, .Vav, .Dalet, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 93 ∧ verseTotal .Hebrew v0_181 = 4291 := ⟨rfl, rfl⟩

/-- Ezra 7:26 (Pym 87, 4804). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Dalet, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .He, .Vav, .Alef],
    [.Ayin, .Bet, .Dalet],
    [.Dalet, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Alef, .Lamed, .He, .KafFinal],
    [.Vav, .Dalet, .Tav, .Alef],
    [.Dalet, .Yod],
    [.Mem, .Lamed, .Kaf, .Alef],
    [.Alef, .Samekh, .Pe, .Resh, .Nun, .Alef],
    [.Dalet, .Yod, .Nun, .He],
    [.Lamed, .He, .Vav, .Alef],
    [.Mem, .Tav, .Ayin, .Bet, .Dalet],
    [.Mem, .Nun, .He],
    [.He, .NunFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.He, .NunFinal],
    [.Lamed, .Shin, .Resh, .Shin, .Vav],
    [.He, .NunFinal],
    [.Lamed, .Ayin, .Nun, .Shin],
    [.Nun, .Kaf, .Samekh, .Yod, .NunFinal],
    [.Vav, .Lamed, .Alef, .Samekh, .Vav, .Resh, .Yod, .NunFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 87 ∧ verseTotal .Hebrew v0_182 = 4804 := ⟨rfl, rfl⟩

/-- Ezra 7:27 (Pym 59, 4572). -/
def v0_183 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Bet, .Lamed, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Alef, .Resh],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 59 ∧ verseTotal .Hebrew v0_183 = 4572 := ⟨rfl, rfl⟩

/-- Ezra 7:28 (Pym 92, 4826). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Yod],
    [.He, .Tet, .He],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Vav, .Ayin, .Tsadi, .Yod, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Tav, .Het, .Zayin, .Qof, .Tav, .Yod],
    [.Kaf, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Alef, .Qof, .Bet, .Tsadi, .He],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 92 ∧ verseTotal .Hebrew v0_184 = 4826 := ⟨rfl, rfl⟩

/-- Ezra 8:1 (Pym 51, 4092). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .He, .Tav, .Yod, .Het, .Shin, .MemFinal],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Resh, .Tav, .Het, .Shin, .Samekh, .Tav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Bet, .Bet, .Lamed]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 51 ∧ verseTotal .Hebrew v0_185 = 4092 := ⟨rfl, rfl⟩

/-- Ezra 8:2 (Pym 39, 2150). -/
def v0_186 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Nun, .Yod],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Gimel, .Resh, .Shin, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Dalet, .Nun, .Yod, .Alef, .Lamed],
    [.Mem, .Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Het, .Tet, .Vav, .Shin]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 39 ∧ verseTotal .Hebrew v0_186 = 2150 := ⟨rfl, rfl⟩

/-- Ezra 8:3 (Pym 46, 3083). -/
def v0_187 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Nun, .Yod],
    [.Shin, .Kaf, .Nun, .Yod, .He],
    [.Mem, .Bet, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .Shin],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Mem, .Vav],
    [.He, .Tav, .Yod, .Het, .Shin],
    [.Lamed, .Zayin, .Kaf, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 46 ∧ verseTotal .Hebrew v0_187 = 3083 := ⟨rfl, rfl⟩

/-- Ezra 8:4 (Pym 42, 2008). -/
def v0_188 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Nun, .Yod],
    [.Pe, .Het, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Lamed, .Yod, .He, .Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.Zayin, .Resh, .Het, .Yod, .He],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 42 ∧ verseTotal .Hebrew v0_188 = 2008 := ⟨rfl, rfl⟩

/-- Ezra 8:5 (Pym 34, 2086). -/
def v0_189 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Nun, .Yod],
    [.Shin, .Kaf, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Het, .Zayin, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 34 ∧ verseTotal .Hebrew v0_189 = 2086 := ⟨rfl, rfl⟩

/-- Ezra 8:6 (Pym 34, 1688). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 34 ∧ verseTotal .Hebrew v0_190 = 1688 := ⟨rfl, rfl⟩

/-- Ezra 8:7 (Pym 36, 2046). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Yod, .Shin, .Ayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Ayin, .Tav, .Lamed, .Yod, .He],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 36 ∧ verseTotal .Hebrew v0_191 = 2046 := ⟨rfl, rfl⟩

/-- Ezra 8:8 (Pym 37, 1537). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Zayin, .Bet, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 37 ∧ verseTotal .Hebrew v0_192 = 1537 := ⟨rfl, rfl⟩

/-- Ezra 8:9 (Pym 43, 2189). -/
def v0_193 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Ayin, .Bet, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Het, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 43 ∧ verseTotal .Hebrew v0_193 = 2189 := ⟨rfl, rfl⟩

/-- Ezra 8:10 (Pym 37, 2223). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Shin, .Lamed, .Vav, .Mem, .Yod, .Tav],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Samekh, .Pe, .Yod, .He],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 37 ∧ verseTotal .Hebrew v0_194 = 2223 := ⟨rfl, rfl⟩

/-- Ezra 8:11 (Pym 38, 1855). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Bet, .Bet, .Yod],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Bet, .Bet, .Yod],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Nun, .He],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 38 ∧ verseTotal .Hebrew v0_195 = 1855 := ⟨rfl, rfl⟩

/-- Ezra 8:12 (Pym 38, 1563). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Gimel, .Dalet],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.He, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .He],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 38 ∧ verseTotal .Hebrew v0_196 = 1563 := ⟨rfl, rfl⟩

/-- Ezra 8:13 (Pym 58, 3255). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Qof, .MemFinal],
    [.Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod, .Pe, .Lamed, .Tet],
    [.Yod, .Ayin, .Yod, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 58 ∧ verseTotal .Hebrew v0_197 = 3255 := ⟨rfl, rfl⟩

/-- Ezra 8:14 (Pym 33, 1466). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Ayin, .Vav, .Tav, .Yod],
    [.Vav, .Zayin, .Bet, .Vav, .Dalet],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 33 ∧ verseTotal .Hebrew v0_198 = 1466 := ⟨rfl, rfl⟩

/-- Ezra 8:15 (Pym 69, 3161). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Bet, .Tsadi, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Nun, .He, .Resh],
    [.He, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .He, .Vav, .Alef],
    [.Vav, .Nun, .Het, .Nun, .He],
    [.Shin, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Alef, .Bet, .Yod, .Nun, .He],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Bet, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Shin, .MemFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 69 ∧ verseTotal .Hebrew v0_199 = 3161 := ⟨rfl, rfl⟩

/-- Ezra 8:16 (Pym 89, 5621). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He],
    [.Lamed, .Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Lamed, .Alef, .Resh, .Yod, .Alef, .Lamed],
    [.Lamed, .Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Lamed, .Alef, .Lamed, .Nun, .Tav, .NunFinal],
    [.Vav, .Lamed, .Yod, .Resh, .Yod, .Bet],
    [.Vav, .Lamed, .Alef, .Lamed, .Nun, .Tav, .NunFinal],
    [.Vav, .Lamed, .Nun, .Tav, .NunFinal],
    [.Vav, .Lamed, .Zayin, .Kaf, .Resh, .Yod, .He],
    [.Vav, .Lamed, .Mem, .Shin, .Lamed, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Yod, .Vav, .Yod, .Resh, .Yod, .Bet],
    [.Vav, .Lamed, .Alef, .Lamed, .Nun, .Tav, .NunFinal],
    [.Mem, .Bet, .Yod, .Nun, .Yod, .MemFinal]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 89 ∧ verseTotal .Hebrew v0_200 = 5621 := ⟨rfl, rfl⟩

/-- Ezra 8:17 (Pym 101, 5188). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Tsadi, .Alef, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav],
    [.He, .Resh, .Alef, .Shin],
    [.Bet, .Kaf, .Samekh, .Pe, .Yod, .Alef],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Vav, .Alef, .Shin, .Yod, .Mem, .He],
    [.Bet, .Pe, .Yod, .He, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Nun, .Tav, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Kaf, .Samekh, .Pe, .Yod, .Alef],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 101 ∧ verseTotal .Hebrew v0_201 = 5188 := ⟨rfl, rfl⟩

/-- Ezra 8:18 (Pym 77, 3585). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Shin, .Kaf, .Lamed],
    [.Mem, .Bet, .Nun, .Yod],
    [.Mem, .Het, .Lamed, .Yod],
    [.Bet, .NunFinal],
    [.Lamed, .Vav, .Yod],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Resh, .Bet, .Yod, .He],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 77 ∧ verseTotal .Hebrew v0_202 = 3585 := ⟨rfl, rfl⟩

/-- Ezra 8:19 (Pym 40, 2850). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Vav, .Alef, .Tav, .Vav],
    [.Yod, .Shin, .Ayin, .Yod, .He],
    [.Mem, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 40 ∧ verseTotal .Hebrew v0_203 = 2850 := ⟨rfl, rfl⟩

/-- Ezra 8:20 (Pym 63, 5316). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .Tav, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Nun, .Tav, .Yod, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Nun, .Qof, .Bet, .Vav],
    [.Bet, .Shin, .Mem, .Vav, .Tav]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 63 ∧ verseTotal .Hebrew v0_204 = 5316 := ⟨rfl, rfl⟩

/-- Ezra 8:21 (Pym 71, 4632). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.Tsadi, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Nun, .He, .Resh],
    [.Alef, .He, .Vav, .Alef],
    [.Lamed, .He, .Tav, .Ayin, .Nun, .Vav, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Mem, .Mem, .Nun, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .Shin, .Resh, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Lamed, .Tet, .Pe, .Nun, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Resh, .Kaf, .Vav, .Shin, .Nun, .Vav]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 71 ∧ verseTotal .Hebrew v0_205 = 4632 := ⟨rfl, rfl⟩

/-- Ezra 8:22 (Pym 96, 4547). -/
def v0_206 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Shin, .Tav, .Yod],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Yod, .Lamed],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Zayin, .Resh, .Nun, .Vav],
    [.Mem, .Alef, .Vav, .Yod, .Bet],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Nun, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .Vav],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Vav, .Ayin, .Zayin, .Vav],
    [.Vav, .Alef, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Zayin, .Bet, .Yod, .Vav]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 96 ∧ verseTotal .Hebrew v0_206 = 4547 := ⟨rfl, rfl⟩

/-- Ezra 8:23 (Pym 32, 2082). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tsadi, .Vav, .Mem, .He],
    [.Vav, .Nun, .Bet, .Qof, .Shin, .He],
    [.Mem, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Ayin, .Tav, .Resh],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 32 ∧ verseTotal .Hebrew v0_207 = 2082 := ⟨rfl, rfl⟩

/-- Ezra 8:24 (Pym 50, 3420). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Dalet, .Yod, .Lamed, .He],
    [.Mem, .Shin, .Resh, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Shin, .Resh, .Bet, .Yod, .He],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Mem, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 50 ∧ verseTotal .Hebrew v0_208 = 3420 := ⟨rfl, rfl⟩

/-- Ezra 8:25 (Pym 81, 5495). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Qof, .Vav, .Lamed, .He],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .He, .Resh, .Yod, .Mem, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Tsadi, .Yod, .Vav],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 81 ∧ verseTotal .Hebrew v0_209 = 5495 := ⟨rfl, rfl⟩

/-- Ezra 8:26 (Pym 56, 3389). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Qof, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Alef, .He],
    [.Lamed, .Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Mem, .Alef, .He],
    [.Kaf, .Kaf, .Resh]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 56 ∧ verseTotal .Hebrew v0_210 = 3389 := ⟨rfl, rfl⟩

/-- Ezra 8:27 (Pym 53, 3291). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Resh, .Yod],
    [.Zayin, .He, .Bet],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Dalet, .Resh, .Kaf, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Mem, .Tsadi, .He, .Bet],
    [.Tet, .Vav, .Bet, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Het, .Mem, .Vav, .Dalet, .Tav],
    [.Kaf, .Zayin, .He, .Bet]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 53 ∧ verseTotal .Hebrew v0_211 = 3291 := ⟨rfl, rfl⟩

/-- Ezra 8:28 (Pym 58, 2576). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Vav, .He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Zayin, .He, .Bet],
    [.Nun, .Dalet, .Bet, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 58 ∧ verseTotal .Hebrew v0_212 = 2576 := ⟨rfl, rfl⟩

/-- Ezra 8:29 (Pym 70, 6067). -/
def v0_213 : VerseOf .Hebrew := [
    [.Shin, .Qof, .Dalet, .Vav],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Ayin, .Dalet],
    [.Tav, .Shin, .Qof, .Lamed, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Resh, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 70 ∧ verseTotal .Hebrew v0_213 = 6067 := ⟨rfl, rfl⟩

/-- Ezra 8:30 (Pym 58, 2350). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Bet, .Lamed, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Shin, .Qof, .Lamed],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Zayin, .He, .Bet],
    [.Vav, .He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 58 ∧ verseTotal .Hebrew v0_214 = 2350 := ⟨rfl, rfl⟩

/-- Ezra 8:31 (Pym 84, 5054). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Ayin, .He],
    [.Mem, .Nun, .He, .Resh],
    [.Alef, .He, .Vav, .Alef],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .Yod, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Mem, .Kaf, .PeFinal],
    [.Alef, .Vav, .Yod, .Bet],
    [.Vav, .Alef, .Vav, .Resh, .Bet],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 84 ∧ verseTotal .Hebrew v0_215 = 5054 := ⟨rfl, rfl⟩

/-- Ezra 8:32 (Pym 25, 2084). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Bet, .Vav, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Nun, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 25 ∧ verseTotal .Hebrew v0_216 = 2084 := ⟨rfl, rfl⟩

/-- Ezra 8:33 (Pym 110, 4492). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Nun, .Shin, .Qof, .Lamed],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Zayin, .He, .Bet],
    [.Vav, .He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Mem, .Resh, .Mem, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Nun, .Vav, .Ayin, .Dalet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Vav, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 110 ∧ verseTotal .Hebrew v0_217 = 4492 := ⟨rfl, rfl⟩

/-- Ezra 8:34 (Pym 32, 2390). -/
def v0_218 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Kaf, .Lamed],
    [.He, .Mem, .Shin, .Qof, .Lamed],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 32 ∧ verseTotal .Hebrew v0_218 = 2390 := ⟨rfl, rfl⟩

/-- Ezra 8:35 (Pym 115, 8662). -/
def v0_219 : VerseOf .Hebrew := [
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .He, .Shin, .Bet, .Yod],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.He, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Tsadi, .Pe, .Yod, .Resh, .Yod],
    [.Het, .Tet, .Alef, .Tav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.He, .Kaf, .Lamed],
    [.Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 115 ∧ verseTotal .Hebrew v0_219 = 8662 := ⟨rfl, rfl⟩

/-- Ezra 8:36 (Pym 62, 4987). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Tav, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Pe, .Het, .Vav, .Vav, .Tav],
    [.Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 62 ∧ verseTotal .Hebrew v0_220 = 4987 := ⟨rfl, rfl⟩

/-- Ezra 9:1 (Pym 114, 6459). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed, .He],
    [.Nun, .Gimel, .Shin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Bet, .Dalet, .Lamed, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Kaf, .Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Het, .Tav, .Yod],
    [.He, .Pe, .Resh, .Zayin, .Yod],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.He, .Ayin, .Mem, .Nun, .Yod],
    [.He, .Mem, .Alef, .Bet, .Yod],
    [.He, .Mem, .Tsadi, .Resh, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 114 ∧ verseTotal .Hebrew v0_221 = 6459 := ⟨rfl, rfl⟩

/-- Ezra 9:2 (Pym 79, 5241). -/
def v0_222 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Shin, .Alef, .Vav],
    [.Mem, .Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .He, .Tav, .Ayin, .Resh, .Bet, .Vav],
    [.Zayin, .Resh, .Ayin],
    [.He, .Qof, .Dalet, .Shin],
    [.Bet, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Yod, .Dalet],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .Gimel, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Mem, .Ayin, .Lamed],
    [.He, .Zayin, .He],
    [.Resh, .Alef, .Shin, .Vav, .Nun, .He]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 79 ∧ verseTotal .Hebrew v0_222 = 5241 := ⟨rfl, rfl⟩

/-- Ezra 9:3 (Pym 61, 4736). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Qof, .Resh, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Vav, .Mem, .Ayin, .Yod, .Lamed, .Yod],
    [.Vav, .Alef, .Mem, .Resh, .Tet, .He],
    [.Mem, .Shin, .Ayin, .Resh],
    [.Resh, .Alef, .Shin, .Yod],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Bet, .He],
    [.Mem, .Shin, .Vav, .Mem, .MemFinal]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 61 ∧ verseTotal .Hebrew v0_223 = 4736 := ⟨rfl, rfl⟩

/-- Ezra 9:4 (Pym 61, 3244). -/
def v0_224 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod],
    [.Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.Het, .Resh, .Dalet],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Yod, .Shin, .Bet],
    [.Mem, .Shin, .Vav, .Mem, .MemFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Nun, .Het, .Tav],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 61 ∧ verseTotal .Hebrew v0_224 = 3244 := ⟨rfl, rfl⟩

/-- Ezra 9:5 (Pym 68, 4325). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Nun, .Het, .Tav],
    [.He, .Ayin, .Resh, .Bet],
    [.Qof, .Mem, .Tav, .Yod],
    [.Mem, .Tav, .Ayin, .Nun, .Yod, .Tav, .Yod],
    [.Vav, .Bet, .Qof, .Resh, .Ayin, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Vav, .Mem, .Ayin, .Yod, .Lamed, .Yod],
    [.Vav, .Alef, .Kaf, .Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod],
    [.Vav, .Alef, .Pe, .Resh, .Shin, .He],
    [.Kaf, .Pe, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 68 ∧ verseTotal .Hebrew v0_225 = 4325 := ⟨rfl, rfl⟩

/-- Ezra 9:6 (Pym 74, 4943). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Bet, .Shin, .Tav, .Yod],
    [.Vav, .Nun, .Kaf, .Lamed, .Mem, .Tav, .Yod],
    [.Lamed, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Pe, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Resh, .Bet, .Vav],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Resh, .Alef, .Shin],
    [.Vav, .Alef, .Shin, .Mem, .Tav, .Nun, .Vav],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Lamed, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 74 ∧ verseTotal .Hebrew v0_226 = 4943 := ⟨rfl, rfl⟩

/-- Ezra 9:7 (Pym 106, 5098). -/
def v0_227 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Mem, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Bet, .Alef, .Shin, .Mem, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Bet, .Ayin, .Vav, .Nun, .Tav, .Yod, .Nun, .Vav],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .Nun, .Vav],
    [.Kaf, .He, .Nun, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Shin, .Bet, .Yod],
    [.Vav, .Bet, .Bet, .Zayin, .He],
    [.Vav, .Bet, .Bet, .Shin, .Tav],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Kaf, .He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 106 ∧ verseTotal .Hebrew v0_227 = 5098 := ⟨rfl, rfl⟩

/-- Ezra 9:8 (Pym 102, 7197). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Resh, .Gimel, .Ayin],
    [.He, .Yod, .Tav, .He],
    [.Tav, .Het, .Nun, .He],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .He],
    [.Vav, .Lamed, .Tav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Yod, .Tav, .Dalet],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .He, .Alef, .Yod, .Resh],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Tav, .Tav, .Nun, .Vav],
    [.Mem, .Het, .Yod, .He],
    [.Mem, .Ayin, .Tet],
    [.Bet, .Ayin, .Bet, .Dalet, .Tav, .Nun, .Vav]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 102 ∧ verseTotal .Hebrew v0_228 = 7197 := ⟨rfl, rfl⟩

/-- Ezra 9:9 (Pym 120, 7109). -/
def v0_229 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Bet, .Ayin, .Bet, .Dalet, .Tav, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Tet],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Pe, .Resh, .Samekh],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Het, .Yod, .He],
    [.Lamed, .Resh, .Vav, .Mem, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Het, .Resh, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Tav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Gimel, .Dalet, .Resh],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 120 ∧ verseTotal .Hebrew v0_229 = 7109 := ⟨rfl, rfl⟩

/-- Ezra 9:10 (Pym 36, 2277). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .He],
    [.Nun, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 36 ∧ verseTotal .Hebrew v0_230 = 2277 := ⟨rfl, rfl⟩

/-- Ezra 9:11 (Pym 97, 7639). -/
def v0_231 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Dalet, .He],
    [.He, .Yod, .Alef],
    [.Bet, .Nun, .Dalet, .Tav],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Bet, .Tav, .Vav, .Ayin, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef, .Vav, .He],
    [.Mem, .Pe, .He],
    [.Alef, .Lamed],
    [.Pe, .He],
    [.Bet, .Tet, .Mem, .Alef, .Tav, .MemFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 97 ∧ verseTotal .Hebrew v0_231 = 7639 := ⟨rfl, rfl⟩

/-- Ezra 9:12 (Pym 109, 8727). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Alef, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Dalet, .Resh, .Shin, .Vav],
    [.Shin, .Lamed, .Mem, .MemFinal],
    [.Vav, .Tet, .Vav, .Bet, .Tav, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Zayin, .Qof, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Tet, .Vav, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Vav, .Resh, .Shin, .Tav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 109 ∧ verseTotal .Hebrew v0_232 = 8727 := ⟨rfl, rfl⟩

/-- Ezra 9:13 (Pym 82, 5185). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Mem, .Ayin, .Shin, .Yod, .Nun, .Vav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Shin, .Mem, .Tav, .Nun, .Vav],
    [.He, .Gimel, .Dalet, .Lamed, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Het, .Shin, .Kaf, .Tav],
    [.Lamed, .Mem, .Tet, .He],
    [.Mem, .Ayin, .Vav, .Nun, .Nun, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Lamed, .Nun, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .He],
    [.Kaf, .Zayin, .Alef, .Tav]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 82 ∧ verseTotal .Hebrew v0_233 = 5185 := ⟨rfl, rfl⟩

/-- Ezra 9:14 (Pym 67, 5091). -/
def v0_234 : VerseOf .Hebrew := [
    [.He, .Nun, .Shin, .Vav, .Bet],
    [.Lamed, .He, .Pe, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Lamed, .He, .Tav, .Het, .Tav, .NunFinal],
    [.Bet, .Ayin, .Mem, .Yod],
    [.He, .Tav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Alef, .Nun, .PeFinal],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .He],
    [.Lamed, .Alef, .Yod, .NunFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Vav, .Pe, .Lamed, .Yod, .Tet, .He]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 67 ∧ verseTotal .Hebrew v0_234 = 5091 := ⟨rfl, rfl⟩

/-- Ezra 9:15 (Pym 78, 4141). -/
def v0_235 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Alef, .Resh, .Nun, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .He],
    [.Kaf, .He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Nun, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Alef, .Shin, .Mem, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Ayin, .Mem, .Vav, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 78 ∧ verseTotal .Hebrew v0_235 = 4141 := ⟨rfl, rfl⟩

/-- Ezra 10:1 (Pym 95, 5579). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.Vav, .Kaf, .He, .Tav, .Vav, .Dalet, .Tav, .Vav],
    [.Bet, .Kaf, .He],
    [.Vav, .Mem, .Tav, .Nun, .Pe, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .He, .Lamed],
    [.Resh, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Kaf, .Vav],
    [.He, .Ayin, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Bet, .Kaf, .He]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 95 ∧ verseTotal .Hebrew v0_236 = 5579 := ⟨rfl, rfl⟩

/-- Ezra 10:2 (Pym 94, 5781). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Shin, .Kaf, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Het, .Yod, .Alef, .Lamed],
    [.Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .Zayin, .Resh, .Alef],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Ayin, .Lamed, .Nun, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Shin, .Bet],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Yod, .Vav, .Tav],
    [.Mem, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Shin],
    [.Mem, .Qof, .Vav, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 94 ∧ verseTotal .Hebrew v0_237 = 5781 := ⟨rfl, rfl⟩

/-- Ezra 10:3 (Pym 76, 5235). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Nun, .Kaf, .Resh, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Vav, .Lamed, .Dalet],
    [.Mem, .He, .MemFinal],
    [.Bet, .Ayin, .Tsadi, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .He, .Het, .Resh, .Dalet, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Tav, .Vav, .Resh, .He],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 76 ∧ verseTotal .Hebrew v0_238 = 5235 := ⟨rfl, rfl⟩

/-- Ezra 10:4 (Pym 29, 1264). -/
def v0_239 : VerseOf .Hebrew := [
    [.Qof, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Mem, .KafFinal],
    [.Het, .Zayin, .Qof],
    [.Vav, .Ayin, .Shin, .He]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 29 ∧ verseTotal .Hebrew v0_239 = 1264 := ⟨rfl, rfl⟩

/-- Ezra 10:5 (Pym 55, 3994). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Vav]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 55 ∧ verseTotal .Hebrew v0_240 = 3994 := ⟨rfl, rfl⟩

/-- Ezra 10:6 (Pym 86, 4718). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Lamed, .Shin, .Kaf, .Tav],
    [.Yod, .He, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Tav, .He],
    [.Kaf, .Yod],
    [.Mem, .Tav, .Alef, .Bet, .Lamed],
    [.Ayin, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 86 ∧ verseTotal .Hebrew v0_241 = 4718 := ⟨rfl, rfl⟩

/-- Ezra 10:7 (Pym 45, 2068). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Yod, .Resh, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Lamed, .He, .Qof, .Bet, .TsadiFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 45 ∧ verseTotal .Hebrew v0_242 = 2068 := ⟨rfl, rfl⟩

/-- Ezra 10:8 (Pym 66, 4253). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Lamed, .Shin, .Lamed, .Shin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Ayin, .Tsadi, .Tav],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Yod, .Het, .Resh, .MemFinal],
    [.Kaf, .Lamed],
    [.Resh, .Kaf, .Vav, .Shin, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Bet, .Dalet, .Lamed],
    [.Mem, .Qof, .He, .Lamed],
    [.He, .Gimel, .Vav, .Lamed, .He]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 66 ∧ verseTotal .Hebrew v0_243 = 4253 := ⟨rfl, rfl⟩

/-- Ezra 10:9 (Pym 106, 6958). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Shin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Shin],
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod],
    [.Bet, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Resh, .Het, .Vav, .Bet],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Resh, .Ayin, .Yod, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Vav, .Mem, .He, .Gimel, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 106 ∧ verseTotal .Hebrew v0_244 = 6958 := ⟨rfl, rfl⟩

/-- Ezra 10:10 (Pym 62, 5251). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Tav, .MemFinal],
    [.Vav, .Tav, .Shin, .Yod, .Bet, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Yod, .Vav, .Tav],
    [.Lamed, .He, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Mem, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 62 ∧ verseTotal .Hebrew v0_245 = 5251 := ⟨rfl, rfl⟩

/-- Ezra 10:11 (Pym 64, 4362). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Tav, .Nun, .Vav],
    [.Tav, .Vav, .Dalet, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Resh, .Tsadi, .Vav, .Nun, .Vav],
    [.Vav, .He, .Bet, .Dalet, .Lamed, .Vav],
    [.Mem, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Nun, .Kaf, .Resh, .Yod, .Vav, .Tav]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 64 ∧ verseTotal .Hebrew v0_246 = 4362 := ⟨rfl, rfl⟩

/-- Ezra 10:12 (Pym 42, 2072). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .NunFinal],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 42 ∧ verseTotal .Hebrew v0_247 = 2072 := ⟨rfl, rfl⟩

/-- Ezra 10:13 (Pym 75, 3287). -/
def v0_248 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Vav, .He, .Ayin, .Tav],
    [.Gimel, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Kaf, .Het],
    [.Lamed, .Ayin, .Mem, .Vav, .Dalet],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Vav, .He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Alef],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Resh, .Bet, .Yod, .Nun, .Vav],
    [.Lamed, .Pe, .Shin, .Ayin],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 75 ∧ verseTotal .Hebrew v0_248 = 3287 := ⟨rfl, rfl⟩

/-- Ezra 10:14 (Pym 114, 6655). -/
def v0_249 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Nun, .Alef],
    [.Shin, .Resh, .Yod, .Nun, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Resh, .Yod, .Nun, .Vav],
    [.He, .He, .Shin, .Yod, .Bet],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Yod, .Vav, .Tav],
    [.Yod, .Bet, .Alef],
    [.Lamed, .Ayin, .Tav, .Yod, .MemFinal],
    [.Mem, .Zayin, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Vav, .Shin, .Pe, .Tet, .Yod, .He],
    [.Ayin, .Dalet],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Het, .Resh, .Vav, .NunFinal],
    [.Alef, .PeFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 114 ∧ verseTotal .Hebrew v0_249 = 6655 := ⟨rfl, rfl⟩

/-- Ezra 10:15 (Pym 53, 3734). -/
def v0_250 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .He, .Alef, .Lamed],
    [.Vav, .Yod, .Het, .Zayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Tav, .Qof, .Vav, .He],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal],
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.He, .Lamed, .Vav, .Yod],
    [.Ayin, .Zayin, .Resh, .MemFinal]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 53 ∧ verseTotal .Hebrew v0_250 = 3734 := ⟨rfl, rfl⟩

/-- Ezra 10:16 (Pym 92, 6137). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Bet, .Dalet, .Lamed, .Vav],
    [.Ayin, .Zayin, .Resh, .Alef],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Vav, .Kaf, .Lamed, .MemFinal],
    [.Bet, .Shin, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Lamed, .Dalet, .Resh, .Yod, .Vav, .Shin],
    [.He, .Dalet, .Bet, .Resh]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 92 ∧ verseTotal .Hebrew v0_251 = 6137 := ⟨rfl, rfl⟩

/-- Ezra 10:17 (Pym 47, 2986). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .He, .Shin, .Yod, .Bet, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Yod, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 47 ∧ verseTotal .Hebrew v0_252 = 2986 := ⟨rfl, rfl⟩

/-- Ezra 10:18 (Pym 76, 4105). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Yod, .Bet, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Yod, .Vav, .Tav],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Vav, .Ayin],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Tsadi, .Dalet, .Qof],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.Vav, .Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Resh, .Yod, .Bet],
    [.Vav, .Gimel, .Dalet, .Lamed, .Yod, .He]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 76 ∧ verseTotal .Hebrew v0_253 = 4105 := ⟨rfl, rfl⟩

/-- Ezra 10:19 (Pym 38, 2533). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Yod, .Dalet, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Yod, .Lamed],
    [.Tsadi, .Alef, .NunFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Mem, .Tav, .MemFinal]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 38 ∧ verseTotal .Hebrew v0_254 = 2533 := ⟨rfl, rfl⟩

/-- Ezra 10:20 (Pym 18, 501). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Alef, .Mem, .Resh],
    [.Het, .Nun, .Nun, .Yod],
    [.Vav, .Zayin, .Bet, .Dalet, .Yod, .He]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 18 ∧ verseTotal .Hebrew v0_255 = 501 := ⟨rfl, rfl⟩

/-- Ezra 10:21 (Pym 35, 1427). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Het, .Resh, .MemFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.Vav, .Alef, .Lamed, .Yod, .He],
    [.Vav, .Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Yod, .Het, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Zayin, .Yod, .He]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 35 ∧ verseTotal .Hebrew v0_256 = 1427 := ⟨rfl, rfl⟩

/-- Ezra 10:22 (Pym 45, 2737). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Alef, .Lamed, .Yod, .Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Vav, .Alef, .Lamed, .Ayin, .Shin, .He]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 45 ∧ verseTotal .Hebrew v0_257 = 2737 := ⟨rfl, rfl⟩

/-- Ezra 10:23 (Pym 48, 1812). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Vav, .Shin, .Mem, .Ayin, .Yod],
    [.Vav, .Qof, .Lamed, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Qof, .Lamed, .Yod, .Tet, .Alef],
    [.Pe, .Tav, .Het, .Yod, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 48 ∧ verseTotal .Hebrew v0_258 = 1812 := ⟨rfl, rfl⟩

/-- Ezra 10:24 (Pym 37, 2643). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Vav, .Mem, .NunFinal],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .MemFinal],
    [.Vav, .Tet, .Lamed, .MemFinal],
    [.Vav, .Alef, .Vav, .Resh, .Yod]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 37 ∧ verseTotal .Hebrew v0_259 = 2643 := ⟨rfl, rfl⟩

/-- Ezra 10:25 (Pym 52, 2387). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Bet, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .Shin],
    [.Resh, .Mem, .Yod, .He],
    [.Vav, .Yod, .Zayin, .Yod, .He],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .He],
    [.Vav, .Mem, .Yod, .Mem, .NunFinal],
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .He],
    [.Vav, .Bet, .Nun, .Yod, .He]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 52 ∧ verseTotal .Hebrew v0_260 = 2387 := ⟨rfl, rfl⟩

/-- Ezra 10:26 (Pym 41, 1876). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Vav, .Yod, .Het, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Yod, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Lamed, .Yod, .He]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 41 ∧ verseTotal .Hebrew v0_261 = 1876 := ⟨rfl, rfl⟩

/-- Ezra 10:27 (Pym 43, 2339). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Zayin, .Tav, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Vav, .Ayin, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Vav, .Yod, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Zayin, .Bet, .Dalet],
    [.Vav, .Ayin, .Zayin, .Yod, .Zayin, .Alef]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 43 ∧ verseTotal .Hebrew v0_262 = 2339 := ⟨rfl, rfl⟩

/-- Ezra 10:28 (Pym 26, 903). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Bet, .Bet, .Yod],
    [.Yod, .He, .Vav, .Het, .Nun, .NunFinal],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Zayin, .Bet, .Yod],
    [.Ayin, .Tav, .Lamed, .Yod]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 26 ∧ verseTotal .Hebrew v0_263 = 903 := ⟨rfl, rfl⟩

/-- Ezra 10:29 (Pym 34, 2082). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Mem, .Shin, .Lamed, .MemFinal],
    [.Mem, .Lamed, .Vav, .KafFinal],
    [.Vav, .Ayin, .Dalet, .Yod, .He],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Shin, .Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Vav, .Tav]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 34 ∧ verseTotal .Hebrew v0_264 = 2082 := ⟨rfl, rfl⟩

/-- Ezra 10:30 (Pym 49, 2481). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Pe, .Het, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Dalet, .Nun, .Alef],
    [.Vav, .Kaf, .Lamed, .Lamed],
    [.Bet, .Nun, .Yod, .He],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Bet, .Tsadi, .Lamed, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Vav, .Yod],
    [.Vav, .Mem, .Nun, .Shin, .He]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 49 ∧ verseTotal .Hebrew v0_265 = 2481 := ⟨rfl, rfl⟩

/-- Ezra 10:31 (Pym 32, 1955). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Het, .Resh, .MemFinal],
    [.Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Yod, .Shin, .Yod, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 32 ∧ verseTotal .Hebrew v0_266 = 1955 := ⟨rfl, rfl⟩

/-- Ezra 10:32 (Pym 14, 803). -/
def v0_267 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .Lamed, .Vav, .KafFinal],
    [.Shin, .Mem, .Resh, .Yod, .He]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 14 ∧ verseTotal .Hebrew v0_267 = 803 := ⟨rfl, rfl⟩

/-- Ezra 10:33 (Pym 36, 3043). -/
def v0_268 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Nun, .Yod],
    [.Het, .Shin, .MemFinal],
    [.Mem, .Tav, .Nun, .Yod],
    [.Mem, .Tav, .Tav, .He],
    [.Zayin, .Bet, .Dalet],
    [.Alef, .Lamed, .Yod, .Pe, .Lamed, .Tet],
    [.Yod, .Resh, .Mem, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Shin, .Mem, .Ayin, .Yod]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 36 ∧ verseTotal .Hebrew v0_268 = 3043 := ⟨rfl, rfl⟩

/-- Ezra 10:34 (Pym 20, 682). -/
def v0_269 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Mem, .Ayin, .Dalet, .Yod],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Vav, .Alef, .Vav, .Alef, .Lamed]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 20 ∧ verseTotal .Hebrew v0_269 = 682 := ⟨rfl, rfl⟩

/-- Ezra 10:35 (Pym 12, 153). -/
def v0_270 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .He],
    [.Bet, .Dalet, .Yod, .He],
    [.Kaf, .Lamed, .He, .Yod]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 12 ∧ verseTotal .Hebrew v0_270 = 153 := ⟨rfl, rfl⟩

/-- Ezra 10:36 (Pym 15, 1110). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Yod, .He],
    [.Mem, .Resh, .Mem, .Vav, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Yod, .Bet]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 15 ∧ verseTotal .Hebrew v0_271 = 1110 := ⟨rfl, rfl⟩

/-- Ezra 10:37 (Pym 14, 1397). -/
def v0_272 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Nun, .Yod, .He],
    [.Mem, .Tav, .Nun, .Yod],
    [.Vav, .Yod, .Ayin, .Shin, .Vav]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 14 ∧ verseTotal .Hebrew v0_272 = 1397 := ⟨rfl, rfl⟩

/-- Ezra 10:38 (Pym 13, 562). -/
def v0_273 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Vav, .Bet, .Nun, .Vav, .Yod],
    [.Shin, .Mem, .Ayin, .Yod]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 13 ∧ verseTotal .Hebrew v0_273 = 562 := ⟨rfl, rfl⟩

/-- Ezra 10:39 (Pym 15, 992). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .He],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Ayin, .Dalet, .Yod, .He]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 15 ∧ verseTotal .Hebrew v0_274 = 992 := ⟨rfl, rfl⟩

/-- Ezra 10:40 (Pym 12, 1246). -/
def v0_275 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Nun, .Dalet, .Bet, .Yod],
    [.Shin, .Shin, .Yod],
    [.Shin, .Resh, .Yod]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 12 ∧ verseTotal .Hebrew v0_275 = 1246 := ⟨rfl, rfl⟩

/-- Ezra 10:41 (Pym 17, 1260). -/
def v0_276 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .He, .Vav],
    [.Shin, .Mem, .Resh, .Yod, .He]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 17 ∧ verseTotal .Hebrew v0_276 = 1260 := ⟨rfl, rfl⟩

/-- Ezra 10:42 (Pym 13, 788). -/
def v0_277 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 13 ∧ verseTotal .Hebrew v0_277 = 788 := ⟨rfl, rfl⟩

/-- Ezra 10:43 (Pym 37, 1359). -/
def v0_278 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Nun, .Yod],
    [.Nun, .Bet, .Vav],
    [.Yod, .Ayin, .Yod, .Alef, .Lamed],
    [.Mem, .Tav, .Tav, .Yod, .He],
    [.Zayin, .Bet, .Dalet],
    [.Zayin, .Bet, .Yod, .Nun, .Alef],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .He]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 37 ∧ verseTotal .Hebrew v0_278 = 1359 := ⟨rfl, rfl⟩

/-- Ezra 10:44 (Pym 39, 2808). -/
def v0_279 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Nun, .Shin, .Alef, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .Yod, .Shin],
    [.Mem, .He, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 39 ∧ verseTotal .Hebrew v0_279 = 2808 := ⟨rfl, rfl⟩
