/-!
# The Tapestry — Tanakh 07-Judg, part 1 of 2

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


/-- Judges 1:1 (Pym 68, 3395). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Ayin, .Lamed, .He],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Bet, .Tav, .Het, .Lamed, .He],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 68 ∧ verseTotal .Hebrew v0_0 = 3395 := ⟨rfl, rfl⟩

/-- Judges 1:2 (Pym 35, 2067). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Ayin, .Lamed, .He],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 35 ∧ verseTotal .Hebrew v0_1 = 2067 := ⟨rfl, rfl⟩

/-- Judges 1:3 (Pym 76, 4112). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Ayin, .Lamed, .He],
    [.Alef, .Tav, .Yod],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed, .Yod],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .He],
    [.Bet, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed, .KafFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 76 ∧ verseTotal .Hebrew v0_2 = 4112 := ⟨rfl, rfl⟩

/-- Judges 1:4 (Pym 56, 3243). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal],
    [.Bet, .Bet, .Zayin, .Qof],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 56 ∧ verseTotal .Hebrew v0_3 = 3243 := ⟨rfl, rfl⟩

/-- Judges 1:5 (Pym 47, 2304). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Zayin, .Qof],
    [.Bet, .Bet, .Zayin, .Qof],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Bet, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Resh, .Zayin, .Yod]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 47 ∧ verseTotal .Hebrew v0_4 = 2304 := ⟨rfl, rfl⟩

/-- Judges 1:6 (Pym 54, 2727). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Samekh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Zayin, .Qof],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Het, .Zayin, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Tsadi, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .He, .Nun, .Vav, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 54 ∧ verseTotal .Hebrew v0_5 = 2727 := ⟨rfl, rfl⟩

/-- Judges 1:7 (Pym 102, 6944). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Zayin, .Qof],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Bet, .He, .Nun, .Vav, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Qof, .Tsadi, .Tsadi, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Mem, .Lamed, .Qof, .Tet, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .NunFinal],
    [.Shin, .Lamed, .MemFinal],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .MemFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 102 ∧ verseTotal .Hebrew v0_6 = 6944 := ⟨rfl, rfl⟩

/-- Judges 1:8 (Pym 56, 2984). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Yod, .Kaf, .Vav, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 56 ∧ verseTotal .Hebrew v0_7 = 2984 := ⟨rfl, rfl⟩

/-- Judges 1:9 (Pym 45, 1862). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.He, .He, .Resh],
    [.Vav, .He, .Nun, .Gimel, .Bet],
    [.Vav, .He, .Shin, .Pe, .Lamed, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 45 ∧ verseTotal .Hebrew v0_8 = 1862 := ⟨rfl, rfl⟩

/-- Judges 1:10 (Pym 73, 5184). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Shin, .MemFinal],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Qof, .Resh, .Yod, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Shin, .Shin, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Mem, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Lamed, .Mem, .Yod]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 73 ∧ verseTotal .Hebrew v0_9 = 5184 := ⟨rfl, rfl⟩

/-- Judges 1:11 (Pym 37, 2843). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Dalet, .Bet, .Yod, .Resh],
    [.Vav, .Shin, .MemFinal],
    [.Dalet, .Bet, .Yod, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Qof, .Resh, .Yod, .Tav],
    [.Samekh, .Pe, .Resh]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 37 ∧ verseTotal .Hebrew v0_10 = 2843 := ⟨rfl, rfl⟩

/-- Judges 1:12 (Pym 48, 4567). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.Qof, .Resh, .Yod, .Tav],
    [.Samekh, .Pe, .Resh],
    [.Vav, .Lamed, .Kaf, .Dalet, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Kaf, .Samekh, .He],
    [.Bet, .Tav, .Yod],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 48 ∧ verseTotal .Hebrew v0_11 = 4567 := ⟨rfl, rfl⟩

/-- Judges 1:13 (Pym 50, 3018). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He],
    [.Ayin, .Tav, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Qof, .Nun, .Zayin],
    [.Alef, .Het, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.He, .Qof, .Tet, .NunFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Kaf, .Samekh, .He],
    [.Bet, .Tav, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 50 ∧ verseTotal .Hebrew v0_12 = 3018 := ⟨rfl, rfl⟩

/-- Judges 1:14 (Pym 59, 3466). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Vav, .Alef, .He],
    [.Vav, .Tav, .Samekh, .Yod, .Tav, .He, .Vav],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Tav, .Tsadi, .Nun, .Het],
    [.Mem, .Ayin, .Lamed],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Kaf, .Lamed, .Bet],
    [.Mem, .He],
    [.Lamed, .KafFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 59 ∧ verseTotal .Hebrew v0_13 = 3466 := ⟨rfl, rfl⟩

/-- Judges 1:15 (Pym 72, 7632). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Bet, .He],
    [.Lamed, .Yod],
    [.Bet, .Resh, .Kaf, .He],
    [.Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Nun, .Tav, .Tav, .Nun, .Yod],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Lamed, .Yod],
    [.Gimel, .Lamed, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Tav],
    [.Gimel, .Lamed, .Tav],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Lamed, .Tav],
    [.Tav, .Het, .Tav, .Yod, .Tav]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 72 ∧ verseTotal .Hebrew v0_14 = 7632 := ⟨rfl, rfl⟩

/-- Judges 1:16 (Pym 69, 4663). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .Yod, .Nun, .Yod],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Lamed, .Vav],
    [.Mem, .Ayin, .Yod, .Resh],
    [.He, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Gimel, .Bet],
    [.Ayin, .Resh, .Dalet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 69 ∧ verseTotal .Hebrew v0_15 = 4663 := ⟨rfl, rfl⟩

/-- Judges 1:17 (Pym 67, 4812). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Tsadi, .Pe, .Tav],
    [.Vav, .Yod, .Het, .Resh, .Yod, .Mem, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Het, .Resh, .Mem, .He]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 67 ∧ verseTotal .Hebrew v0_16 = 4812 := ⟨rfl, rfl⟩

/-- Judges 1:18 (Pym 56, 3669). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .He],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed, .He]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 56 ∧ verseTotal .Hebrew v0_17 = 3669 := ⟨rfl, rfl⟩

/-- Judges 1:19 (Pym 56, 3731). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Shin],
    [.Alef, .Tav],
    [.He, .He, .Resh],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Ayin, .Mem, .Qof],
    [.Kaf, .Yod],
    [.Resh, .Kaf, .Bet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 56 ∧ verseTotal .Hebrew v0_18 = 3731 := ⟨rfl, rfl⟩

/-- Judges 1:20 (Pym 47, 4518). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Kaf, .Lamed, .Bet],
    [.Alef, .Tav],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Vav, .Resh, .Shin],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Shin, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Ayin, .Nun, .Qof]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 47 ∧ verseTotal .Hebrew v0_19 = 4518 := ⟨rfl, rfl⟩

/-- Judges 1:21 (Pym 70, 3936). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Yod, .Shin, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 70 ∧ verseTotal .Hebrew v0_20 = 3936 := ⟨rfl, rfl⟩

/-- Judges 1:22 (Pym 29, 1403). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .MemFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 29 ∧ verseTotal .Hebrew v0_21 = 1403 := ⟨rfl, rfl⟩

/-- Judges 1:23 (Pym 34, 2529). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Yod, .Resh, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Vav, .Zayin]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 34 ∧ verseTotal .Hebrew v0_22 = 2529 := ⟨rfl, rfl⟩

/-- Judges 1:24 (Pym 61, 3602). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.He, .Resh, .Alef, .Nun, .Vav],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Mem, .Bet, .Vav, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Ayin, .Mem, .KafFinal],
    [.Het, .Samekh, .Dalet]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 61 ∧ verseTotal .Hebrew v0_23 = 3602 := ⟨rfl, rfl⟩

/-- Judges 1:25 (Pym 53, 4408). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Bet, .Vav, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav, .Vav],
    [.Shin, .Lamed, .Het, .Vav]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 53 ∧ verseTotal .Hebrew v0_24 = 4408 := ⟨rfl, rfl⟩

/-- Judges 1:26 (Pym 49, 2698). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Vav, .Zayin],
    [.He, .Vav, .Alef],
    [.Shin, .Mem, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 49 ∧ verseTotal .Hebrew v0_25 = 2698 := ⟨rfl, rfl⟩

/-- Judges 1:27 (Pym 127, 11752). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Tav, .Ayin, .Nun, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Mem, .Gimel, .Dalet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 127 ∧ verseTotal .Hebrew v0_26 = 11752 := ⟨rfl, rfl⟩

/-- Judges 1:28 (Pym 43, 2894). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Lamed, .Mem, .Samekh],
    [.Vav, .He, .Vav, .Resh, .Yod, .Shin],
    [.Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin, .Vav]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 43 ∧ verseTotal .Hebrew v0_27 = 2894 := ⟨rfl, rfl⟩

/-- Judges 1:29 (Pym 49, 3075). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Gimel, .Zayin, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Bet, .Gimel, .Zayin, .Resh]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 49 ∧ verseTotal .Hebrew v0_28 = 3075 := ⟨rfl, rfl⟩

/-- Judges 1:30 (Pym 59, 3591). -/
def v0_29 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Qof, .Tet, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Nun, .He, .Lamed, .Lamed],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Mem, .Samekh]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 59 ∧ verseTotal .Hebrew v0_29 = 3591 := ⟨rfl, rfl⟩

/-- Judges 1:31 (Pym 67, 5329). -/
def v0_30 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Ayin, .Kaf, .Vav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Lamed, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Kaf, .Zayin, .Yod, .Bet],
    [.Vav, .Alef, .Tav],
    [.Het, .Lamed, .Bet, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Pe, .Yod, .Qof],
    [.Vav, .Alef, .Tav],
    [.Resh, .Het, .Bet]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 67 ∧ verseTotal .Hebrew v0_30 = 5329 := ⟨rfl, rfl⟩

/-- Judges 1:32 (Pym 37, 2549). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Alef, .Shin, .Resh, .Yod],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin, .Vav]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 37 ∧ verseTotal .Hebrew v0_31 = 2549 := ⟨rfl, rfl⟩

/-- Judges 1:33 (Pym 86, 8547). -/
def v0_32 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Nun, .Tav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Bet, .Yod, .Tav],
    [.Ayin, .Nun, .Tav],
    [.He, .Yod, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Samekh]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 86 ∧ verseTotal .Hebrew v0_32 = 8547 := ⟨rfl, rfl⟩

/-- Judges 1:34 (Pym 38, 2579). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Het, .Tsadi, .Vav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.He, .He, .Resh, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Lamed, .Ayin, .Mem, .Qof]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 38 ∧ verseTotal .Hebrew v0_33 = 2579 := ⟨rfl, rfl⟩

/-- Judges 1:35 (Pym 56, 3256). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .He, .Resh],
    [.Het, .Resh, .Samekh],
    [.Bet, .Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.Vav, .Bet, .Shin, .Ayin, .Lamed, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Kaf, .Bet, .Dalet],
    [.Yod, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Mem, .Samekh]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 56 ∧ verseTotal .Hebrew v0_34 = 3256 := ⟨rfl, rfl⟩

/-- Judges 1:36 (Pym 31, 1266). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Mem, .Mem, .Ayin, .Lamed, .He],
    [.Ayin, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .He, .Samekh, .Lamed, .Ayin],
    [.Vav, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 31 ∧ verseTotal .Hebrew v0_35 = 1266 := ⟨rfl, rfl⟩

/-- Judges 2:1 (Pym 99, 6208). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Alef, .Lamed],
    [.He, .Bet, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Pe, .Resh],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 99 ∧ verseTotal .Hebrew v0_36 = 6208 := ⟨rfl, rfl⟩

/-- Judges 2:2 (Pym 65, 6949). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Resh, .Tav, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Tav, .Tav, .Tsadi, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Bet, .Qof, .Lamed, .Yod],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 65 ∧ verseTotal .Hebrew v0_37 = 6949 := ⟨rfl, rfl⟩

/-- Judges 2:3 (Pym 55, 2907). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Gimel, .Resh, .Shin],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Tsadi, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Vav, .Qof, .Shin]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 55 ∧ verseTotal .Hebrew v0_38 = 2907 := ⟨rfl, rfl⟩

/-- Judges 2:4 (Pym 59, 2820). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Kaf, .Vav]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 59 ∧ verseTotal .Hebrew v0_39 = 2820 := ⟨rfl, rfl⟩

/-- Judges 2:5 (Pym 34, 1378). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 34 ∧ verseTotal .Hebrew v0_40 = 1378 := ⟨rfl, rfl⟩

/-- Judges 2:6 (Pym 47, 4398). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Nun, .Het, .Lamed, .Tav, .Vav],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 47 ∧ verseTotal .Hebrew v0_41 = 4398 := ⟨rfl, rfl⟩

/-- Judges 2:7 (Pym 95, 6023). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.He, .Ayin, .MemFinal],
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
    [.Yod, .He, .Vav, .Shin, .Vav, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 95 ∧ verseTotal .Hebrew v0_42 = 6023 := ⟨rfl, rfl⟩

/-- Judges 2:8 (Pym 34, 2181). -/
def v0_43 : VerseOf .Hebrew := [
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
theorem v0_43_pair : verseCount .Hebrew v0_43 = 34 ∧ verseTotal .Hebrew v0_43 = 2181 := ⟨rfl, rfl⟩

/-- Judges 2:9 (Pym 47, 3846). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Bet, .Tav, .Mem, .Nun, .Tav],
    [.Het, .Resh, .Samekh],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .He, .Resh],
    [.Gimel, .Ayin, .Shin]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 47 ∧ verseTotal .Hebrew v0_44 = 3846 := ⟨rfl, rfl⟩

/-- Judges 2:10 (Pym 79, 5189). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Vav, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Resh],
    [.Alef, .Het, .Resh],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 79 ∧ verseTotal .Hebrew v0_45 = 5189 := ⟨rfl, rfl⟩

/-- Judges 2:11 (Pym 41, 2495). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 41 ∧ verseTotal .Hebrew v0_46 = 2495 := ⟨rfl, rfl⟩

/-- Judges 2:12 (Pym 103, 5666). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Kaf, .Ayin, .Samekh, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 103 ∧ verseTotal .Hebrew v0_47 = 5666 := ⟨rfl, rfl⟩

/-- Judges 2:13 (Pym 30, 2170). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Vav, .Lamed, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 30 ∧ verseTotal .Hebrew v0_48 = 2170 := ⟨rfl, rfl⟩

/-- Judges 2:14 (Pym 83, 3726). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Samekh, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Mem, .Kaf, .Resh, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 83 ∧ verseTotal .Hebrew v0_49 = 3726 := ⟨rfl, rfl⟩

/-- Judges 2:15 (Pym 63, 3696). -/
def v0_50 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Bet, .MemFinal],
    [.Lamed, .Resh, .Ayin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 63 ∧ verseTotal .Hebrew v0_50 = 3696 := ⟨rfl, rfl⟩

/-- Judges 2:16 (Pym 29, 1538). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .Vav, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Shin, .Samekh, .Yod, .He, .MemFinal]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 29 ∧ verseTotal .Hebrew v0_51 = 1538 := ⟨rfl, rfl⟩

/-- Judges 2:17 (Pym 89, 5759). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Pe, .Tet, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Zayin, .Nun, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Samekh, .Resh, .Vav],
    [.Mem, .He, .Resh],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 89 ∧ verseTotal .Hebrew v0_52 = 5759 := ⟨rfl, rfl⟩

/-- Judges 2:18 (Pym 92, 3687). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.He, .Qof, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.He, .Shin, .Pe, .Tet],
    [.Vav, .He, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Shin, .Vav, .Pe, .Tet],
    [.Kaf, .Yod],
    [.Yod, .Nun, .Het, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Nun, .Alef, .Qof, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Lamed, .Het, .Tsadi, .Yod, .He, .MemFinal],
    [.Vav, .Dalet, .Het, .Qof, .Yod, .He, .MemFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 92 ∧ verseTotal .Hebrew v0_53 = 3687 := ⟨rfl, rfl⟩

/-- Judges 2:19 (Pym 89, 5983). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Shin, .Vav, .Pe, .Tet],
    [.Yod, .Shin, .Bet, .Vav],
    [.Vav, .He, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Mem, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .MemFinal],
    [.Vav, .Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Pe, .Yod, .Lamed, .Vav],
    [.Mem, .Mem, .Ayin, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Dalet, .Resh, .Kaf, .MemFinal],
    [.He, .Qof, .Shin, .He]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 89 ∧ verseTotal .Hebrew v0_54 = 5983 := ⟨rfl, rfl⟩

/-- Judges 2:20 (Pym 72, 5600). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh, .Vav],
    [.He, .Gimel, .Vav, .Yod],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Qof, .Vav, .Lamed, .Yod]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 72 ∧ verseTotal .Hebrew v0_55 = 5600 := ⟨rfl, rfl⟩

/-- Judges 2:21 (Pym 49, 2960). -/
def v0_56 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 49 ∧ verseTotal .Hebrew v0_56 = 2960 := ⟨rfl, rfl⟩

/-- Judges 2:22 (Pym 57, 5091). -/
def v0_57 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Nun, .Samekh, .Vav, .Tav],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Resh, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 57 ∧ verseTotal .Hebrew v0_57 = 5091 := ⟨rfl, rfl⟩

/-- Judges 2:23 (Pym 48, 2868). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Vav, .Resh, .Yod, .Shin, .MemFinal],
    [.Mem, .He, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Ayin]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 48 ∧ verseTotal .Hebrew v0_58 = 2868 := ⟨rfl, rfl⟩

/-- Judges 3:1 (Pym 61, 4474). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Samekh, .Vav, .Tav],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 61 ∧ verseTotal .Hebrew v0_59 = 4474 := ⟨rfl, rfl⟩

/-- Judges 3:2 (Pym 48, 3616). -/
def v0_60 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Ayin, .Tav],
    [.Dalet, .Resh, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Lamed, .Mem, .Dalet, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Resh, .Qof],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .MemFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 48 ∧ verseTotal .Hebrew v0_60 = 3616 := ⟨rfl, rfl⟩

/-- Judges 3:3 (Pym 66, 4271). -/
def v0_61 : VerseOf .Hebrew := [
    [.Het, .Mem, .Shin, .Tav],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Tsadi, .Yod, .Dalet, .Nun, .Yod],
    [.Vav, .He, .Het, .Vav, .Yod],
    [.Yod, .Shin, .Bet],
    [.He, .Resh],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Mem, .He, .Resh],
    [.Bet, .Ayin, .Lamed],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Tav]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 66 ∧ verseTotal .Hebrew v0_61 = 4271 := ⟨rfl, rfl⟩

/-- Judges 3:4 (Pym 58, 5278). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Nun, .Samekh, .Vav, .Tav],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.He, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 58 ∧ verseTotal .Hebrew v0_62 = 5278 := ⟨rfl, rfl⟩

/-- Judges 3:5 (Pym 51, 2563). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 51 ∧ verseTotal .Hebrew v0_63 = 2563 := ⟨rfl, rfl⟩

/-- Judges 3:6 (Pym 56, 3702). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 56 ∧ verseTotal .Hebrew v0_64 = 3702 := ⟨rfl, rfl⟩

/-- Judges 3:7 (Pym 68, 4682). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .Vav, .Tav]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 68 ∧ verseTotal .Hebrew v0_65 = 4682 := ⟨rfl, rfl⟩

/-- Judges 3:8 (Pym 80, 6531). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Kaf, .Resh, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Kaf, .Vav, .Shin, .NunFinal],
    [.Resh, .Shin, .Ayin, .Tav, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Nun, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Vav, .Shin, .NunFinal],
    [.Resh, .Shin, .Ayin, .Tav, .Yod, .MemFinal],
    [.Shin, .Mem, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 80 ∧ verseTotal .Hebrew v0_66 = 6531 := ⟨rfl, rfl⟩

/-- Judges 3:9 (Pym 76, 4084). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tav, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Qof, .Nun, .Zayin],
    [.Alef, .Het, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.He, .Qof, .Tet, .NunFinal],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 76 ∧ verseTotal .Hebrew v0_67 = 4084 := ⟨rfl, rfl⟩

/-- Judges 3:10 (Pym 86, 7025). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Vav, .Shin, .NunFinal],
    [.Resh, .Shin, .Ayin, .Tav, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Tav, .Ayin, .Zayin],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Vav, .Shin, .NunFinal],
    [.Resh, .Shin, .Ayin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 86 ∧ verseTotal .Hebrew v0_68 = 7025 := ⟨rfl, rfl⟩

/-- Judges 3:11 (Pym 33, 3015). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Qof, .Tet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav],
    [.Ayin, .Tav, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Qof, .Nun, .Zayin]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 33 ∧ verseTotal .Hebrew v0_69 = 3015 := ⟨rfl, rfl⟩

/-- Judges 3:12 (Pym 81, 4861). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Gimel, .Lamed, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 81 ∧ verseTotal .Hebrew v0_70 = 4861 := ⟨rfl, rfl⟩

/-- Judges 3:13 (Pym 54, 4031). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh],
    [.He, .Tav, .Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 54 ∧ verseTotal .Hebrew v0_71 = 4031 := ⟨rfl, rfl⟩

/-- Judges 3:14 (Pym 40, 2731). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Gimel, .Lamed, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 40 ∧ verseTotal .Hebrew v0_72 = 2731 := ⟨rfl, rfl⟩

/-- Judges 3:15 (Pym 103, 4459). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Alef, .He, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Gimel, .Resh, .Alef],
    [.Bet, .NunFinal],
    [.He, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tet, .Resh],
    [.Yod, .Dalet],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Nun, .Het, .He],
    [.Lamed, .Ayin, .Gimel, .Lamed, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 103 ∧ verseTotal .Hebrew v0_73 = 4459 := ⟨rfl, rfl⟩

/-- Judges 3:16 (Pym 58, 3841). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Alef, .He, .Vav, .Dalet],
    [.Het, .Resh, .Bet],
    [.Vav, .Lamed, .He],
    [.Shin, .Nun, .Yod],
    [.Pe, .Yod, .Vav, .Tav],
    [.Gimel, .Mem, .Dalet],
    [.Alef, .Resh, .Kaf, .He],
    [.Vav, .Yod, .Het, .Gimel, .Resh],
    [.Alef, .Vav, .Tav, .He],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Mem, .Dalet, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 58 ∧ verseTotal .Hebrew v0_74 = 3841 := ⟨rfl, rfl⟩

/-- Judges 3:17 (Pym 41, 1889). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Lamed, .Ayin, .Gimel, .Lamed, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Ayin, .Gimel, .Lamed, .Vav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Resh, .Yod, .Alef],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 41 ∧ verseTotal .Hebrew v0_75 = 1889 := ⟨rfl, rfl⟩

/-- Judges 3:18 (Pym 43, 2802). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Lamed, .He],
    [.Lamed, .He, .Qof, .Resh, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.He, .Mem, .Nun, .Het, .He]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 43 ∧ verseTotal .Hebrew v0_76 = 2802 := ⟨rfl, rfl⟩

/-- Judges 3:19 (Pym 75, 3863). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Bet],
    [.Mem, .NunFinal],
    [.He, .Pe, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Samekh, .Tav, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Samekh],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 75 ∧ verseTotal .Hebrew v0_77 = 3863 := ⟨rfl, rfl⟩

/-- Judges 3:20 (Pym 71, 2891). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Vav, .Dalet],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .Ayin, .Lamed, .Yod, .Tav],
    [.He, .Mem, .Qof, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .He, .Vav, .Dalet],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Kaf, .Samekh, .Alef]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 71 ∧ verseTotal .Hebrew v0_78 = 2891 := ⟨rfl, rfl⟩

/-- Judges 3:21 (Pym 50, 3048). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .He, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Dalet],
    [.Shin, .Mem, .Alef, .Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Tav, .Qof, .Ayin, .He],
    [.Bet, .Bet, .Tet, .Nun, .Vav]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 50 ∧ verseTotal .Hebrew v0_79 = 3048 := ⟨rfl, rfl⟩

/-- Judges 3:22 (Pym 60, 2446). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .MemFinal],
    [.He, .Nun, .Tsadi, .Bet],
    [.Alef, .Het, .Resh],
    [.He, .Lamed, .He, .Bet],
    [.Vav, .Yod, .Samekh, .Gimel, .Resh],
    [.He, .Het, .Lamed, .Bet],
    [.Bet, .Ayin, .Dalet],
    [.He, .Lamed, .He, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .PeFinal],
    [.He, .Het, .Resh, .Bet],
    [.Mem, .Bet, .Tet, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Pe, .Resh, .Shin, .Dalet, .Nun, .He]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 60 ∧ verseTotal .Hebrew v0_80 = 2446 := ⟨rfl, rfl⟩

/-- Judges 3:23 (Pym 39, 1970). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .He, .Vav, .Dalet],
    [.He, .Mem, .Samekh, .Dalet, .Resh, .Vav, .Nun, .He],
    [.Vav, .Yod, .Samekh, .Gimel, .Resh],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .Yod, .He],
    [.Bet, .Ayin, .Dalet, .Vav],
    [.Vav, .Nun, .Ayin, .Lamed]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 39 ∧ verseTotal .Hebrew v0_81 = 1970 := ⟨rfl, rfl⟩

/-- Judges 3:24 (Pym 71, 3671). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Bet, .Alef, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .Yod, .He],
    [.Nun, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .KafFinal],
    [.Mem, .Samekh, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Bet, .Het, .Dalet, .Resh],
    [.He, .Mem, .Qof, .Resh, .He]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 71 ∧ verseTotal .Hebrew v0_82 = 3671 := ⟨rfl, rfl⟩

/-- Judges 3:25 (Pym 70, 4729). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Shin],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Pe, .Tav, .Het],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Pe, .Tav, .Het],
    [.Vav, .Yod, .Pe, .Tav, .Het, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Nun, .Pe, .Lamed],
    [.Alef, .Resh, .Tsadi, .He],
    [.Mem, .Tav]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 70 ∧ verseTotal .Hebrew v0_83 = 4729 := ⟨rfl, rfl⟩

/-- Judges 3:26 (Pym 46, 2771). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Vav, .Dalet],
    [.Nun, .Mem, .Lamed, .Tet],
    [.Ayin, .Dalet],
    [.He, .Tav, .Mem, .He, .Mem, .He, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Tet],
    [.He, .Shin, .Ayin, .Yod, .Resh, .Tav, .He]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 46 ∧ verseTotal .Hebrew v0_84 = 2771 := ⟨rfl, rfl⟩

/-- Judges 3:27 (Pym 58, 3238). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Vav, .Alef, .Vav],
    [.Vav, .Yod, .Tav, .Qof, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 58 ∧ verseTotal .Hebrew v0_85 = 3238 := ⟨rfl, rfl⟩

/-- Judges 3:28 (Pym 93, 5558). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Bet, .Resh, .Vav, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Ayin, .Bet, .Resh]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 93 ∧ verseTotal .Hebrew v0_86 = 5558 := ⟨rfl, rfl⟩

/-- Judges 3:29 (Pym 54, 3779). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Kaf, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Lamed],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Het, .Yod, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Lamed, .Tet],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 54 ∧ verseTotal .Hebrew v0_87 = 3779 := ⟨rfl, rfl⟩

/-- Judges 3:30 (Pym 45, 3945). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Nun, .Ayin],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .Shin, .Qof, .Tet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 45 ∧ verseTotal .Hebrew v0_88 = 3945 := ⟨rfl, rfl⟩

/-- Judges 3:31 (Pym 63, 5827). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.He, .Yod, .He],
    [.Shin, .Mem, .Gimel, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Nun, .Tav],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Mem, .Lamed, .Mem, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Shin, .Ayin],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 63 ∧ verseTotal .Hebrew v0_89 = 5827 := ⟨rfl, rfl⟩

/-- Judges 4:1 (Pym 37, 2476). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .He, .Vav, .Dalet],
    [.Mem, .Tav]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 37 ∧ verseTotal .Hebrew v0_90 = 2476 := ⟨rfl, rfl⟩

/-- Judges 4:2 (Pym 65, 3853). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Kaf, .Resh, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Het, .Tsadi, .Vav, .Resh],
    [.Vav, .Shin, .Resh],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Het, .Resh, .Shin, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 65 ∧ verseTotal .Hebrew v0_91 = 3853 := ⟨rfl, rfl⟩

/-- Judges 4:3 (Pym 68, 4933). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Resh, .Kaf, .Bet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Lamed, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Het, .Zayin, .Qof, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 68 ∧ verseTotal .Hebrew v0_92 = 4933 := ⟨rfl, rfl⟩

/-- Judges 4:4 (Pym 44, 3673). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Vav, .Resh, .He],
    [.Alef, .Shin, .He],
    [.Nun, .Bet, .Yod, .Alef, .He],
    [.Alef, .Shin, .Tav],
    [.Lamed, .Pe, .Yod, .Dalet, .Vav, .Tav],
    [.He, .Yod, .Alef],
    [.Shin, .Pe, .Tet, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 44 ∧ verseTotal .Hebrew v0_93 = 3673 := ⟨rfl, rfl⟩

/-- Judges 4:5 (Pym 66, 4996). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Alef],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Tav, .Het, .Tav],
    [.Tav, .Mem, .Resh],
    [.Dalet, .Bet, .Vav, .Resh, .He],
    [.Bet, .Yod, .NunFinal],
    [.He, .Resh, .Mem, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 66 ∧ verseTotal .Hebrew v0_94 = 4996 := ⟨rfl, rfl⟩

/-- Judges 4:6 (Pym 112, 9088). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Lamed, .Bet, .Resh, .Qof],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Nun, .Ayin, .MemFinal],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Lamed, .Alef],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .Shin, .Kaf, .Tav],
    [.Bet, .He, .Resh],
    [.Tav, .Bet, .Vav, .Resh],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 112 ∧ verseTotal .Hebrew v0_95 = 9088 := ⟨rfl, rfl⟩

/-- Judges 4:7 (Pym 62, 4881). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Kaf, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Het, .Lamed],
    [.Qof, .Yod, .Shin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Vav, .Nun, .Vav],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .He, .Vav],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 62 ∧ verseTotal .Hebrew v0_96 = 4881 := ⟨rfl, rfl⟩

/-- Judges 4:8 (Pym 44, 2437). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Bet, .Resh, .Qof],
    [.Alef, .MemFinal],
    [.Tav, .Lamed, .Kaf, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Kaf, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .KafFinal]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 44 ∧ verseTotal .Hebrew v0_97 = 2437 := ⟨rfl, rfl⟩

/-- Judges 4:9 (Pym 92, 7323). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Lamed, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Pe, .Samekh],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Shin, .He],
    [.Yod, .Mem, .Kaf, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Dalet, .Bet, .Vav, .Resh, .He],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.Bet, .Resh, .Qof],
    [.Qof, .Dalet, .Shin, .He]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 92 ∧ verseTotal .Hebrew v0_98 = 7323 := ⟨rfl, rfl⟩

/-- Judges 4:10 (Pym 60, 4985). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Bet, .Resh, .Qof],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Qof, .Dalet, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Alef, .Yod, .Shin],
    [.Vav, .Tav, .Ayin, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Dalet, .Bet, .Vav, .Resh, .He]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 60 ∧ verseTotal .Hebrew v0_99 = 4985 := ⟨rfl, rfl⟩

/-- Judges 4:11 (Pym 57, 3638). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Het, .Bet, .Resh],
    [.He, .Qof, .Yod, .Nun, .Yod],
    [.Nun, .Pe, .Resh, .Dalet],
    [.Mem, .Qof, .Yod, .NunFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Het, .Bet, .Bet],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Tet],
    [.Alef, .He, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Alef, .Lamed, .Vav, .NunFinal],
    [.Bet, .Tsadi, .Ayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 57 ∧ verseTotal .Hebrew v0_100 = 3638 := ⟨rfl, rfl⟩

/-- Judges 4:12 (Pym 33, 1865). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .He],
    [.Bet, .Resh, .Qof],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Nun, .Ayin, .MemFinal],
    [.He, .Resh],
    [.Tav, .Bet, .Vav, .Resh]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 33 ∧ verseTotal .Hebrew v0_101 = 1865 := ⟨rfl, rfl⟩

/-- Judges 4:13 (Pym 66, 5958). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Tav, .Shin, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Resh, .Kaf, .Bet],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Mem, .Het, .Resh, .Shin, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Het, .Lamed],
    [.Qof, .Yod, .Shin, .Vav, .NunFinal]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 66 ∧ verseTotal .Hebrew v0_102 = 5958 := ⟨rfl, rfl⟩

/-- Judges 4:14 (Pym 93, 6636). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh, .He],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Qof],
    [.Qof, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.He, .Lamed, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Bet, .Resh, .Qof],
    [.Mem, .He, .Resh],
    [.Tav, .Bet, .Vav, .Resh],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 93 ∧ verseTotal .Hebrew v0_103 = 6636 := ⟨rfl, rfl⟩

/-- Judges 4:15 (Pym 75, 4210). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Resh, .Qof],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 75 ∧ verseTotal .Hebrew v0_104 = 4210 := ⟨rfl, rfl⟩

/-- Judges 4:16 (Pym 68, 4026). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Qof],
    [.Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.He, .Mem, .Het, .Nun, .He],
    [.Ayin, .Dalet],
    [.Het, .Resh, .Shin, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Ayin, .Dalet],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 68 ∧ verseTotal .Hebrew v0_105 = 4026 := ⟨rfl, rfl⟩

/-- Judges 4:17 (Pym 68, 3760). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Nun, .Samekh],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Yod, .Ayin, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Het, .Bet, .Resh],
    [.He, .Qof, .Yod, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Het, .Bet, .Resh],
    [.He, .Qof, .Yod, .Nun, .Yod]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 68 ∧ verseTotal .Hebrew v0_106 = 3760 := ⟨rfl, rfl⟩

/-- Judges 4:18 (Pym 72, 4895). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Yod, .Ayin, .Lamed],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Samekh, .Vav, .Resh, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Samekh, .Vav, .Resh, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Alef, .He, .Lamed, .He],
    [.Vav, .Tav, .Kaf, .Samekh, .He, .Vav],
    [.Bet, .Shin, .Mem, .Yod, .Kaf, .He]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 72 ∧ verseTotal .Hebrew v0_107 = 4895 := ⟨rfl, rfl⟩

/-- Judges 4:19 (Pym 57, 4324). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Shin, .Qof, .Yod, .Nun, .Yod],
    [.Nun, .Alef],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tsadi, .Mem, .Alef, .Tav, .Yod],
    [.Vav, .Tav, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Nun, .Alef, .Vav, .Dalet],
    [.He, .Het, .Lamed, .Bet],
    [.Vav, .Tav, .Shin, .Qof, .He, .Vav],
    [.Vav, .Tav, .Kaf, .Samekh, .He, .Vav]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 57 ∧ verseTotal .Hebrew v0_108 = 4324 := ⟨rfl, rfl⟩

/-- Judges 4:20 (Pym 57, 3366). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Ayin, .Mem, .Dalet],
    [.Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Bet, .Vav, .Alef],
    [.Vav, .Shin, .Alef, .Lamed, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Yod, .Shin],
    [.Pe, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Yod, .NunFinal]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 57 ∧ verseTotal .Hebrew v0_109 = 3366 := ⟨rfl, rfl⟩

/-- Judges 4:21 (Pym 91, 8895). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Yod, .Ayin, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Het, .Bet, .Resh],
    [.Alef, .Tav],
    [.Yod, .Tav, .Dalet],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Bet, .Tav],
    [.Bet, .Yod, .Dalet, .He],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Lamed, .Alef, .Tet],
    [.Vav, .Tav, .Tav, .Qof, .Ayin],
    [.Alef, .Tav],
    [.He, .Yod, .Tav, .Dalet],
    [.Bet, .Resh, .Qof, .Tav, .Vav],
    [.Vav, .Tav, .Tsadi, .Nun, .Het],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Resh, .Dalet, .MemFinal],
    [.Vav, .Yod, .Ayin, .PeFinal],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 91 ∧ verseTotal .Hebrew v0_110 = 8895 := ⟨rfl, rfl⟩

/-- Judges 4:22 (Pym 92, 7950). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Bet, .Resh, .Qof],
    [.Resh, .Dalet, .PeFinal],
    [.Alef, .Tav],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Yod, .Ayin, .Lamed],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Resh, .Alef, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Mem, .Bet, .Qof, .Shin],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .He, .Nun, .He],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Mem, .Tav],
    [.Vav, .He, .Yod, .Tav, .Dalet],
    [.Bet, .Resh, .Qof, .Tav, .Vav]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 92 ∧ verseTotal .Hebrew v0_111 = 7950 := ⟨rfl, rfl⟩

/-- Judges 4:23 (Pym 43, 1843). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Nun, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 43 ∧ verseTotal .Hebrew v0_112 = 1843 := ⟨rfl, rfl⟩

/-- Judges 4:24 (Pym 59, 3966). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Qof, .Shin, .He],
    [.Ayin, .Lamed],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 59 ∧ verseTotal .Hebrew v0_113 = 3966 := ⟨rfl, rfl⟩

/-- Judges 5:1 (Pym 33, 2002). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Resh],
    [.Dalet, .Bet, .Vav, .Resh, .He],
    [.Vav, .Bet, .Resh, .Qof],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Nun, .Ayin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 33 ∧ verseTotal .Hebrew v0_114 = 2002 := ⟨rfl, rfl⟩

/-- Judges 5:2 (Pym 31, 2478). -/
def v0_115 : VerseOf .Hebrew := [
    [.Bet, .Pe, .Resh, .Ayin],
    [.Pe, .Resh, .Ayin, .Vav, .Tav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He, .Tav, .Nun, .Dalet, .Bet],
    [.Ayin, .MemFinal],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 31 ∧ verseTotal .Hebrew v0_115 = 2478 := ⟨rfl, rfl⟩

/-- Judges 5:3 (Pym 56, 2567). -/
def v0_116 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Resh, .Zayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Alef, .Zayin, .Mem, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 56 ∧ verseTotal .Hebrew v0_116 = 2567 := ⟨rfl, rfl⟩

/-- Judges 5:4 (Pym 57, 3589). -/
def v0_117 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tsadi, .Alef, .Tav, .KafFinal],
    [.Mem, .Shin, .Ayin, .Yod, .Resh],
    [.Bet, .Tsadi, .Ayin, .Dalet, .KafFinal],
    [.Mem, .Shin, .Dalet, .He],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Ayin, .Shin, .He],
    [.Gimel, .MemFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Tet, .Pe, .Vav],
    [.Gimel, .MemFinal],
    [.Ayin, .Bet, .Yod, .MemFinal],
    [.Nun, .Tet, .Pe, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 57 ∧ verseTotal .Hebrew v0_117 = 3589 := ⟨rfl, rfl⟩

/-- Judges 5:5 (Pym 39, 1489). -/
def v0_118 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod, .MemFinal],
    [.Nun, .Zayin, .Lamed, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .He],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 39 ∧ verseTotal .Hebrew v0_118 = 1489 := ⟨rfl, rfl⟩

/-- Judges 5:6 (Pym 56, 4368). -/
def v0_119 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod],
    [.Shin, .Mem, .Gimel, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Nun, .Tav],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .Ayin, .Lamed],
    [.Het, .Dalet, .Lamed, .Vav],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Vav, .He, .Lamed, .Kaf, .Yod],
    [.Nun, .Tav, .Yod, .Bet, .Vav, .Tav],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Ayin, .Qof, .Lamed, .Qof, .Lamed, .Vav, .Tav]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 56 ∧ verseTotal .Hebrew v0_119 = 4368 := ⟨rfl, rfl⟩

/-- Judges 5:7 (Pym 44, 3557). -/
def v0_120 : VerseOf .Hebrew := [
    [.Het, .Dalet, .Lamed, .Vav],
    [.Pe, .Resh, .Zayin, .Vav, .NunFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Dalet, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .Qof, .Mem, .Tav, .Yod],
    [.Dalet, .Bet, .Vav, .Resh, .He],
    [.Shin, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 44 ∧ verseTotal .Hebrew v0_120 = 3557 := ⟨rfl, rfl⟩

/-- Judges 5:8 (Pym 53, 2957). -/
def v0_121 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Het, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Zayin],
    [.Lamed, .Het, .MemFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Gimel, .NunFinal],
    [.Alef, .MemFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Resh, .Mem, .Het],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 53 ∧ verseTotal .Hebrew v0_121 = 2957 := ⟨rfl, rfl⟩

/-- Judges 5:9 (Pym 33, 1754). -/
def v0_122 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Het, .Vav, .Qof, .Qof, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .Tav, .Nun, .Dalet, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .MemFinal],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 33 ∧ verseTotal .Hebrew v0_122 = 1754 := ⟨rfl, rfl⟩

/-- Judges 5:10 (Pym 38, 3038). -/
def v0_123 : VerseOf .Hebrew := [
    [.Resh, .Kaf, .Bet, .Yod],
    [.Alef, .Tav, .Nun, .Vav, .Tav],
    [.Tsadi, .Het, .Resh, .Vav, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .He, .Lamed, .Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Yod, .Het, .Vav]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 38 ∧ verseTotal .Hebrew v0_123 = 3038 := ⟨rfl, rfl⟩

/-- Judges 5:11 (Pym 67, 4835). -/
def v0_124 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.Mem, .Het, .Tsadi, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Mem, .Shin, .Alef, .Bet, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Yod, .Tav, .Nun, .Vav],
    [.Tsadi, .Dalet, .Qof, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Qof, .Tav],
    [.Pe, .Resh, .Zayin, .Nun, .Vav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Zayin],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Lamed, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 67 ∧ verseTotal .Hebrew v0_124 = 4835 := ⟨rfl, rfl⟩

/-- Judges 5:12 (Pym 50, 3405). -/
def v0_125 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh, .Yod],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Dalet, .Bet, .Vav, .Resh, .He],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Yod, .Resh],
    [.Qof, .Vav, .MemFinal],
    [.Bet, .Resh, .Qof],
    [.Vav, .Shin, .Bet, .He],
    [.Shin, .Bet, .Yod, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Nun, .Ayin, .MemFinal]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 50 ∧ verseTotal .Hebrew v0_125 = 3405 := ⟨rfl, rfl⟩

/-- Judges 5:13 (Pym 34, 1684). -/
def v0_126 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Resh, .Dalet],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Lamed, .Alef, .Dalet, .Yod, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Resh, .Dalet],
    [.Lamed, .Yod],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 34 ∧ verseTotal .Hebrew v0_126 = 1684 := ⟨rfl, rfl⟩

/-- Judges 5:14 (Pym 70, 4188). -/
def v0_127 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Shin, .Resh, .Shin, .MemFinal],
    [.Bet, .Ayin, .Mem, .Lamed, .Qof],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Bet, .Ayin, .Mem, .Mem, .Yod, .KafFinal],
    [.Mem, .Nun, .Yod],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Mem, .Het, .Qof, .Qof, .Yod, .MemFinal],
    [.Vav, .Mem, .Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Mem, .Shin, .Kaf, .Yod, .MemFinal],
    [.Bet, .Shin, .Bet, .Tet],
    [.Samekh, .Pe, .Resh]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 70 ∧ verseTotal .Hebrew v0_127 = 4188 := ⟨rfl, rfl⟩

/-- Judges 5:15 (Pym 62, 4795). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .Yod],
    [.Bet, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Ayin, .MemFinal],
    [.Dalet, .Bet, .Resh, .He],
    [.Vav, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Kaf, .NunFinal],
    [.Bet, .Resh, .Qof],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Shin, .Lamed, .Het],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Bet, .Pe, .Lamed, .Gimel, .Vav, .Tav],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Het, .Qof, .Qof, .Yod],
    [.Lamed, .Bet]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 62 ∧ verseTotal .Hebrew v0_128 = 4795 := ⟨rfl, rfl⟩

/-- Judges 5:16 (Pym 54, 4745). -/
def v0_129 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Yod, .Shin, .Bet, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.He, .Mem, .Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Shin, .Resh, .Qof, .Vav, .Tav],
    [.Ayin, .Dalet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Lamed, .Gimel, .Vav, .Tav],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .Yod, .MemFinal],
    [.Het, .Qof, .Resh, .Yod],
    [.Lamed, .Bet]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 54 ∧ verseTotal .Hebrew v0_129 = 4745 := ⟨rfl, rfl⟩

/-- Judges 5:17 (Pym 59, 3796). -/
def v0_130 : VerseOf .Hebrew := [
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Shin, .Kaf, .NunFinal],
    [.Vav, .Dalet, .NunFinal],
    [.Lamed, .Mem, .He],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet],
    [.Lamed, .Het, .Vav, .PeFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Pe, .Resh, .Tsadi, .Yod, .Vav],
    [.Yod, .Shin, .Kaf, .Vav, .NunFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 59 ∧ verseTotal .Hebrew v0_130 = 3796 := ⟨rfl, rfl⟩

/-- Judges 5:18 (Pym 34, 2686). -/
def v0_131 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Het, .Resh, .PeFinal],
    [.Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Resh, .Vav, .Mem, .Yod],
    [.Shin, .Dalet, .He]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 34 ∧ verseTotal .Hebrew v0_131 = 2686 := ⟨rfl, rfl⟩

/-- Judges 5:19 (Pym 53, 1957). -/
def v0_132 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Zayin],
    [.Nun, .Lamed, .Het, .Mem, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Tav, .Ayin, .Nun, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Mem, .Gimel, .Dalet, .Vav],
    [.Bet, .Tsadi, .Ayin],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het, .Vav]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 53 ∧ verseTotal .Hebrew v0_132 = 1957 := ⟨rfl, rfl⟩

/-- Judges 5:20 (Pym 37, 1908). -/
def v0_133 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Vav],
    [.He, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Mem, .Mem, .Samekh, .Lamed, .Vav, .Tav, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .MemFinal],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 37 ∧ verseTotal .Hebrew v0_133 = 1908 := ⟨rfl, rfl⟩

/-- Judges 5:21 (Pym 40, 2870). -/
def v0_134 : VerseOf .Hebrew := [
    [.Nun, .Het, .Lamed],
    [.Qof, .Yod, .Shin, .Vav, .NunFinal],
    [.Gimel, .Resh, .Pe, .MemFinal],
    [.Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Vav, .Mem, .Yod, .MemFinal],
    [.Nun, .Het, .Lamed],
    [.Qof, .Yod, .Shin, .Vav, .NunFinal],
    [.Tav, .Dalet, .Resh, .Kaf, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Ayin, .Zayin]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 40 ∧ verseTotal .Hebrew v0_134 = 2870 := ⟨rfl, rfl⟩

/-- Judges 5:22 (Pym 30, 1896). -/
def v0_135 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.He, .Lamed, .Mem, .Vav],
    [.Ayin, .Qof, .Bet, .Yod],
    [.Samekh, .Vav, .Samekh],
    [.Mem, .Dalet, .He, .Resh, .Vav, .Tav],
    [.Dalet, .He, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Resh, .Yod, .Vav]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 30 ∧ verseTotal .Hebrew v0_135 = 1896 := ⟨rfl, rfl⟩

/-- Judges 5:23 (Pym 63, 3564). -/
def v0_136 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Resh, .Vav],
    [.Mem, .Resh, .Vav, .Zayin],
    [.Alef, .Mem, .Resh],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .Vav],
    [.Alef, .Resh, .Vav, .Resh],
    [.Yod, .Shin, .Bet, .Yod, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Ayin, .Zayin, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Zayin, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 63 ∧ verseTotal .Hebrew v0_136 = 3564 := ⟨rfl, rfl⟩

/-- Judges 5:24 (Pym 36, 3358). -/
def v0_137 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Resh, .KafFinal],
    [.Mem, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Ayin, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Het, .Bet, .Resh],
    [.He, .Qof, .Yod, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Tav, .Bet, .Resh, .KafFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 36 ∧ verseTotal .Hebrew v0_137 = 3358 := ⟨rfl, rfl⟩

/-- Judges 5:25 (Pym 33, 1779). -/
def v0_138 : VerseOf .Hebrew := [
    [.Mem, .Yod, .MemFinal],
    [.Shin, .Alef, .Lamed],
    [.Het, .Lamed, .Bet],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Samekh, .Pe, .Lamed],
    [.Alef, .Dalet, .Yod, .Resh, .Yod, .MemFinal],
    [.He, .Qof, .Resh, .Yod, .Bet, .He],
    [.Het, .Mem, .Alef, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 33 ∧ verseTotal .Hebrew v0_138 = 1779 := ⟨rfl, rfl⟩

/-- Judges 5:26 (Pym 62, 4139). -/
def v0_139 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .He],
    [.Lamed, .Yod, .Tav, .Dalet],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .He],
    [.Vav, .Yod, .Mem, .Yod, .Nun, .He],
    [.Lamed, .He, .Lamed, .Mem, .Vav, .Tav],
    [.Ayin, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Mem, .He],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Mem, .Het, .Qof, .He],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Mem, .Het, .Tsadi, .He],
    [.Vav, .Het, .Lamed, .Pe, .He],
    [.Resh, .Qof, .Tav, .Vav]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 62 ∧ verseTotal .Hebrew v0_139 = 4139 := ⟨rfl, rfl⟩

/-- Judges 5:27 (Pym 47, 3449). -/
def v0_140 : VerseOf .Hebrew := [
    [.Bet, .Yod, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .He],
    [.Kaf, .Resh, .Ayin],
    [.Nun, .Pe, .Lamed],
    [.Shin, .Kaf, .Bet],
    [.Bet, .Yod, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .He],
    [.Kaf, .Resh, .Ayin],
    [.Nun, .Pe, .Lamed],
    [.Bet, .Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Ayin],
    [.Shin, .MemFinal],
    [.Nun, .Pe, .Lamed],
    [.Shin, .Dalet, .Vav, .Dalet]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 47 ∧ verseTotal .Hebrew v0_140 = 3449 := ⟨rfl, rfl⟩

/-- Judges 5:28 (Pym 68, 4144). -/
def v0_141 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Lamed, .Vav, .NunFinal],
    [.Nun, .Shin, .Qof, .Pe, .He],
    [.Vav, .Tav, .Yod, .Bet, .Bet],
    [.Alef, .MemFinal],
    [.Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Bet, .Ayin, .Dalet],
    [.He, .Alef, .Shin, .Nun, .Bet],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Bet, .Shin, .Shin],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Het, .Resh, .Vav],
    [.Pe, .Ayin, .Mem, .Yod],
    [.Mem, .Resh, .Kaf, .Bet, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 68 ∧ verseTotal .Hebrew v0_141 = 4144 := ⟨rfl, rfl⟩

/-- Judges 5:29 (Pym 33, 3080). -/
def v0_142 : VerseOf .Hebrew := [
    [.Het, .Kaf, .Mem, .Vav, .Tav],
    [.Shin, .Resh, .Vav, .Tav, .Yod, .He],
    [.Tav, .Ayin, .Nun, .Yod, .Nun, .He],
    [.Alef, .PeFinal],
    [.He, .Yod, .Alef],
    [.Tav, .Shin, .Yod, .Bet],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.Lamed, .He]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 33 ∧ verseTotal .Hebrew v0_142 = 3080 := ⟨rfl, rfl⟩

/-- Judges 5:30 (Pym 76, 5878). -/
def v0_143 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Yod, .Het, .Lamed, .Qof, .Vav],
    [.Shin, .Lamed, .Lamed],
    [.Resh, .Het, .MemFinal],
    [.Resh, .Het, .Mem, .Tav, .Yod, .MemFinal],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Gimel, .Bet, .Resh],
    [.Shin, .Lamed, .Lamed],
    [.Tsadi, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Samekh, .Yod, .Samekh, .Resh, .Alef],
    [.Shin, .Lamed, .Lamed],
    [.Tsadi, .Bet, .Ayin, .Yod, .MemFinal],
    [.Resh, .Qof, .Mem, .He],
    [.Tsadi, .Bet, .Ayin],
    [.Resh, .Qof, .Mem, .Tav, .Yod, .MemFinal],
    [.Lamed, .Tsadi, .Vav, .Alef, .Resh, .Yod],
    [.Shin, .Lamed, .Lamed]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 76 ∧ verseTotal .Hebrew v0_143 = 5878 := ⟨rfl, rfl⟩

/-- Judges 5:31 (Pym 57, 3806). -/
def v0_144 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .He, .Bet, .Yod, .Vav],
    [.Kaf, .Tsadi, .Alef, .Tav],
    [.He, .Shin, .Mem, .Shin],
    [.Bet, .Gimel, .Bet, .Resh, .Tav, .Vav],
    [.Vav, .Tav, .Shin, .Qof, .Tet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 57 ∧ verseTotal .Hebrew v0_144 = 3806 := ⟨rfl, rfl⟩

/-- Judges 6:1 (Pym 48, 2862). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 48 ∧ verseTotal .Hebrew v0_145 = 2862 := ⟨rfl, rfl⟩

/-- Judges 6:2 (Pym 74, 6525). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Zayin],
    [.Yod, .Dalet],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Pe, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .He, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Ayin, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tsadi, .Dalet, .Vav, .Tav]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 74 ∧ verseTotal .Hebrew v0_146 = 6525 := ⟨rfl, rfl⟩

/-- Judges 6:3 (Pym 42, 1786). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed, .He],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 42 ∧ verseTotal .Hebrew v0_147 = 1786 := ⟨rfl, rfl⟩

/-- Judges 6:4 (Pym 67, 4158). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.Yod, .Bet, .Vav, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef, .KafFinal],
    [.Ayin, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Alef, .Yod, .Resh, .Vav],
    [.Mem, .Het, .Yod, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .He],
    [.Vav, .Shin, .Vav, .Resh],
    [.Vav, .Het, .Mem, .Vav, .Resh]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 67 ∧ verseTotal .Hebrew v0_148 = 4158 := ⟨rfl, rfl⟩

/-- Judges 6:5 (Pym 69, 2779). -/
def v0_149 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .MemFinal],
    [.Vav, .Mem, .Qof, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Vav, .Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Dalet, .Yod],
    [.Alef, .Resh, .Bet, .He],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Gimel, .Mem, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Het, .Tav, .He]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 69 ∧ verseTotal .Hebrew v0_149 = 2779 := ⟨rfl, rfl⟩

/-- Judges 6:6 (Pym 40, 1779). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Pe, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 40 ∧ verseTotal .Hebrew v0_150 = 1779 := ⟨rfl, rfl⟩

/-- Judges 6:7 (Pym 34, 1519). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Zayin, .Ayin, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 34 ∧ verseTotal .Hebrew v0_151 = 1519 := ⟨rfl, rfl⟩

/-- Judges 6:8 (Pym 90, 5233). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Shin],
    [.Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 90 ∧ verseTotal .Hebrew v0_152 = 5233 := ⟨rfl, rfl⟩

/-- Judges 6:9 (Pym 57, 3811). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tsadi, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Lamed, .Het, .Tsadi, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Gimel, .Resh, .Shin],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 57 ∧ verseTotal .Hebrew v0_153 = 3811 := ⟨rfl, rfl⟩

/-- Judges 6:10 (Pym 69, 4564). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed, .Yod]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 69 ∧ verseTotal .Hebrew v0_154 = 4564 := ⟨rfl, rfl⟩

/-- Judges 6:11 (Pym 79, 4441). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Pe, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .Vav, .Alef, .Shin],
    [.Alef, .Bet, .Yod],
    [.He, .Ayin, .Zayin, .Resh, .Yod],
    [.Vav, .Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Het, .Bet, .Tet],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Bet, .Gimel, .Tav],
    [.Lamed, .He, .Nun, .Yod, .Samekh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 79 ∧ verseTotal .Hebrew v0_155 = 4441 := ⟨rfl, rfl⟩

/-- Judges 6:12 (Pym 40, 1105). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Gimel, .Bet, .Vav, .Resh],
    [.He, .Het, .Yod, .Lamed]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 40 ∧ verseTotal .Hebrew v0_156 = 1105 := ⟨rfl, rfl⟩

/-- Judges 6:13 (Pym 124, 6769). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Mem, .He],
    [.Mem, .Tsadi, .Alef, .Tav, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Yod, .He],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Lamed, .Alef, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Alef],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Ayin, .Lamed, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Nun, .Tet, .Shin, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Nun, .Nun, .Vav],
    [.Bet, .Kaf, .PeFinal],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 124 ∧ verseTotal .Hebrew v0_157 = 6769 := ⟨rfl, rfl⟩

/-- Judges 6:14 (Pym 54, 3365). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Het, .KafFinal],
    [.Zayin, .He],
    [.Vav, .He, .Vav, .Shin, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Kaf, .PeFinal],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.He, .Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .KafFinal]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 54 ∧ verseTotal .Hebrew v0_158 = 3365 := ⟨rfl, rfl⟩

/-- Judges 6:15 (Pym 62, 3263). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Mem, .He],
    [.Alef, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .He],
    [.Alef, .Lamed, .Pe, .Yod],
    [.He, .Dalet, .Lamed],
    [.Bet, .Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Tsadi, .Ayin, .Yod, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 62 ∧ verseTotal .Hebrew v0_159 = 3263 := ⟨rfl, rfl⟩

/-- Judges 6:16 (Pym 40, 1801). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .He, .Kaf, .Yod, .Tav],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 40 ∧ verseTotal .Hebrew v0_160 = 1801 := ⟨rfl, rfl⟩

/-- Judges 6:17 (Pym 47, 3462). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .MemFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Yod],
    [.Alef, .Vav, .Tav],
    [.Shin, .Alef, .Tav, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 47 ∧ verseTotal .Hebrew v0_161 = 3462 := ⟨rfl, rfl⟩

/-- Judges 6:18 (Pym 61, 4155). -/
def v0_162 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Mem, .Shin],
    [.Mem, .Zayin, .He],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Nun, .Het, .Tav, .Yod],
    [.Vav, .He, .Nun, .Het, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Shin, .Bet],
    [.Ayin, .Dalet],
    [.Shin, .Vav, .Bet, .KafFinal]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 61 ∧ verseTotal .Hebrew v0_162 = 4155 := ⟨rfl, rfl⟩

/-- Judges 6:19 (Pym 74, 5330). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Bet, .Alef],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Gimel, .Dalet, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Pe, .Tav],
    [.Qof, .Mem, .Het],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.He, .Bet, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Bet, .Samekh, .Lamed],
    [.Vav, .He, .Mem, .Resh, .Qof],
    [.Shin, .MemFinal],
    [.Bet, .Pe, .Resh, .Vav, .Resh],
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Gimel, .Shin]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 74 ∧ verseTotal .Hebrew v0_163 = 5330 := ⟨rfl, rfl⟩

/-- Judges 6:20 (Pym 65, 4371). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.He, .Bet, .Shin, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .He, .Nun, .Het],
    [.Alef, .Lamed],
    [.He, .Samekh, .Lamed, .Ayin],
    [.He, .Lamed, .Zayin],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Resh, .Qof],
    [.Shin, .Pe, .Vav, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .NunFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 65 ∧ verseTotal .Hebrew v0_164 = 4371 := ⟨rfl, rfl⟩

/-- Judges 6:21 (Pym 95, 7472). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Qof, .Tsadi, .He],
    [.He, .Mem, .Shin, .Ayin, .Nun, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Bet, .Bet, .Shin, .Resh],
    [.Vav, .Bet, .Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Tav, .Ayin, .Lamed],
    [.He, .Alef, .Shin],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Vav, .Resh],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.He, .Bet, .Shin, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .KafFinal],
    [.Mem, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 95 ∧ verseTotal .Hebrew v0_165 = 7472 := ⟨rfl, rfl⟩

/-- Judges 6:22 (Pym 72, 2330). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 72 ∧ verseTotal .Hebrew v0_166 = 2330 := ⟨rfl, rfl⟩

/-- Judges 6:23 (Pym 29, 2264). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 29 ∧ verseTotal .Hebrew v0_167 = 2264 := ⟨rfl, rfl⟩

/-- Judges 6:24 (Pym 62, 2754). -/
def v0_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Bet, .Ayin, .Pe, .Resh, .Tav],
    [.Alef, .Bet, .Yod],
    [.He, .Ayin, .Zayin, .Resh, .Yod]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 62 ∧ verseTotal .Hebrew v0_168 = 2754 := ⟨rfl, rfl⟩

/-- Judges 6:25 (Pym 98, 8086). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.Pe, .Resh],
    [.He, .Shin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Pe, .Resh],
    [.He, .Shin, .Nun, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Samekh, .Tav],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Bet, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Shin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .Kaf, .Resh, .Tav]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 98 ∧ verseTotal .Hebrew v0_169 = 8086 := ⟨rfl, rfl⟩

/-- Judges 6:26 (Pym 78, 6161). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Mem, .Ayin, .Vav, .Zayin],
    [.He, .Zayin, .He],
    [.Bet, .Mem, .Ayin, .Resh, .Kaf, .He],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Pe, .Resh],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .He],
    [.Bet, .Ayin, .Tsadi, .Yod],
    [.He, .Alef, .Shin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Kaf, .Resh, .Tav]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 78 ∧ verseTotal .Hebrew v0_170 = 6161 := ⟨rfl, rfl⟩

/-- Judges 6:27 (Pym 91, 6572). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Ayin, .Shin, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 91 ∧ verseTotal .Hebrew v0_171 = 6572 := ⟨rfl, rfl⟩

/-- Judges 6:28 (Pym 77, 5273). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Tav, .TsadiFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .He, .Alef, .Shin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Resh, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Resh],
    [.He, .Shin, .Nun, .Yod],
    [.He, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.He, .Bet, .Nun, .Vav, .Yod]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 77 ∧ verseTotal .Hebrew v0_172 = 5273 := ⟨rfl, rfl⟩

/-- Judges 6:29 (Pym 66, 3857). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Mem, .Yod],
    [.Ayin, .Shin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Dalet, .Resh, .Shin, .Vav],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Ayin, .Shin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 66 ∧ verseTotal .Hebrew v0_173 = 3857 := ⟨rfl, rfl⟩

/-- Judges 6:30 (Pym 66, 5207). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Shin],
    [.He, .Vav, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Kaf, .Yod],
    [.Nun, .Tav, .TsadiFinal],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Bet, .Ayin, .Lamed],
    [.Vav, .Kaf, .Yod],
    [.Kaf, .Resh, .Tav],
    [.He, .Alef, .Shin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 66 ∧ verseTotal .Hebrew v0_174 = 5207 := ⟨rfl, rfl⟩

/-- Judges 6:31 (Pym 99, 7391). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Alef, .Tav, .MemFinal],
    [.Tav, .Resh, .Yod, .Bet, .Vav, .NunFinal],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Alef, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Vav, .Shin, .Yod, .Ayin, .Vav, .NunFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Yod, .Bet],
    [.Lamed, .Vav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Alef, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Resh, .Bet],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Tav, .TsadiFinal],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 99 ∧ verseTotal .Hebrew v0_175 = 7391 := ⟨rfl, rfl⟩

/-- Judges 6:32 (Pym 45, 2372). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Bet],
    [.Bet, .Vav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Tav, .TsadiFinal],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het, .Vav]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 45 ∧ verseTotal .Hebrew v0_176 = 2372 := ⟨rfl, rfl⟩

/-- Judges 6:33 (Pym 49, 1747). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 49 ∧ verseTotal .Hebrew v0_177 = 1747 := ⟨rfl, rfl⟩

/-- Judges 6:34 (Pym 45, 2999). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Shin, .He],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Yod, .Tav, .Qof, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Alef, .Bet, .Yod, .Ayin, .Zayin, .Resh],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 45 ∧ verseTotal .Hebrew v0_178 = 2999 := ⟨rfl, rfl⟩

/-- Judges 6:35 (Pym 71, 3967). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Bet, .Alef, .Shin, .Resh],
    [.Vav, .Bet, .Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 71 ∧ verseTotal .Hebrew v0_179 = 3967 := ⟨rfl, rfl⟩

/-- Judges 6:36 (Pym 47, 3404). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .KafFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 47 ∧ verseTotal .Hebrew v0_180 = 3404 := ⟨rfl, rfl⟩

/-- Judges 6:37 (Pym 86, 6029). -/
def v0_181 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Yod, .Gimel],
    [.Alef, .Tav],
    [.Gimel, .Zayin, .Tav],
    [.He, .Tsadi, .Mem, .Resh],
    [.Bet, .Gimel, .Resh, .NunFinal],
    [.Alef, .MemFinal],
    [.Tet, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Zayin, .He],
    [.Lamed, .Bet, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Het, .Resh, .Bet],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Shin, .Yod, .Ayin],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 86 ∧ verseTotal .Hebrew v0_181 = 6029 := ⟨rfl, rfl⟩

/-- Judges 6:38 (Pym 49, 2446). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Zayin, .Resh],
    [.Alef, .Tav],
    [.He, .Gimel, .Zayin, .He],
    [.Vav, .Yod, .Mem, .TsadiFinal],
    [.Tet, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Zayin, .He],
    [.Mem, .Lamed, .Vav, .Alef],
    [.He, .Samekh, .Pe, .Lamed],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 49 ∧ verseTotal .Hebrew v0_182 = 2446 := ⟨rfl, rfl⟩

/-- Judges 6:39 (Pym 89, 2886). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Het, .Resh],
    [.Alef, .Pe, .KafFinal],
    [.Bet, .Yod],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Alef, .KafFinal],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Alef, .Nun, .Samekh, .He],
    [.Nun, .Alef],
    [.Resh, .Qof],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Bet, .Gimel, .Zayin, .He],
    [.Yod, .He, .Yod],
    [.Nun, .Alef],
    [.Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.He, .Gimel, .Zayin, .He],
    [.Lamed, .Bet, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Yod, .He],
    [.Tet, .Lamed]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 89 ∧ verseTotal .Hebrew v0_183 = 2886 := ⟨rfl, rfl⟩

/-- Judges 6:40 (Pym 51, 1480). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .He, .Yod],
    [.Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.He, .Gimel, .Zayin, .He],
    [.Lamed, .Bet, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Yod, .He],
    [.Tet, .Lamed]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 51 ∧ verseTotal .Hebrew v0_184 = 1480 := ⟨rfl, rfl⟩

/-- Judges 7:1 (Pym 76, 3952). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.He, .Vav, .Alef],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .NunFinal],
    [.Het, .Resh, .Dalet],
    [.Vav, .Mem, .Het, .Nun, .He],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.He, .Yod, .He],
    [.Lamed, .Vav],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Mem, .Gimel, .Bet, .Ayin, .Tav],
    [.He, .Mem, .Vav, .Resh, .He],
    [.Bet, .Ayin, .Mem, .Qof]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 76 ∧ verseTotal .Hebrew v0_185 = 3952 := ⟨rfl, rfl⟩

/-- Judges 7:2 (Pym 71, 5300). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Resh, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Mem, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Pe, .NunFinal],
    [.Yod, .Tav, .Pe, .Alef, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Dalet, .Yod],
    [.He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Lamed, .Yod]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 71 ∧ verseTotal .Hebrew v0_186 = 5300 := ⟨rfl, rfl⟩

/-- Judges 7:3 (Pym 83, 6177). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Resh, .Alef],
    [.Nun, .Alef],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Resh, .Alef],
    [.Vav, .Het, .Resh, .Dalet],
    [.Yod, .Shin, .Bet],
    [.Vav, .Yod, .Tsadi, .Pe, .Resh],
    [.Mem, .He, .Resh],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Resh, .Vav]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 83 ∧ verseTotal .Hebrew v0_187 = 6177 := ⟨rfl, rfl⟩

/-- Judges 7:4 (Pym 111, 5465). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Resh, .Bet],
    [.He, .Vav, .Resh, .Dalet],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Resh, .Pe, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Zayin, .He],
    [.Yod, .Lamed, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Lamed, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Zayin, .He],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .KafFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 111 ∧ verseTotal .Hebrew v0_188 = 5465 := ⟨rfl, rfl⟩

/-- Judges 7:5 (Pym 96, 6586). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Resh, .Dalet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Qof],
    [.Bet, .Lamed, .Shin, .Vav, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Qof],
    [.He, .Kaf, .Lamed, .Bet],
    [.Tav, .Tsadi, .Yod, .Gimel],
    [.Alef, .Vav, .Tav, .Vav],
    [.Lamed, .Bet, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .Resh, .Ayin],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .Vav],
    [.Lamed, .Shin, .Tav, .Vav, .Tav]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 96 ∧ verseTotal .Hebrew v0_189 = 6586 := ⟨rfl, rfl⟩

/-- Judges 7:6 (Pym 64, 5026). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Mem, .Lamed, .Qof, .Qof, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Resh, .Ayin, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 64 ∧ verseTotal .Hebrew v0_190 = 5026 := ⟨rfl, rfl⟩

/-- Judges 7:7 (Pym 77, 5186). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Bet, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Mem, .Lamed, .Qof, .Qof, .Yod, .MemFinal],
    [.Alef, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 77 ∧ verseTotal .Hebrew v0_191 = 5186 := ⟨rfl, rfl⟩

/-- Judges 7:8 (Pym 93, 7149). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .He],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Pe, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .Het],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Het, .Zayin, .Yod, .Qof],
    [.Vav, .Mem, .Het, .Nun, .He],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.He, .Yod, .He],
    [.Lamed, .Vav],
    [.Mem, .Tav, .Het, .Tav],
    [.Bet, .Ayin, .Mem, .Qof]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 93 ∧ verseTotal .Hebrew v0_192 = 7149 := ⟨rfl, rfl⟩

/-- Judges 7:9 (Pym 47, 1842). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .MemFinal],
    [.Resh, .Dalet],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Tav, .Yod, .Vav],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 47 ∧ verseTotal .Hebrew v0_193 = 1842 := ⟨rfl, rfl⟩

/-- Judges 7:10 (Pym 33, 2678). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav, .He],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Resh, .Dalet],
    [.Alef, .Tav, .He],
    [.Vav, .Pe, .Resh, .He],
    [.Nun, .Ayin, .Resh, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 33 ∧ verseTotal .Hebrew v0_194 = 2678 := ⟨rfl, rfl⟩

/-- Judges 7:11 (Pym 70, 4721). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Mem, .He],
    [.Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Vav, .Alef, .Het, .Resh],
    [.Tav, .Het, .Zayin, .Qof, .Nun, .He],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Tav],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Resh, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Pe, .Resh, .He],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Qof, .Tsadi, .He],
    [.He, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Het, .Nun, .He]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 70 ∧ verseTotal .Hebrew v0_195 = 4721 := ⟨rfl, rfl⟩

/-- Judges 7:12 (Pym 67, 3636). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Kaf, .Alef, .Resh, .Bet, .He],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Lamed, .Gimel, .Mem, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Het, .Vav, .Lamed],
    [.Shin, .Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 67 ∧ verseTotal .Hebrew v0_196 = 3636 := ⟨rfl, rfl⟩

/-- Judges 7:13 (Pym 115, 4688). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Het, .Lamed, .Mem, .Tav, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Tsadi, .Lamed, .Vav, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Tav, .He, .Pe, .KafFinal],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Vav, .Yod, .He, .Pe, .Kaf, .He, .Vav],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Nun, .Pe, .Lamed],
    [.He, .Alef, .He, .Lamed]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 115 ∧ verseTotal .Hebrew v0_197 = 4688 := ⟨rfl, rfl⟩

/-- Judges 7:14 (Pym 76, 4873). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Alef, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 76 ∧ verseTotal .Hebrew v0_198 = 4873 := ⟨rfl, rfl⟩

/-- Judges 7:15 (Pym 85, 5751). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Het, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Vav, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .He],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 85 ∧ verseTotal .Hebrew v0_199 = 5751 := ⟨rfl, rfl⟩

/-- Judges 7:16 (Pym 66, 5765). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .TsadiFinal],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Shin, .Lamed, .Shin, .He],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Dalet, .Yod, .MemFinal],
    [.Resh, .Qof, .Yod, .MemFinal],
    [.Vav, .Lamed, .Pe, .Dalet, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Kaf, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 66 ∧ verseTotal .Hebrew v0_200 = 5765 := ⟨rfl, rfl⟩

/-- Judges 7:17 (Pym 63, 4216). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Tav, .Resh, .Alef, .Vav],
    [.Vav, .Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Alef],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 63 ∧ verseTotal .Hebrew v0_201 = 4216 := ⟨rfl, rfl⟩

/-- Judges 7:18 (Pym 73, 6667). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Ayin, .Tav, .Yod],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Yod],
    [.Vav, .Tav, .Qof, .Ayin, .Tav, .MemFinal],
    [.Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Gimel, .Dalet, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 73 ∧ verseTotal .Hebrew v0_202 = 6667 := ⟨rfl, rfl⟩

/-- Judges 7:19 (Pym 95, 7448). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Mem, .Het, .Nun, .He],
    [.Resh, .Alef, .Shin],
    [.He, .Alef, .Shin, .Mem, .Resh, .Tav],
    [.He, .Tav, .Yod, .Kaf, .Vav, .Nun, .He],
    [.Alef, .KafFinal],
    [.He, .Qof, .MemFinal],
    [.He, .Qof, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Vav, .Nun, .Pe, .Vav, .TsadiFinal],
    [.He, .Kaf, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .MemFinal]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 95 ∧ verseTotal .Hebrew v0_203 = 7448 := ⟨rfl, rfl⟩

/-- Judges 7:20 (Pym 98, 7054). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Resh, .Vav],
    [.He, .Kaf, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Zayin, .Yod, .Qof, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Mem, .Alef, .Vav, .Lamed, .MemFinal],
    [.Bet, .Lamed, .Pe, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Yod, .Mem, .Yod, .Nun, .MemFinal],
    [.He, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Lamed, .Tav, .Qof, .Vav, .Ayin],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Het, .Resh, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Gimel, .Dalet, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 98 ∧ verseTotal .Hebrew v0_204 = 7054 := ⟨rfl, rfl⟩

/-- Judges 7:21 (Pym 46, 2386). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Kaf, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Resh, .Yod, .Ayin, .Vav],
    [.Vav, .Yod, .Nun, .Yod, .Samekh, .Vav]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 46 ∧ verseTotal .Hebrew v0_205 = 2386 := ⟨rfl, rfl⟩

/-- Judges 7:22 (Pym 91, 7840). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Het, .Resh, .Bet],
    [.Alef, .Yod, .Shin],
    [.Bet, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Nun, .Samekh],
    [.He, .Mem, .Het, .Nun, .He],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Shin, .Tet, .He],
    [.Tsadi, .Resh, .Resh, .Tav, .He],
    [.Ayin, .Dalet],
    [.Shin, .Pe, .Tav],
    [.Alef, .Bet, .Lamed],
    [.Mem, .Het, .Vav, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Tet, .Bet, .Tav]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 91 ∧ verseTotal .Hebrew v0_206 = 7840 := ⟨rfl, rfl⟩

/-- Judges 7:23 (Pym 48, 3505). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Mem, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Vav, .Mem, .NunFinal],
    [.Kaf, .Lamed],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 48 ∧ verseTotal .Hebrew v0_207 = 3505 := ⟨rfl, rfl⟩

/-- Judges 7:24 (Pym 114, 7437). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Resh, .Dalet, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Lamed, .Kaf, .Dalet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Bet, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Bet, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 114 ∧ verseTotal .Hebrew v0_208 = 7437 := ⟨rfl, rfl⟩

/-- Judges 7:25 (Pym 108, 6410). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Shin, .Nun, .Yod],
    [.Shin, .Resh, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Alef, .Bet],
    [.Vav, .Yod, .He, .Resh, .Gimel, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Resh, .Bet],
    [.Bet, .Tsadi, .Vav, .Resh],
    [.Ayin, .Vav, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Alef, .Bet],
    [.He, .Resh, .Gimel, .Vav],
    [.Bet, .Yod, .Qof, .Bet],
    [.Zayin, .Alef, .Bet],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Resh, .Alef, .Shin],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Zayin, .Alef, .Bet],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 108 ∧ verseTotal .Hebrew v0_209 = 6410 := ⟨rfl, rfl⟩

/-- Judges 8:1 (Pym 78, 4873). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Qof, .Resh, .Alef, .Vav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.He, .Lamed, .Kaf, .Tav],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Yod, .Resh, .Yod, .Bet, .Vav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Het, .Zayin, .Qof, .He]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 78 ∧ verseTotal .Hebrew v0_210 = 4873 := ⟨rfl, rfl⟩

/-- Judges 8:2 (Pym 51, 3291). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Ayin, .Tav, .He],
    [.Kaf, .Kaf, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Tet, .Vav, .Bet],
    [.Ayin, .Lamed, .Lamed, .Vav, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Tsadi, .Yod, .Resh],
    [.Alef, .Bet, .Yod, .Ayin, .Zayin, .Resh]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 51 ∧ verseTotal .Hebrew v0_211 = 3291 := ⟨rfl, rfl⟩

/-- Judges 8:3 (Pym 75, 5689). -/
def v0_212 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Alef, .Bet],
    [.Vav, .Mem, .He],
    [.Yod, .Kaf, .Lamed, .Tav, .Yod],
    [.Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .MemFinal],
    [.Alef, .Zayin],
    [.Resh, .Pe, .Tav, .He],
    [.Resh, .Vav, .Het, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Dalet, .Bet, .Resh, .Vav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 75 ∧ verseTotal .Hebrew v0_212 = 5689 := ⟨rfl, rfl⟩

/-- Judges 8:4 (Pym 50, 3567). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .Nun, .He],
    [.Ayin, .Bet, .Resh],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Yod, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Dalet, .Pe, .Yod, .MemFinal]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 50 ∧ verseTotal .Hebrew v0_213 = 3567 := ⟨rfl, rfl⟩

/-- Judges 8:5 (Pym 76, 4633). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Nun, .Shin, .Yod],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Tav, .Nun, .Vav],
    [.Nun, .Alef],
    [.Kaf, .Kaf, .Resh, .Vav, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Pe, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Zayin, .Bet, .Het],
    [.Vav, .Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 76 ∧ verseTotal .Hebrew v0_214 = 4633 := ⟨rfl, rfl⟩

/-- Judges 8:6 (Pym 44, 2923). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Resh, .Yod],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.He, .Kaf, .PeFinal],
    [.Zayin, .Bet, .Het],
    [.Vav, .Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Ayin, .Tav, .He],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Tsadi, .Bet, .Alef, .KafFinal],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 44 ∧ verseTotal .Hebrew v0_215 = 2923 := ⟨rfl, rfl⟩

/-- Judges 8:7 (Pym 70, 5804). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Kaf, .NunFinal],
    [.Bet, .Tav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Vav, .Dalet, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Tsadi, .Yod],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Resh, .Qof, .Nun, .Yod, .MemFinal]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 70 ∧ verseTotal .Hebrew v0_216 = 5804 := ⟨rfl, rfl⟩

/-- Judges 8:8 (Pym 59, 3976). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .MemFinal],
    [.Pe, .Nun, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Pe, .Nun, .Vav, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Nun, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Samekh, .Kaf, .Vav, .Tav]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 59 ∧ verseTotal .Hebrew v0_217 = 3976 := ⟨rfl, rfl⟩

/-- Judges 8:9 (Pym 44, 2818). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Lamed, .Alef, .Nun, .Shin, .Yod],
    [.Pe, .Nun, .Vav, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Shin, .Vav, .Bet, .Yod],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Dalet, .Lamed],
    [.He, .Zayin, .He]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 44 ∧ verseTotal .Hebrew v0_218 = 2818 := ⟨rfl, rfl⟩

/-- Judges 8:10 (Pym 86, 5764). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Bet, .Het],
    [.Vav, .Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Bet, .Qof, .Resh, .Qof, .Resh],
    [.Vav, .Mem, .Het, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Mem, .MemFinal],
    [.Kaf, .Het, .Mem, .Shin, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Vav, .He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 86 ∧ verseTotal .Hebrew v0_219 = 5764 := ⟨rfl, rfl⟩

/-- Judges 8:11 (Pym 60, 1955). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Shin, .Kaf, .Vav, .Nun, .Yod],
    [.Bet, .Alef, .He, .Lamed, .Yod, .MemFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Lamed, .Nun, .Bet, .Het],
    [.Vav, .Yod, .Gimel, .Bet, .He, .He],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .He, .Mem, .Het, .Nun, .He],
    [.He, .Yod, .He],
    [.Bet, .Tet, .Het]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 60 ∧ verseTotal .Hebrew v0_220 = 1955 := ⟨rfl, rfl⟩

/-- Judges 8:12 (Pym 70, 3536). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Vav, .Samekh, .Vav],
    [.Zayin, .Bet, .Het],
    [.Vav, .Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.He, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 70 ∧ verseTotal .Hebrew v0_221 = 3536 := ⟨rfl, rfl⟩

/-- Judges 8:13 (Pym 33, 1526). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.He, .Het, .Resh, .Samekh]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 33 ∧ verseTotal .Hebrew v0_222 = 1526 := ⟨rfl, rfl⟩

/-- Judges 8:14 (Pym 63, 5212). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Nun, .Ayin, .Resh],
    [.Mem, .Alef, .Nun, .Shin, .Yod],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .He, .Vav],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Shin, .Resh, .Yod],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Yod, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 63 ∧ verseTotal .Hebrew v0_223 = 5212 := ⟨rfl, rfl⟩

/-- Judges 8:15 (Pym 86, 5587). -/
def v0_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Zayin, .Bet, .Het],
    [.Vav, .Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Het, .Resh, .Pe, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Kaf, .PeFinal],
    [.Zayin, .Bet, .Het],
    [.Vav, .Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Ayin, .Tav, .He],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .KafFinal],
    [.He, .Yod, .Ayin, .Pe, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 86 ∧ verseTotal .Hebrew v0_224 = 5587 := ⟨rfl, rfl⟩

/-- Judges 8:16 (Pym 53, 4040). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Qof, .Vav, .Tsadi, .Yod],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Resh, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Bet, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Samekh, .Kaf, .Vav, .Tav]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 53 ∧ verseTotal .Hebrew v0_225 = 4040 := ⟨rfl, rfl⟩

/-- Judges 8:17 (Pym 30, 2462). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Pe, .Nun, .Vav, .Alef, .Lamed],
    [.Nun, .Tav, .TsadiFinal],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 30 ∧ verseTotal .Hebrew v0_226 = 2462 := ⟨rfl, rfl⟩

/-- Judges 8:18 (Pym 70, 4134). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Zayin, .Bet, .Het],
    [.Vav, .Alef, .Lamed],
    [.Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Alef, .Yod, .Pe, .He],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Gimel, .Tav, .MemFinal],
    [.Bet, .Tav, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Kaf, .Mem, .Vav, .He, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Tav, .Alef, .Resh],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 70 ∧ verseTotal .Hebrew v0_227 = 4134 := ⟨rfl, rfl⟩

/-- Judges 8:19 (Pym 44, 2534). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .Mem, .Yod],
    [.He, .MemFinal],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Vav],
    [.He, .Het, .Yod, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Resh, .Gimel, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 44 ∧ verseTotal .Hebrew v0_228 = 2534 := ⟨rfl, rfl⟩

/-- Judges 8:20 (Pym 53, 3647). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .Tav, .Resh],
    [.Bet, .Kaf, .Vav, .Resh, .Vav],
    [.Qof, .Vav, .MemFinal],
    [.He, .Resh, .Gimel],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Lamed, .PeFinal],
    [.He, .Nun, .Ayin, .Resh],
    [.Het, .Resh, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Nun, .Ayin, .Resh]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 53 ∧ verseTotal .Hebrew v0_229 = 3647 := ⟨rfl, rfl⟩

/-- Judges 8:21 (Pym 94, 5998). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Zayin, .Bet, .Het],
    [.Vav, .Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Qof, .Vav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Bet, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Yod, .Shin],
    [.Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Lamed, .Mem, .Nun, .Ayin],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Shin, .He, .Resh, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tsadi, .Vav, .Alef, .Resh, .Yod],
    [.Gimel, .Mem, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 94 ∧ verseTotal .Hebrew v0_230 = 5998 := ⟨rfl, rfl⟩

/-- Judges 8:22 (Pym 60, 3463). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Mem, .Shin, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .KafFinal],
    [.Gimel, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Shin, .Ayin, .Tav, .Nun, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 60 ∧ verseTotal .Hebrew v0_231 = 3463 := ⟨rfl, rfl⟩

/-- Judges 8:23 (Pym 50, 2000). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Shin, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Shin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Mem, .Shin, .Lamed],
    [.Bet, .Kaf, .MemFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 50 ∧ verseTotal .Hebrew v0_232 = 2000 := ⟨rfl, rfl⟩

/-- Judges 8:24 (Pym 66, 3317). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Shin, .Alef, .Lamed, .He],
    [.Mem, .Kaf, .MemFinal],
    [.Shin, .Alef, .Lamed, .He],
    [.Vav, .Tav, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Yod, .Shin],
    [.Nun, .Zayin, .MemFinal],
    [.Shin, .Lamed, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Zayin, .Mem, .Yod],
    [.Zayin, .He, .Bet],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed, .Yod, .MemFinal],
    [.He, .MemFinal]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 66 ∧ verseTotal .Hebrew v0_233 = 3317 := ⟨rfl, rfl⟩

/-- Judges 8:25 (Pym 46, 4153). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Tav, .Vav, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Pe, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Shin, .Mem, .He],
    [.Alef, .Yod, .Shin],
    [.Nun, .Zayin, .MemFinal],
    [.Shin, .Lamed, .Lamed, .Vav]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 46 ∧ verseTotal .Hebrew v0_234 = 4153 := ⟨rfl, rfl⟩

/-- Judges 8:26 (Pym 104, 6330). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Nun, .Zayin, .Mem, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Shin, .He, .Resh, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Tet, .Pe, .Vav, .Tav],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod],
    [.He, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Shin, .Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Lamed, .Bet, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Nun, .Qof, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tsadi, .Vav, .Alef, .Resh, .Yod],
    [.Gimel, .Mem, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 104 ∧ verseTotal .Hebrew v0_235 = 6330 := ⟨rfl, rfl⟩

/-- Judges 8:27 (Pym 76, 4579). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Vav, .Tav, .Vav],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Yod, .Tsadi, .Gimel],
    [.Alef, .Vav, .Tav, .Vav],
    [.Bet, .Ayin, .Yod, .Resh, .Vav],
    [.Bet, .Ayin, .Pe, .Resh, .He],
    [.Vav, .Yod, .Zayin, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Mem, .Vav, .Qof, .Shin]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 76 ∧ verseTotal .Hebrew v0_236 = 4579 := ⟨rfl, rfl⟩

/-- Judges 8:28 (Pym 63, 4482). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Nun, .Ayin],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Vav],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Resh, .Alef, .Shin, .MemFinal],
    [.Vav, .Tav, .Shin, .Qof, .Tet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Yod, .Mem, .Yod],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 63 ∧ verseTotal .Hebrew v0_237 = 4482 := ⟨rfl, rfl⟩

/-- Judges 8:29 (Pym 24, 1485). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 24 ∧ verseTotal .Hebrew v0_238 = 1485 := ⟨rfl, rfl⟩

/-- Judges 8:30 (Pym 42, 2156). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.He, .Yod, .Vav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.Yod, .Resh, .Kaf, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Bet, .Vav, .Tav],
    [.He, .Yod, .Vav],
    [.Lamed, .Vav]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 42 ∧ verseTotal .Hebrew v0_239 = 2156 := ⟨rfl, rfl⟩

/-- Judges 8:31 (Pym 42, 2700). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Kaf, .MemFinal],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Yod, .Alef],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 42 ∧ verseTotal .Hebrew v0_240 = 2700 := ⟨rfl, rfl⟩

/-- Judges 8:32 (Pym 54, 2919). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Shin],
    [.Bet, .Shin, .Yod, .Bet, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Qof, .Bet, .Resh],
    [.Yod, .Vav, .Alef, .Shin],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Ayin, .Pe, .Resh, .He],
    [.Alef, .Bet, .Yod],
    [.He, .Ayin, .Zayin, .Resh, .Yod]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 54 ∧ verseTotal .Hebrew v0_241 = 2919 := ⟨rfl, rfl⟩

/-- Judges 8:33 (Pym 66, 3790). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Mem, .Tav],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Zayin, .Nun, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Ayin, .Lamed],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 66 ∧ verseTotal .Hebrew v0_242 = 3790 := ⟨rfl, rfl⟩

/-- Judges 8:34 (Pym 52, 2299). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.He, .Mem, .Tsadi, .Yod, .Lamed],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 52 ∧ verseTotal .Hebrew v0_243 = 2299 := ⟨rfl, rfl⟩

/-- Judges 8:35 (Pym 45, 3076). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Het, .Samekh, .Dalet],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Gimel, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 45 ∧ verseTotal .Hebrew v0_244 = 3076 := ⟨rfl, rfl⟩

/-- Judges 9:1 (Pym 62, 2961). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Alef, .Mem, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 62 ∧ verseTotal .Hebrew v0_245 = 2961 := ⟨rfl, rfl⟩

/-- Judges 9:2 (Pym 89, 4990). -/
def v0_246 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Vav],
    [.Nun, .Alef],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Mem, .He],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Mem, .Shin, .Lamed],
    [.Bet, .Kaf, .MemFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Alef, .MemFinal],
    [.Mem, .Shin, .Lamed],
    [.Bet, .Kaf, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Vav, .Zayin, .Kaf, .Resh, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Tsadi, .Mem, .Kaf, .MemFinal],
    [.Vav, .Bet, .Shin, .Resh, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 89 ∧ verseTotal .Hebrew v0_246 = 4990 := ⟨rfl, rfl⟩

/-- Judges 9:3 (Pym 74, 2538). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Het, .Yod],
    [.Alef, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Tet],
    [.Lamed, .Bet, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 74 ∧ verseTotal .Hebrew v0_247 = 2538 := ⟨rfl, rfl⟩

/-- Judges 9:4 (Pym 66, 4151). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .Shin, .Kaf, .Resh],
    [.Bet, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Pe, .Het, .Zayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 66 ∧ verseTotal .Hebrew v0_248 = 4151 := ⟨rfl, rfl⟩

/-- Judges 9:5 (Pym 77, 5221). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Ayin, .Pe, .Resh, .Tav, .He],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Yod, .Vav, .Tav, .Resh],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.He, .Qof, .Tet, .NunFinal],
    [.Kaf, .Yod],
    [.Nun, .Het, .Bet, .Alef]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 77 ∧ verseTotal .Hebrew v0_249 = 5221 := ⟨rfl, rfl⟩

/-- Judges 9:6 (Pym 65, 3240). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Vav, .Alef],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .Vav, .NunFinal],
    [.Mem, .Tsadi, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Kaf, .MemFinal]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 65 ∧ verseTotal .Hebrew v0_250 = 3240 := ⟨rfl, rfl⟩

/-- Judges 9:7 (Pym 80, 4329). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Yod, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Resh],
    [.Gimel, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 80 ∧ verseTotal .Hebrew v0_251 = 4329 := ⟨rfl, rfl⟩

/-- Judges 9:8 (Pym 45, 1937). -/
def v0_252 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .KafFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Het],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Zayin, .Yod, .Tav],
    [.Mem, .Lamed, .Vav, .Kaf, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 45 ∧ verseTotal .Hebrew v0_252 = 1937 := ⟨rfl, rfl⟩

/-- Judges 9:9 (Pym 62, 3966). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Zayin, .Yod, .Tav],
    [.He, .Het, .Dalet, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Shin, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod],
    [.Yod, .Kaf, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Lamed, .Nun, .Vav, .Ayin],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 62 ∧ verseTotal .Hebrew v0_253 = 3966 := ⟨rfl, rfl⟩

/-- Judges 9:10 (Pym 30, 1691). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Tav, .Alef, .Nun, .He],
    [.Lamed, .Kaf, .Yod],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 30 ∧ verseTotal .Hebrew v0_254 = 1691 := ⟨rfl, rfl⟩

/-- Judges 9:11 (Pym 56, 4835). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Tav, .Alef, .Nun, .He],
    [.He, .Het, .Dalet, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Tav, .Qof, .Yod],
    [.Vav, .Alef, .Tav],
    [.Tav, .Nun, .Vav, .Bet, .Tav, .Yod],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Lamed, .Nun, .Vav, .Ayin],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 56 ∧ verseTotal .Hebrew v0_255 = 4835 := ⟨rfl, rfl⟩

/-- Judges 9:12 (Pym 30, 1374). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Pe, .NunFinal],
    [.Lamed, .Kaf, .Yod],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Vav, .Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 30 ∧ verseTotal .Hebrew v0_256 = 1374 := ⟨rfl, rfl⟩

/-- Judges 9:13 (Pym 59, 4472). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Gimel, .Pe, .NunFinal],
    [.He, .Het, .Dalet, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tav, .Yod, .Resh, .Vav, .Shin, .Yod],
    [.He, .Mem, .Shin, .Mem, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Lamed, .Nun, .Vav, .Ayin],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 59 ∧ verseTotal .Hebrew v0_257 = 4472 := ⟨rfl, rfl⟩

/-- Judges 9:14 (Pym 32, 1290). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Tet, .Dalet],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 32 ∧ verseTotal .Hebrew v0_258 = 1290 := ⟨rfl, rfl⟩

/-- Judges 9:15 (Pym 86, 4989). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Tet, .Dalet],
    [.Alef, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Bet, .Alef, .Mem, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .Het, .Yod, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Het, .Samekh, .Vav],
    [.Bet, .Tsadi, .Lamed, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Tav, .Tsadi, .Alef],
    [.Alef, .Shin],
    [.Mem, .NunFinal],
    [.He, .Alef, .Tet, .Dalet],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Resh, .Zayin, .Yod],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 86 ∧ verseTotal .Hebrew v0_259 = 4989 := ⟨rfl, rfl⟩

/-- Judges 9:16 (Pym 81, 6176). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .MemFinal],
    [.Bet, .Alef, .Mem, .Tav],
    [.Vav, .Bet, .Tav, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Vav, .Tav, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Tet, .Vav, .Bet, .He],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Vav, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Kaf, .Gimel, .Mem, .Vav, .Lamed],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 81 ∧ verseTotal .Hebrew v0_260 = 6176 := ⟨rfl, rfl⟩

/-- Judges 9:17 (Pym 45, 2867). -/
def v0_261 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Vav, .Yod, .Tsadi, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 45 ∧ verseTotal .Hebrew v0_261 = 2867 := ⟨rfl, rfl⟩

/-- Judges 9:18 (Pym 88, 6205). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Qof, .Mem, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Tav, .He, .Resh, .Gimel, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Tav, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 88 ∧ verseTotal .Hebrew v0_262 = 6205 := ⟨rfl, rfl⟩

/-- Judges 9:19 (Pym 63, 3782). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Alef, .Mem, .Tav],
    [.Vav, .Bet, .Tav, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Vav, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Shin, .Mem, .Het, .Vav],
    [.Bet, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Bet, .Kaf, .MemFinal]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 63 ∧ verseTotal .Hebrew v0_263 = 3782 := ⟨rfl, rfl⟩

/-- Judges 9:20 (Pym 78, 6075). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Tav, .Tsadi, .Alef],
    [.Alef, .Shin],
    [.Mem, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Vav, .Alef],
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Alef, .Shin],
    [.Mem, .Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Mem, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Vav, .Alef],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 78 ∧ verseTotal .Hebrew v0_264 = 6075 := ⟨rfl, rfl⟩

/-- Judges 9:21 (Pym 41, 2048). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Samekh],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Alef, .Resh, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 41 ∧ verseTotal .Hebrew v0_265 = 2048 := ⟨rfl, rfl⟩

/-- Judges 9:22 (Pym 24, 2290). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Resh],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 24 ∧ verseTotal .Hebrew v0_266 = 2290 := ⟨rfl, rfl⟩

/-- Judges 9:23 (Pym 56, 2242). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Vav, .Het],
    [.Resh, .Ayin, .He],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Yod, .Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Bet, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 56 ∧ verseTotal .Hebrew v0_267 = 2242 := ⟨rfl, rfl⟩

/-- Judges 9:24 (Pym 84, 5127). -/
def v0_268 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Samekh],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Vav, .Dalet, .Mem, .MemFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Gimel],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Zayin, .Qof, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Lamed, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 84 ∧ verseTotal .Hebrew v0_268 = 5127 := ⟨rfl, rfl⟩

/-- Judges 9:25 (Pym 69, 3877). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Zayin, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 69 ∧ verseTotal .Hebrew v0_269 = 3877 := ⟨rfl, rfl⟩

/-- Judges 9:26 (Pym 42, 1458). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Shin, .Kaf, .MemFinal],
    [.Vav, .Yod, .Bet, .Tet, .Het, .Vav],
    [.Bet, .Vav],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 42 ∧ verseTotal .Hebrew v0_270 = 1458 := ⟨rfl, rfl⟩

/-- Judges 9:27 (Pym 79, 4225). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Bet, .Tsadi, .Resh, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Resh, .Mem, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.He, .Lamed, .Vav, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 79 ∧ verseTotal .Hebrew v0_271 = 4225 := ⟨rfl, rfl⟩

/-- Judges 9:28 (Pym 90, 3808). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Mem, .Yod],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Mem, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Bet, .Dalet, .Nun, .Vav],
    [.He, .Lamed, .Alef],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed],
    [.Vav, .Zayin, .Bet, .Lamed],
    [.Pe, .Qof, .Yod, .Dalet, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Bet, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.Nun, .Ayin, .Bet, .Dalet, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 90 ∧ verseTotal .Hebrew v0_272 = 3808 := ⟨rfl, rfl⟩

/-- Judges 9:29 (Pym 55, 2673). -/
def v0_273 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Vav, .Alef, .Samekh, .Yod, .Resh, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Resh, .Bet, .He],
    [.Tsadi, .Bet, .Alef, .KafFinal],
    [.Vav, .Tsadi, .Alef, .He]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 55 ∧ verseTotal .Hebrew v0_273 = 2673 := ⟨rfl, rfl⟩

/-- Judges 9:30 (Pym 35, 2409). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Zayin, .Bet, .Lamed],
    [.Shin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Gimel, .Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .Pe, .Vav]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 35 ∧ verseTotal .Hebrew v0_274 = 2409 := ⟨rfl, rfl⟩

/-- Judges 9:31 (Pym 70, 3544). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .Tav, .Resh, .Mem, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Gimel, .Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Shin, .Kaf, .Mem, .He],
    [.Vav, .He, .Nun, .MemFinal],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 70 ∧ verseTotal .Hebrew v0_275 = 3544 := ⟨rfl, rfl⟩

/-- Judges 9:32 (Pym 32, 2671). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Vav, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Resh, .Bet],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 32 ∧ verseTotal .Hebrew v0_276 = 2671 := ⟨rfl, rfl⟩

/-- Judges 9:33 (Pym 76, 6387). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Kaf, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin],
    [.Tav, .Shin, .Kaf, .Yod, .MemFinal],
    [.Vav, .Pe, .Shin, .Tet, .Tav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Yod, .Dalet, .KafFinal]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 76 ∧ verseTotal .Hebrew v0_277 = 6387 := ⟨rfl, rfl⟩

/-- Judges 9:34 (Pym 47, 2636). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Resh, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 47 ∧ verseTotal .Hebrew v0_278 = 2636 := ⟨rfl, rfl⟩

/-- Judges 9:35 (Pym 54, 3437). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Gimel, .Ayin, .Lamed],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Alef, .Resh, .Bet]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 54 ∧ verseTotal .Hebrew v0_279 = 3437 := ⟨rfl, rfl⟩

/-- Judges 9:36 (Pym 74, 4521). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Gimel, .Ayin, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Zayin, .Bet, .Lamed],
    [.He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Resh, .Dalet],
    [.Mem, .Resh, .Alef, .Shin, .Yod],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Zayin, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Tsadi, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Kaf, .Alef, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 74 ∧ verseTotal .Hebrew v0_280 = 4521 := ⟨rfl, rfl⟩

/-- Judges 9:37 (Pym 65, 3075). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Gimel, .Ayin, .Lamed],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Resh, .Dalet, .Yod, .MemFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Tet, .Bet, .Vav, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Resh, .Alef, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .Alef],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Alef, .Lamed, .Vav, .NunFinal],
    [.Mem, .Ayin, .Vav, .Nun, .Nun, .Yod, .MemFinal]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 65 ∧ verseTotal .Hebrew v0_281 = 3075 := ⟨rfl, rfl⟩

/-- Judges 9:38 (Pym 77, 3956). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Zayin, .Bet, .Lamed],
    [.Alef, .Yod, .He],
    [.Alef, .Pe, .Vav, .Alef],
    [.Pe, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Bet, .Dalet, .Nun, .Vav],
    [.He, .Lamed, .Alef],
    [.Zayin, .He],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Alef, .Samekh, .Tav, .He],
    [.Bet, .Vav],
    [.Tsadi, .Alef],
    [.Nun, .Alef],
    [.Ayin, .Tav, .He],
    [.Vav, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 77 ∧ verseTotal .Hebrew v0_282 = 3956 := ⟨rfl, rfl⟩

/-- Judges 9:39 (Pym 30, 1051). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Gimel, .Ayin, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 30 ∧ verseTotal .Hebrew v0_283 = 1051 := ⟨rfl, rfl⟩

/-- Judges 9:40 (Pym 45, 2365). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .He, .Vav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 45 ∧ verseTotal .Hebrew v0_284 = 2365 := ⟨rfl, rfl⟩

/-- Judges 9:41 (Pym 44, 3273). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .Alef, .Resh, .Vav, .Mem, .He],
    [.Vav, .Yod, .Gimel, .Resh, .Shin],
    [.Zayin, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Gimel, .Ayin, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Mem, .Shin, .Bet, .Tav],
    [.Bet, .Shin, .Kaf, .MemFinal]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 44 ∧ verseTotal .Hebrew v0_285 = 3273 := ⟨rfl, rfl⟩

/-- Judges 9:42 (Pym 32, 1417). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Ayin, .MemFinal],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 32 ∧ verseTotal .Hebrew v0_286 = 1417 := ⟨rfl, rfl⟩

/-- Judges 9:43 (Pym 66, 3801). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Het, .Tsadi, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Shin, .He],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Resh, .Bet],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 66 ∧ verseTotal .Hebrew v0_287 = 3801 := ⟨rfl, rfl⟩

/-- Judges 9:44 (Pym 70, 5523). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Pe, .Shin, .Tet, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Shin, .Nun, .Yod],
    [.He, .Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Pe, .Shin, .Tet, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 70 ∧ verseTotal .Hebrew v0_288 = 5523 := ⟨rfl, rfl⟩

/-- Judges 9:45 (Pym 69, 4209). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.He, .Resh, .Gimel],
    [.Vav, .Yod, .Tav, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Zayin, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .Het]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 69 ∧ verseTotal .Hebrew v0_289 = 4209 := ⟨rfl, rfl⟩

/-- Judges 9:46 (Pym 39, 2450). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Shin, .Kaf, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Tsadi, .Resh, .Yod, .Het],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Yod, .Tav]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 39 ∧ verseTotal .Hebrew v0_290 = 2450 := ⟨rfl, rfl⟩

/-- Judges 9:47 (Pym 32, 1388). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Shin, .Kaf, .MemFinal]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 32 ∧ verseTotal .Hebrew v0_291 = 1388 := ⟨rfl, rfl⟩

/-- Judges 9:48 (Pym 123, 9111). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.He, .Resh],
    [.Tsadi, .Lamed, .Mem, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Dalet, .Mem, .Vav, .Tav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Shin, .Vav, .Kaf, .Tav],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Mem, .He],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Mem, .He, .Resh, .Vav],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Mem, .Vav, .Nun, .Yod]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 123 ∧ verseTotal .Hebrew v0_292 = 9111 := ⟨rfl, rfl⟩

/-- Judges 9:49 (Pym 100, 6472). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Vav, .Kaf, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Resh, .Yod, .Het],
    [.Vav, .Yod, .Tsadi, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Tsadi, .Resh, .Yod, .Het],
    [.Bet, .Alef, .Shin],
    [.Vav, .Yod, .Mem, .Tav, .Vav],
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Shin, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .He]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 100 ∧ verseTotal .Hebrew v0_293 = 6472 := ⟨rfl, rfl⟩

/-- Judges 9:50 (Pym 29, 1335). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Bet, .TsadiFinal],
    [.Vav, .Yod, .Het, .NunFinal],
    [.Bet, .Tav, .Bet, .TsadiFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 29 ∧ verseTotal .Hebrew v0_294 = 1335 := ⟨rfl, rfl⟩

/-- Judges 9:51 (Pym 75, 3401). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Zayin],
    [.He, .Yod, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Shin, .Mem, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Samekh, .Gimel, .Resh, .Vav],
    [.Bet, .Ayin, .Dalet, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Gimel],
    [.He, .Mem, .Gimel, .Dalet, .Lamed]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 75 ∧ verseTotal .Hebrew v0_295 = 3401 := ⟨rfl, rfl⟩

/-- Judges 9:52 (Pym 46, 2262). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Mem, .Gimel, .Dalet, .Lamed],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .Vav],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Ayin, .Dalet],
    [.Pe, .Tav, .Het],
    [.He, .Mem, .Gimel, .Dalet, .Lamed],
    [.Lamed, .Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 46 ∧ verseTotal .Hebrew v0_296 = 2262 := ⟨rfl, rfl⟩

/-- Judges 9:53 (Pym 40, 4084). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Lamed, .KafFinal],
    [.Alef, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Pe, .Lamed, .Het],
    [.Resh, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Gimel, .Lamed, .Gimel, .Lamed, .Tav, .Vav]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 40 ∧ verseTotal .Hebrew v0_297 = 4084 := ⟨rfl, rfl⟩

/-- Judges 9:54 (Pym 76, 5650). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .He, .Resh, .He],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet, .KafFinal],
    [.Vav, .Mem, .Vav, .Tav, .Tav, .Nun, .Yod],
    [.Pe, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Shin, .He],
    [.He, .Resh, .Gimel, .Tav, .He, .Vav],
    [.Vav, .Yod, .Dalet, .Qof, .Resh, .He, .Vav],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 76 ∧ verseTotal .Hebrew v0_298 = 5650 := ⟨rfl, rfl⟩

/-- Judges 9:55 (Pym 36, 2247). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 36 ∧ verseTotal .Hebrew v0_299 = 2247 := ⟨rfl, rfl⟩

/-- Judges 9:56 (Pym 46, 3589). -/
def v0_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Lamed, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 46 ∧ verseTotal .Hebrew v0_300 = 3589 := ⟨rfl, rfl⟩

/-- Judges 9:57 (Pym 53, 4669). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Shin, .Kaf, .MemFinal],
    [.He, .Shin, .Yod, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .MemFinal],
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Qof, .Lamed, .Lamed, .Tav],
    [.Yod, .Vav, .Tav, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Bet, .Ayin, .Lamed]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 53 ∧ verseTotal .Hebrew v0_301 = 4669 := ⟨rfl, rfl⟩

/-- Judges 10:1 (Pym 71, 5124). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Tav, .Vav, .Lamed, .Ayin],
    [.Bet, .NunFinal],
    [.Pe, .Vav, .Alef, .He],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Dalet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .Shin, .Mem, .Yod, .Resh],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 71 ∧ verseTotal .Hebrew v0_302 = 5124 := ⟨rfl, rfl⟩

/-- Judges 10:2 (Pym 38, 4284). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Shin, .Mem, .Yod, .Resh]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 38 ∧ verseTotal .Hebrew v0_303 = 4284 := ⟨rfl, rfl⟩

/-- Judges 10:3 (Pym 44, 3802). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Yod, .Alef, .Yod, .Resh],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod],
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 44 ∧ verseTotal .Hebrew v0_304 = 3802 := ⟨rfl, rfl⟩

/-- Judges 10:4 (Pym 82, 5407). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Het, .Vav, .Tav],
    [.Yod, .Alef, .Yod, .Resh],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 82 ∧ verseTotal .Hebrew v0_305 = 5407 := ⟨rfl, rfl⟩

/-- Judges 10:5 (Pym 18, 1193). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Yod, .Alef, .Yod, .Resh],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Qof, .Mem, .Vav, .NunFinal]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 18 ∧ verseTotal .Hebrew v0_306 = 1193 := ⟨rfl, rfl⟩

/-- Judges 10:6 (Pym 135, 8919). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Bet, .Dalet, .Vav, .He, .Vav]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 135 ∧ verseTotal .Hebrew v0_307 = 8919 := ⟨rfl, rfl⟩

/-- Judges 10:7 (Pym 42, 2316). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Kaf, .Resh, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 42 ∧ verseTotal .Hebrew v0_308 = 2316 := ⟨rfl, rfl⟩

/-- Judges 10:8 (Pym 82, 6748). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin, .Tsadi, .Vav],
    [.Vav, .Yod, .Resh, .Tsadi, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Shin, .Nun, .He],
    [.He, .He, .Yod, .Alef],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 82 ∧ verseTotal .Hebrew v0_309 = 6748 := ⟨rfl, rfl⟩

/-- Judges 10:9 (Pym 64, 3613). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Bet, .Bet, .Yod, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Tsadi, .Resh],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 64 ∧ verseTotal .Hebrew v0_310 = 3613 := ⟨rfl, rfl⟩

/-- Judges 10:10 (Pym 60, 2618). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Kaf, .Yod],
    [.Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 60 ∧ verseTotal .Hebrew v0_311 = 2618 := ⟨rfl, rfl⟩

/-- Judges 10:11 (Pym 55, 3005). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Alef],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Mem, .NunFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 55 ∧ verseTotal .Hebrew v0_312 = 3005 := ⟨rfl, rfl⟩

/-- Judges 10:12 (Pym 50, 2895). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Yod, .Dalet, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Het, .Tsadi, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Tav, .Tsadi, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet, .MemFinal]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 50 ∧ verseTotal .Hebrew v0_313 = 2895 := ⟨rfl, rfl⟩

/-- Judges 10:13 (Pym 49, 3386). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Vav, .Tav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 49 ∧ verseTotal .Hebrew v0_314 = 3386 := ⟨rfl, rfl⟩

/-- Judges 10:14 (Pym 46, 3324). -/
def v0_315 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav, .MemFinal],
    [.Bet, .MemFinal],
    [.He, .Mem, .He],
    [.Yod, .Vav, .Shin, .Yod, .Ayin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.Tsadi, .Resh, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 46 ∧ verseTotal .Hebrew v0_315 = 3324 := ⟨rfl, rfl⟩

/-- Judges 10:15 (Pym 64, 2459). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .He],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .KafFinal],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Nun, .Alef],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 64 ∧ verseTotal .Hebrew v0_316 = 2459 := ⟨rfl, rfl⟩

/-- Judges 10:16 (Pym 51, 3836). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Nun, .Kaf, .Resh],
    [.Mem, .Qof, .Resh, .Bet, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Qof, .Tsadi, .Resh],
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .Ayin, .Mem, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 51 ∧ verseTotal .Hebrew v0_317 = 3836 := ⟨rfl, rfl⟩

/-- Judges 10:17 (Pym 47, 1762). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 47 ∧ verseTotal .Hebrew v0_318 = 1762 := ⟨rfl, rfl⟩

/-- Judges 10:18 (Pym 69, 3946). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Mem, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Lamed],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 69 ∧ verseTotal .Hebrew v0_319 = 3946 := ⟨rfl, rfl⟩

/-- Judges 11:1 (Pym 49, 2411). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod],
    [.He, .Yod, .He],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Shin, .He],
    [.Zayin, .Vav, .Nun, .He],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Pe, .Tav, .Het]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 49 ∧ verseTotal .Hebrew v0_320 = 2411 := ⟨rfl, rfl⟩

/-- Judges 11:2 (Pym 79, 5946). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Alef, .Shin, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Yod, .Gimel, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .Pe, .Tav, .Het],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Het, .Lamed],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Shin, .He],
    [.Alef, .Het, .Resh, .Tav],
    [.Alef, .Tav, .He]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 79 ∧ verseTotal .Hebrew v0_321 = 5946 := ⟨rfl, rfl⟩

/-- Judges 11:3 (Pym 59, 3637). -/
def v0_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Yod, .Pe, .Tav, .Het],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Yod, .Tav, .Lamed, .Qof, .Tet, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 59 ∧ verseTotal .Hebrew v0_322 = 3637 := ⟨rfl, rfl⟩

/-- Judges 11:4 (Pym 29, 1150). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 29 ∧ verseTotal .Hebrew v0_323 = 1150 := ⟨rfl, rfl⟩

/-- Judges 11:5 (Pym 57, 3696). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Het, .Mem, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Yod, .Pe, .Tav, .Het],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 57 ∧ verseTotal .Hebrew v0_324 = 3696 := ⟨rfl, rfl⟩

/-- Judges 11:6 (Pym 42, 2017). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod, .Pe, .Tav, .Het],
    [.Lamed, .Kaf, .He],
    [.Vav, .He, .Yod, .Yod, .Tav, .He],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Qof, .Tsadi, .Yod, .NunFinal],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .He],
    [.Bet, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 42 ∧ verseTotal .Hebrew v0_325 = 2017 := ⟨rfl, rfl⟩

/-- Judges 11:7 (Pym 72, 6170). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Pe, .Tav, .Het],
    [.Lamed, .Zayin, .Qof, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.He, .Lamed, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Nun, .Alef, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Vav, .Tav, .Gimel, .Resh, .Shin, .Vav, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Tav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Resh],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 72 ∧ verseTotal .Hebrew v0_326 = 6170 := ⟨rfl, rfl⟩

/-- Judges 11:8 (Pym 80, 5008). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Pe, .Tav, .Het],
    [.Lamed, .Kaf, .NunFinal],
    [.Ayin, .Tav, .He],
    [.Shin, .Bet, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Tav],
    [.Bet, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 80 ∧ verseTotal .Hebrew v0_327 = 5008 := ⟨rfl, rfl⟩

/-- Judges 11:9 (Pym 78, 4576). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .MemFinal],
    [.Mem, .Shin, .Yod, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Alef, .Shin]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 78 ∧ verseTotal .Hebrew v0_328 = 4576 := ⟨rfl, rfl⟩

/-- Judges 11:10 (Pym 54, 2879). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Pe, .Tav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Yod, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal],
    [.Kaf, .NunFinal],
    [.Nun, .Ayin, .Shin, .He]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 54 ∧ verseTotal .Hebrew v0_329 = 2879 := ⟨rfl, rfl⟩

/-- Judges 11:11 (Pym 77, 4626). -/
def v0_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .Pe, .Tav, .Het],
    [.Ayin, .MemFinal],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Vav, .Lamed, .Qof, .Tsadi, .Yod, .NunFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 77 ∧ verseTotal .Hebrew v0_330 = 4626 := ⟨rfl, rfl⟩

/-- Judges 11:12 (Pym 56, 2644). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Pe, .Tav, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .Yod]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 56 ∧ verseTotal .Hebrew v0_331 = 2644 := ⟨rfl, rfl⟩

/-- Judges 11:13 (Pym 93, 6080). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Yod, .Pe, .Tav, .Het],
    [.Kaf, .Yod],
    [.Lamed, .Qof, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Bet, .Qof],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Shin, .Yod, .Bet, .He],
    [.Alef, .Tav, .He, .NunFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 93 ∧ verseTotal .Hebrew v0_332 = 6080 := ⟨rfl, rfl⟩

/-- Judges 11:14 (Pym 35, 1584). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Pe, .Tav, .Het],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 35 ∧ verseTotal .Hebrew v0_333 = 1584 := ⟨rfl, rfl⟩

/-- Judges 11:15 (Pym 48, 3434). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .Pe, .Tav, .Het],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 48 ∧ verseTotal .Hebrew v0_334 = 3434 := ⟨rfl, rfl⟩

/-- Judges 11:16 (Pym 43, 2551). -/
def v0_335 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Qof, .Dalet, .Shin, .He]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 43 ∧ verseTotal .Hebrew v0_335 = 2551 := ⟨rfl, rfl⟩

/-- Judges 11:17 (Pym 88, 4576). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Ayin, .Bet, .Resh, .He],
    [.Nun, .Alef],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Shin, .Lamed, .Het],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Qof, .Dalet, .Shin]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 88 ∧ verseTotal .Hebrew v0_336 = 4576 := ⟨rfl, rfl⟩

/-- Judges 11:18 (Pym 97, 4482). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Shin, .Mem, .Shin],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Het, .Nun, .Vav, .NunFinal],
    [.Bet, .Ayin, .Bet, .Resh],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Alef, .Vav],
    [.Bet, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 97 ∧ verseTotal .Hebrew v0_337 = 4482 := ⟨rfl, rfl⟩

/-- Judges 11:19 (Pym 70, 3798). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Ayin, .Bet, .Resh, .He],
    [.Nun, .Alef],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Ayin, .Dalet],
    [.Mem, .Qof, .Vav, .Mem, .Yod]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 70 ∧ verseTotal .Hebrew v0_338 = 3798 := ⟨rfl, rfl⟩

/-- Judges 11:20 (Pym 67, 3329). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Alef, .Mem, .Yod, .NunFinal],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Bet, .Gimel, .Bet, .Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Yod, .He, .Tsadi, .He],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 67 ∧ verseTotal .Hebrew v0_339 = 3329 := ⟨rfl, rfl⟩

/-- Judges 11:21 (Pym 79, 5526). -/
def v0_340 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Yod, .Alef]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 79 ∧ verseTotal .Hebrew v0_340 = 5526 := ⟨rfl, rfl⟩

/-- Judges 11:22 (Pym 48, 2520). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Mem, .Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Bet, .Qof],
    [.Vav, .Mem, .NunFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 48 ∧ verseTotal .Hebrew v0_341 = 2520 := ⟨rfl, rfl⟩

/-- Judges 11:23 (Pym 51, 4487). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Yod, .Resh, .Shin, .Nun, .Vav]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 51 ∧ verseTotal .Hebrew v0_342 = 4487 := ⟨rfl, rfl⟩

/-- Judges 11:24 (Pym 68, 6055). -/
def v0_343 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Resh, .Yod, .Shin, .KafFinal],
    [.Kaf, .Mem, .Vav, .Shin],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Vav, .Tav, .Vav],
    [.Tav, .Yod, .Resh, .Shin],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Nun, .Yod, .Resh, .Shin]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 68 ∧ verseTotal .Hebrew v0_343 = 6055 := ⟨rfl, rfl⟩

/-- Judges 11:25 (Pym 56, 3070). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Tet, .Vav, .Bet],
    [.Tet, .Vav, .Bet],
    [.Alef, .Tav, .He],
    [.Mem, .Bet, .Lamed, .Qof],
    [.Bet, .NunFinal],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.He, .Resh, .Vav, .Bet],
    [.Resh, .Bet],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Bet, .MemFinal]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 56 ∧ verseTotal .Hebrew v0_344 = 3070 := ⟨rfl, rfl⟩

/-- Judges 11:26 (Pym 89, 7091). -/
def v0_345 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Bet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Bet, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Ayin, .Vav, .Resh],
    [.Vav, .Bet, .Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.He, .Tsadi, .Lamed, .Tav, .MemFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 89 ∧ verseTotal .Hebrew v0_345 = 7091 := ⟨rfl, rfl⟩

/-- Judges 11:27 (Pym 72, 4035). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .Yod],
    [.Resh, .Ayin, .He],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod],
    [.Yod, .Shin, .Pe, .Tet],
    [.Yod, .He, .Vav, .He],
    [.He, .Shin, .Pe, .Tet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 72 ∧ verseTotal .Hebrew v0_346 = 4035 := ⟨rfl, rfl⟩

/-- Judges 11:28 (Pym 36, 2396). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 36 ∧ verseTotal .Hebrew v0_347 = 2396 := ⟨rfl, rfl⟩

/-- Judges 11:29 (Pym 71, 4741). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Pe, .Tav, .Het],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Pe, .He],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Mem, .Mem, .Tsadi, .Pe, .He],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Ayin, .Bet, .Resh],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 71 ∧ verseTotal .Hebrew v0_348 = 4741 := ⟨rfl, rfl⟩

/-- Judges 11:30 (Pym 43, 3337). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Resh],
    [.Yod, .Pe, .Tav, .Het],
    [.Nun, .Dalet, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Nun, .Tav, .Vav, .NunFinal],
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Yod]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 43 ∧ verseTotal .Hebrew v0_349 = 3337 := ⟨rfl, rfl⟩

/-- Judges 11:31 (Pym 69, 4078). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Yod, .Vav, .Tsadi, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Dalet, .Lamed, .Tav, .Yod],
    [.Bet, .Yod, .Tav, .Yod],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Bet, .Shin, .Vav, .Bet, .Yod],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .He, .Vav],
    [.Ayin, .Vav, .Lamed, .He]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 69 ∧ verseTotal .Hebrew v0_350 = 4078 := ⟨rfl, rfl⟩

/-- Judges 11:32 (Pym 38, 1754). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 38 ∧ verseTotal .Hebrew v0_351 = 1754 := ⟨rfl, rfl⟩

/-- Judges 11:33 (Pym 76, 3925). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Resh, .Vav, .Ayin, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Vav, .Alef, .KafFinal],
    [.Mem, .Nun, .Yod, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Bet, .Lamed],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Kaf, .Nun, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 76 ∧ verseTotal .Hebrew v0_352 = 3925 := ⟨rfl, rfl⟩

/-- Judges 11:34 (Pym 74, 4975). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Pe, .Tav, .Het],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Tav, .Vav],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Bet, .Tav, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Het, .Lamed, .Vav, .Tav],
    [.Vav, .Resh, .Qof],
    [.He, .Yod, .Alef],
    [.Yod, .Het, .Yod, .Dalet, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Vav],
    [.Bet, .Tav]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 74 ∧ verseTotal .Hebrew v0_353 = 4975 := ⟨rfl, rfl⟩

/-- Judges 11:35 (Pym 89, 6008). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .He, .He],
    [.Bet, .Tav, .Yod],
    [.He, .Kaf, .Resh, .Ayin],
    [.He, .Kaf, .Resh, .Ayin, .Tav, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Yod, .Tav],
    [.Bet, .Ayin, .Kaf, .Resh, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Pe, .Tsadi, .Yod, .Tav, .Yod],
    [.Pe, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Shin, .Vav, .Bet]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 89 ∧ verseTotal .Hebrew v0_354 = 6008 := ⟨rfl, rfl⟩

/-- Judges 11:36 (Pym 79, 5165). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Bet, .Yod],
    [.Pe, .Tsadi, .Yod, .Tav, .He],
    [.Alef, .Tav],
    [.Pe, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Pe, .Yod, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Qof, .Mem, .Vav, .Tav],
    [.Mem, .Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 79 ∧ verseTotal .Hebrew v0_355 = 5165 := ⟨rfl, rfl⟩

/-- Judges 11:37 (Pym 81, 4952). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.He, .Resh, .Pe, .He],
    [.Mem, .Mem, .Nun, .Yod],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Vav, .Yod, .Resh, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Kaf, .He],
    [.Ayin, .Lamed],
    [.Bet, .Tav, .Vav, .Lamed, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Resh, .Ayin, .Yod, .Tav, .Yod]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 81 ∧ verseTotal .Hebrew v0_356 = 4952 := ⟨rfl, rfl⟩

/-- Judges 11:38 (Pym 58, 4315). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Yod],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Vav, .Tav, .He],
    [.Shin, .Nun, .Yod],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Resh, .Ayin, .Vav, .Tav, .Yod, .He],
    [.Vav, .Tav, .Bet, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Tav, .Vav, .Lamed, .Yod, .He],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 58 ∧ verseTotal .Hebrew v0_357 = 4315 := ⟨rfl, rfl⟩

/-- Judges 11:39 (Pym 69, 5142). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Resh],
    [.Vav, .He, .Yod, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Tav, .He, .Yod],
    [.Het, .Qof],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 69 ∧ verseTotal .Hebrew v0_358 = 5142 := ⟨rfl, rfl⟩

/-- Judges 11:40 (Pym 55, 4817). -/
def v0_359 : VerseOf .Hebrew := [
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .Mem, .He],
    [.Tav, .Lamed, .Kaf, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Tav, .Nun, .Vav, .Tav],
    [.Lamed, .Bet, .Tav],
    [.Yod, .Pe, .Tav, .Het],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .He]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 55 ∧ verseTotal .Hebrew v0_359 = 4817 := ⟨rfl, rfl⟩

/-- Judges 12:1 (Pym 87, 6292). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Alef, .Yod, .Shin],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod, .Pe, .Tav, .Het],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Ayin, .Bet, .Resh, .Tav],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Lamed, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef, .Tav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Nun, .Shin, .Resh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 87 ∧ verseTotal .Hebrew v0_360 = 6292 := ⟨rfl, rfl⟩

/-- Judges 12:2 (Pym 69, 4279). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Resh, .Yod, .Bet],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Ayin, .Mem, .Yod],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Zayin, .Ayin, .Qof],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Vav, .Shin, .Ayin, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Mem, .Yod, .Dalet, .MemFinal]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 69 ∧ verseTotal .Hebrew v0_361 = 4279 := ⟨rfl, rfl⟩

/-- Judges 12:3 (Pym 84, 3640). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .KafFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Vav, .Alef, .Shin, .Yod, .Mem, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Kaf, .Pe, .Yod],
    [.Vav, .Alef, .Ayin, .Bet, .Resh, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Vav, .Lamed, .Mem, .He],
    [.Ayin, .Lamed, .Yod, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 84 ∧ verseTotal .Hebrew v0_362 = 3640 := ⟨rfl, rfl⟩

/-- Judges 12:4 (Pym 92, 6570). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Mem, .Nun, .Shin, .He]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 92 ∧ verseTotal .Hebrew v0_363 = 6570 := ⟨rfl, rfl⟩

/-- Judges 12:5 (Pym 86, 5144). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Bet, .Resh, .Vav, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Ayin, .Bet, .Resh, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.He, .Alef, .Pe, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 86 ∧ verseTotal .Hebrew v0_364 = 5144 := ⟨rfl, rfl⟩

/-- Judges 12:6 (Pym 101, 6154). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Mem, .Resh],
    [.Nun, .Alef],
    [.Shin, .Bet, .Lamed, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Samekh, .Bet, .Lamed, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Alef, .Het, .Zayin, .Vav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Het, .Tet, .Vav, .He, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Bet, .Resh, .Vav, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Mem, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 101 ∧ verseTotal .Hebrew v0_365 = 6154 := ⟨rfl, rfl⟩

/-- Judges 12:7 (Pym 49, 4628). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Yod, .Pe, .Tav, .Het],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 49 ∧ verseTotal .Hebrew v0_366 = 4628 := ⟨rfl, rfl⟩

/-- Judges 12:8 (Pym 28, 2245). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .Tsadi, .NunFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 28 ∧ verseTotal .Hebrew v0_367 = 2245 := ⟨rfl, rfl⟩

/-- Judges 12:9 (Pym 77, 6023). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Shin, .Lamed, .Het],
    [.He, .Het, .Vav, .Tsadi, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Bet, .Yod, .Alef],
    [.Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Mem, .NunFinal],
    [.He, .Het, .Vav, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 77 ∧ verseTotal .Hebrew v0_368 = 6023 := ⟨rfl, rfl⟩

/-- Judges 12:10 (Pym 20, 1409). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Bet, .Tsadi, .NunFinal],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 20 ∧ verseTotal .Hebrew v0_369 = 1409 := ⟨rfl, rfl⟩

/-- Judges 12:11 (Pym 48, 4096). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.He, .Zayin, .Bet, .Vav, .Lamed, .Nun, .Yod],
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 48 ∧ verseTotal .Hebrew v0_370 = 4096 := ⟨rfl, rfl⟩

/-- Judges 12:12 (Pym 35, 1458). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Lamed, .Vav, .NunFinal],
    [.He, .Zayin, .Bet, .Vav, .Lamed, .Nun, .Yod],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 35 ∧ verseTotal .Hebrew v0_371 = 1458 := ⟨rfl, rfl⟩

/-- Judges 12:13 (Pym 35, 2642). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.He, .Lamed, .Lamed],
    [.He, .Pe, .Resh, .Ayin, .Tav, .Vav, .Nun, .Yod]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 35 ∧ verseTotal .Hebrew v0_372 = 2642 := ⟨rfl, rfl⟩

/-- Judges 12:14 (Pym 65, 4598). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 65 ∧ verseTotal .Hebrew v0_373 = 4598 := ⟨rfl, rfl⟩

/-- Judges 12:15 (Pym 52, 3738). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.He, .Lamed, .Lamed],
    [.He, .Pe, .Resh, .Ayin, .Tav, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Pe, .Resh, .Ayin, .Tav, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.He, .Ayin, .Mem, .Lamed, .Qof, .Yod]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 52 ∧ verseTotal .Hebrew v0_374 = 3738 := ⟨rfl, rfl⟩

/-- Judges 13:1 (Pym 57, 4100). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 57 ∧ verseTotal .Hebrew v0_375 = 4100 := ⟨rfl, rfl⟩

/-- Judges 13:2 (Pym 49, 3327). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Mem, .Tsadi, .Resh, .Ayin, .He],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Dalet, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Vav],
    [.Mem, .Nun, .Vav, .Het],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Ayin, .Qof, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Dalet, .He]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 49 ∧ verseTotal .Hebrew v0_376 = 3327 := ⟨rfl, rfl⟩

/-- Judges 13:3 (Pym 57, 3470). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Qof, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Dalet, .Tav],
    [.Vav, .He, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .Lamed, .Dalet, .Tav],
    [.Bet, .NunFinal]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 57 ∧ verseTotal .Hebrew v0_377 = 3470 := ⟨rfl, rfl⟩

/-- Judges 13:4 (Pym 38, 3428). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Shin, .Mem, .Resh, .Yod],
    [.Nun, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Tav, .Yod],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Alef, .Kaf, .Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Tet, .Mem, .Alef]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 38 ∧ verseTotal .Hebrew v0_378 = 3428 := ⟨rfl, rfl⟩

/-- Judges 13:5 (Pym 86, 5064). -/
def v0_379 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .KafFinal],
    [.He, .Resh, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Tav],
    [.Bet, .NunFinal],
    [.Vav, .Mem, .Vav, .Resh, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Zayin, .Yod, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.He, .Nun, .Ayin, .Resh],
    [.Mem, .NunFinal],
    [.He, .Bet, .Tet, .NunFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Het, .Lamed],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 86 ∧ verseTotal .Hebrew v0_379 = 5064 := ⟨rfl, rfl⟩

/-- Judges 13:6 (Pym 96, 5148). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Yod, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Mem, .Resh, .Alef, .He, .Vav],
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Vav, .Resh, .Alef],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Tav, .Yod, .He, .Vav],
    [.Alef, .Yod],
    [.Mem, .Zayin, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Yod]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 96 ∧ verseTotal .Hebrew v0_380 = 5148 := ⟨rfl, rfl⟩

/-- Judges 13:7 (Pym 85, 5381). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.He, .Nun, .KafFinal],
    [.He, .Resh, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Tav],
    [.Bet, .NunFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Tav, .Yod],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Alef, .Kaf, .Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Tet, .Mem, .Alef, .He],
    [.Kaf, .Yod],
    [.Nun, .Zayin, .Yod, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.He, .Nun, .Ayin, .Resh],
    [.Mem, .NunFinal],
    [.He, .Bet, .Tet, .NunFinal],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Tav, .Vav]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 85 ∧ verseTotal .Hebrew v0_381 = 5381 := ⟨rfl, rfl⟩

/-- Judges 13:8 (Pym 78, 4228). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Tav, .Resh],
    [.Mem, .Nun, .Vav, .Het],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Vav, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav],
    [.Yod, .Bet, .Vav, .Alef],
    [.Nun, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Vav, .Resh, .Nun, .Vav],
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.He, .Yod, .Vav, .Lamed, .Dalet]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 78 ∧ verseTotal .Hebrew v0_382 = 4228 := ⟨rfl, rfl⟩

/-- Judges 13:9 (Pym 70, 3035). -/
def v0_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Mem, .Nun, .Vav, .Het],
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Mem, .Nun, .Vav, .Het],
    [.Alef, .Yod, .Shin, .He],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Mem, .He]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 70 ∧ verseTotal .Hebrew v0_383 = 3035 := ⟨rfl, rfl⟩

/-- Judges 13:10 (Pym 57, 4387). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .He, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tav, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.Lamed, .Alef, .Yod, .Shin, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 57 ∧ verseTotal .Hebrew v0_384 = 4387 := ⟨rfl, rfl⟩

/-- Judges 13:11 (Pym 66, 4405). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Nun, .Vav, .Het],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Alef, .Tav, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 66 ∧ verseTotal .Hebrew v0_385 = 4405 := ⟨rfl, rfl⟩

/-- Judges 13:12 (Pym 40, 2341). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Nun, .Vav, .Het],
    [.Ayin, .Tav, .He],
    [.Yod, .Bet, .Alef],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Mem, .Ayin, .Shin, .He, .Vav]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 40 ∧ verseTotal .Hebrew v0_386 = 2341 := ⟨rfl, rfl⟩

/-- Judges 13:13 (Pym 40, 3033). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Nun, .Vav, .Het],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Tav, .Shin, .Mem, .Resh]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 40 ∧ verseTotal .Hebrew v0_387 = 3033 := ⟨rfl, rfl⟩

/-- Judges 13:14 (Pym 64, 5760). -/
def v0_388 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Gimel, .Pe, .NunFinal],
    [.He, .Yod, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Tav],
    [.Vav, .Kaf, .Lamed],
    [.Tet, .Mem, .Alef, .He],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .He],
    [.Tav, .Shin, .Mem, .Resh]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 64 ∧ verseTotal .Hebrew v0_388 = 5760 := ⟨rfl, rfl⟩

/-- Judges 13:15 (Pym 47, 2167). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Nun, .Vav, .Het],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Ayin, .Tsadi, .Resh, .He],
    [.Nun, .Alef],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Nun, .Ayin, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Gimel, .Dalet, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 47 ∧ verseTotal .Hebrew v0_389 = 2167 := ⟨rfl, rfl⟩

/-- Judges 13:16 (Pym 81, 3498). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Nun, .Vav, .Het],
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Tsadi, .Resh, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Bet, .Lamed, .Het, .Mem, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Lamed, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tav, .Ayin, .Lamed, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .Nun, .Vav, .Het],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 81 ∧ verseTotal .Hebrew v0_390 = 3498 := ⟨rfl, rfl⟩

/-- Judges 13:17 (Pym 41, 1306). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Nun, .Vav, .Het],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod],
    [.Shin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Alef],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Kaf, .Bet, .Dalet, .Nun, .Vav, .KafFinal]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 41 ∧ verseTotal .Hebrew v0_391 = 1306 := ⟨rfl, rfl⟩

/-- Judges 13:18 (Pym 36, 1747). -/
def v0_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Tav, .Shin, .Alef, .Lamed],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Pe, .Lamed, .Alef, .Yod]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 36 ∧ verseTotal .Hebrew v0_392 = 1747 := ⟨rfl, rfl⟩

/-- Judges 13:19 (Pym 65, 3903). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Nun, .Vav, .Het],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Yod],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Vav, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Pe, .Lamed, .Alef],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Vav, .Mem, .Nun, .Vav, .Het],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Resh, .Alef, .Yod, .MemFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 65 ∧ verseTotal .Hebrew v0_393 = 3903 := ⟨rfl, rfl⟩

/-- Judges 13:20 (Pym 78, 3304). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Lamed, .He, .Bet],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.He, .Shin, .Mem, .Yod, .Mem, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Lamed, .He, .Bet],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Mem, .Nun, .Vav, .Het],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Resh, .Alef, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 78 ∧ verseTotal .Hebrew v0_394 = 3304 := ⟨rfl, rfl⟩

/-- Judges 13:21 (Pym 57, 1859). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Resh, .Alef, .He],
    [.Alef, .Lamed],
    [.Mem, .Nun, .Vav, .Het],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Zayin],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .Nun, .Vav, .Het],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 57 ∧ verseTotal .Hebrew v0_395 = 1859 := ⟨rfl, rfl⟩

/-- Judges 13:22 (Pym 34, 2424). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Nun, .Vav, .Het],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Tav, .Vav],
    [.Mem, .Vav, .Tav],
    [.Nun, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Resh, .Alef, .Yod, .Nun, .Vav]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 34 ∧ verseTotal .Hebrew v0_396 = 2424 := ⟨rfl, rfl⟩

/-- Judges 13:23 (Pym 77, 4886). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Lamed, .Vav],
    [.Het, .Pe, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Lamed, .Qof, .Het],
    [.Mem, .Yod, .Dalet, .Nun, .Vav],
    [.Ayin, .Lamed, .He],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Resh, .Alef, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Vav, .Kaf, .Ayin, .Tav],
    [.Lamed, .Alef],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Nun, .Vav],
    [.Kaf, .Zayin, .Alef, .Tav]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 77 ∧ verseTotal .Hebrew v0_397 = 4886 := ⟨rfl, rfl⟩

/-- Judges 13:24 (Pym 45, 3606). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.He, .Alef, .Shin, .He],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Shin, .Mem, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .He, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 45 ∧ verseTotal .Hebrew v0_398 = 3606 := ⟨rfl, rfl⟩

/-- Judges 13:25 (Pym 39, 2296). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Lamed],
    [.Resh, .Vav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Ayin, .Mem, .Vav],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Dalet, .NunFinal],
    [.Bet, .Yod, .NunFinal],
    [.Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Alef, .Shin, .Tav, .Alef, .Lamed]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 39 ∧ verseTotal .Hebrew v0_399 = 2296 := ⟨rfl, rfl⟩
